# -*- coding: utf-8 -*-
"""
陕西师范大学 教务系统（青果 KINGOSOFT）公共任选 / 本年级专业 · 退课捡漏自动抢课脚本

流程（完全模拟人工在页面上的操作，不破解加密、不伪造请求）：
  1. 自动登录教务系统（两个账号各自独立会话）
  2. 进入 网上选课 → 选课(按开课计划) → 课程范围选「主修(公共任选)」→ 取消勾选「限未选满的课程」→ 检索
  3. 每 30 秒（可改）：对每个目标课程点「选择」打开教学班窗口，读取每一行的「可选人数」
  4. 一旦某个目标课程的指定上课班「可选人数 > 0」→ 勾选该行 → 点「提交」
  5. 同时提供本地监控面板：http://127.0.0.1:8765

用法：
  python snnu_grab.py            # 正式抢课（两个号同时跑）
  python snnu_grab.py --dry-run  # 只扫描一轮，只看余量不提交（先验证识别是否正常）
  python snnu_grab.py --headed   # 显示浏览器窗口（需要手动处理验证码时用）
  python snnu_grab.py --all      # 抢到一门后不停止，继续抢剩下的
  python snnu_grab.py --account 20240001   # 只跑某个账号
"""
from __future__ import annotations

import argparse
import asyncio
import html
import json
import re
import sys
import threading
import time
import unicodedata
from datetime import datetime
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import urlparse

from playwright.async_api import async_playwright, TimeoutError as PwTimeout

class RateLimitedError(RuntimeError):
    """账号访问太频繁（青果 406 风控）。"""


ROOT = Path(__file__).resolve().parent
BASE = "https://jwgl.snnu.edu.cn"
# 教务系统会拒绝含 HeadlessChrome 的 UA（返回“无效的访问请求!”），必须伪装成正常 Edge 浏览器
NORMAL_UA = ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
             "(KHTML, like Gecko) Chrome/159.0.0.0 Safari/537.36 Edg/159.0.0.0")
CFG_PATH = ROOT / "accounts.json"
LOG_PATH = ROOT / "grab.log"

# ---------------------------------------------------------------- 全局状态（给面板用）
STATE = {
    "started": datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
    "updated": "",
    "config": {},
    "accounts": {},   # username -> {...}
}
STATE_LOCK = threading.Lock()


def now_str() -> str:
    return datetime.now().strftime("%H:%M:%S")


def log(acc_label: str, msg: str, level: str = "info"):
    line = f"[{datetime.now().strftime('%H:%M:%S')}] [{acc_label}] {msg}"
    try:
        print(line, flush=True)
    except Exception:
        pass
    try:
        with open(LOG_PATH, "a", encoding="utf-8") as f:
            f.write(line + "\n")
    except Exception:
        pass
    with STATE_LOCK:
        acc = STATE["accounts"].setdefault(acc_label, {"logs": []})
        acc.setdefault("logs", []).append({"t": now_str(), "msg": msg, "lv": level})
        if len(acc["logs"]) > 120:
            del acc["logs"][:-120]
        STATE["updated"] = datetime.now().strftime("%Y-%m-%d %H:%M:%S")


# ---------------------------------------------------------------- 目标字段归一化 / 课程范围模式
def norm_text(v) -> str:
    """课程名等文本归一化：全角转半角、去空白与常见标点括号。"""
    s = unicodedata.normalize("NFKC", str(v or ""))
    s = re.sub(r"\s+", "", s)
    return re.sub(r"[\[\](){}<>【】（）《》〈〉「」『』,，.。;；:：!！?？\-_/\\\|'\"·]", "", s)


def norm_sksj(v) -> str:
    """周次/节次归一化：去空白括号，'周一'→'一'，'星期三'→'三'。"""
    s = unicodedata.normalize("NFKC", str(v or ""))
    s = s.replace("星期", "").replace("周", "")
    s = re.sub(r"\s+", "", s)
    return re.sub(r"[\[\](){}<>【】（）]", "", s)


def target_mode(t: dict) -> str:
    """决定目标课程在哪个课程范围里检索：zxggrx=主修(公共任选) / zxbnj=主修(本年级/专业) / auto=两个都试。"""
    v = str(t.get("kcfw") or "").strip()
    if v in ("zxggrx", "zxbnj"):
        return v
    if "通识" in v or "公共任选" in v:
        return "zxggrx"
    if any(k in v for k in ("必修", "限选", "专业", "辅修", "计划")):
        return "zxbnj"
    attr = str(t.get("attr") or t.get("kcsx") or t.get("lb") or t.get("课程属性") or "")
    if "通识" in attr or "公共任选" in attr or "任选" in attr and "专业" not in attr:
        return "zxggrx"
    if any(k in attr for k in ("必修", "限选", "专业", "辅修", "计划")):
        return "zxbnj"
    return "auto"


def active_modes(targets: list) -> list:
    """按 targets 顺序汇总本轮需要检索的课程范围（只出现实际用到的模式）。"""
    ms = []
    for t in targets:
        m = target_mode(t)
        seq = [m] if m != "auto" else ["zxggrx", "zxbnj"]
        for x in seq:
            if x not in ms:
                ms.append(x)
    return ms or ["zxggrx"]


def spec_issues_for_row(t: dict, row: dict) -> list:
    """把用户给的课程信息（周次/节次/地点/校区/授课方式）与弹窗里该教学班的实际字段核对，返回不符项列表。"""
    issues = []
    actual_sksj = norm_sksj(row.get("sksj", ""))
    # 周次 / 节次（可分别给 zc + jc，也可给整条 sksj）
    zc = t.get("zc") or t.get("zhouci")
    jc = t.get("jc") or t.get("jieci")
    whole = t.get("sksj")
    for label, exp in (("周次", zc), ("节次", jc), ("周次节次", whole)):
        if not exp:
            continue
        exp_n = norm_sksj(exp)
        if not exp_n:
            continue
        if exp_n not in actual_sksj:
            # 整条给的可能含多余空格/格式差异，逐 token 再宽松核对一次
            toks = [norm_sksj(x) for x in str(exp).replace("，", " ").split() if norm_sksj(x)]
            if not (toks and all(tok in actual_sksj for tok in toks)):
                issues.append(f"{label}不符(要求{exp}，实际{row.get('sksj', '')})")
    for key, label, fld in (("skdd", "上课地点", "skdd"), ("xqmc", "校区", "xqmc"), ("xq", "校区", "xqmc"), ("campus", "校区", "xqmc")):
        exp = t.get(key)
        if exp and norm_text(exp) not in norm_text(row.get(fld, "")):
            issues.append(f"{label}不符(要求{exp}，实际{row.get(fld, '')})")
    for key, label in (("skfs", "授课方式"), ("skfs_mc", "授课方式")):
        exp = t.get(key)
        if exp and norm_text(exp) not in norm_text(row.get("skfs", "")):
            issues.append(f"{label}不符(要求{exp}，实际{row.get('skfs', '')})")
    return issues


# ---------------------------------------------------------------- 配置
def load_config() -> dict:
    if not CFG_PATH.exists():
        raise SystemExit(f"找不到配置文件：{CFG_PATH}")
    try:
        cfg = json.loads(CFG_PATH.read_text(encoding="utf-8"))
    except Exception as e:
        raise SystemExit(f"accounts.json 解析失败：{e}")
    cfg.setdefault("interval_seconds", 30)
    cfg.setdefault("stop_after_first", True)
    cfg.setdefault("dashboard_port", 8765)
    cfg.setdefault("headless", True)
    cfg.setdefault("request_gap_seconds", 2.2)       # 两次“打开教学班窗口”之间的最小间隔（防 406 频繁访问）
    cfg.setdefault("ratelimit_cooldown_seconds", 90)  # 触发频繁访问后的冷却时间
    cfg.setdefault("max_cycles_per_context", 45)      # 每个浏览器会话最多跑多少轮后定期重建（防长时间运行页面异常）
    cfg.setdefault("max_minutes_per_context", 25)     # 每个浏览器会话最长运行分钟数后定期重建
    cfg.setdefault("allow_time_conflict", False)      # 是否勾选“允许时间冲突”强行提交（默认不勾）
    # 每号最多抢几门：max_courses_per_account（0=不限）；缺省时兼容 stop_after_first
    cfg.setdefault("accounts", [])
    cfg.setdefault("targets", [])
    return cfg


# ---------------------------------------------------------------- 工具
def norm_ban(v: str) -> str:
    v = str(v or "").strip()
    if v.isdigit():
        return str(int(v))
    return v


def to_int(v):
    try:
        s = str(v).strip().split("/")[0].strip()
        if s == "":
            return None
        return int(float(s))
    except Exception:
        return None


def get_zx_frame(page):
    for f in page.frames:
        if "wsxk.zx.html" in f.url:
            return f
    return None


def get_report_frame(zx_frame, marker: str):
    try:
        for cf in zx_frame.child_frames:
            if marker in cf.url:
                return cf
    except Exception:
        pass
    return None


def promt_frames(page):
    return [f for f in page.frames if "wsxk.zx_promt.jsp" in f.url]


def any_cas_login(page) -> bool:
    try:
        if "cas/login" in page.url or "/login.action" in page.url:
            return True
        for f in page.frames:
            if "cas/login" in f.url:
                return True
    except Exception:
        pass
    return False


# ---------------------------------------------------------------- 页面操作
async def ensure_logged_in(page, acc, headed: bool):
    label = acc["label"]
    await page.goto(BASE + "/", wait_until="domcontentloaded", timeout=45000)
    await page.wait_for_timeout(800)
    if "homes.action" in page.url:
        return
    try:
        await page.wait_for_selector("#username", state="attached", timeout=15000)
    except Exception:
        raise RuntimeError("登录页未出现，当前地址：" + page.url)

    await page.evaluate(
        """([u, p]) => {
            const us = document.getElementById('username');
            const pw = document.getElementById('password');
            us.value = u; us.dispatchEvent(new Event('input', {bubbles: true}));
            pw.value = p; pw.dispatchEvent(new Event('input', {bubbles: true}));
        }""",
        [acc["username"], acc["password"]],
    )
    await page.evaluate("() => document.getElementById('login').click()")

    for _ in range(70):
        await page.wait_for_timeout(500)
        if "homes.action" in page.url:
            log(label, "登录成功")
            return
        try:
            msg = await page.evaluate("() => (document.getElementById('msg') || {}).innerText || ''")
        except Exception:
            msg = ""
        msg = (msg or "").strip()
        if msg and "正在登录" not in msg:
            if "验证码" in msg or "校验" in msg:
                if headed:
                    log(label, "需要验证码：请在浏览器窗口中手动完成登录（等待最多 180 秒）…", "warn")
                    for _ in range(360):
                        await page.wait_for_timeout(500)
                        if "homes.action" in page.url:
                            log(label, "手动登录成功")
                            return
                raise RuntimeError("登录需要验证码/校验：" + msg)
            raise RuntimeError("登录失败：" + msg)
    raise RuntimeError("登录超时")


async def open_zx_page(page, label):
    """确保进入 选课(按开课计划) 的 iframe。"""
    zx = get_zx_frame(page)
    if zx:
        return zx
    if "homes.action" not in page.url:
        await page.goto(BASE + "/frame/homes.action", wait_until="domcontentloaded", timeout=45000)
        await page.wait_for_timeout(800)
    if "homes.action" not in page.url:
        raise RuntimeError("当前不在教务系统主页，可能会话已失效")
    item = page.locator('li.menu-item[data-code="S202"]').first
    await item.click(timeout=10000)
    desk = None
    for _ in range(25):
        await page.wait_for_timeout(300)
        for f in page.frames:
            if "teacherstudentmenu" in f.url:
                desk = f
                break
        if desk:
            break
    if not desk:
        raise RuntimeError("点击【网上选课】后菜单页未加载")
    await desk.locator("#serviceTab a", has_text="开课计划").first.click()
    for _ in range(50):
        await page.wait_for_timeout(300)
        zx = get_zx_frame(page)
        if zx:
            return zx
    raise RuntimeError("选课(按开课计划)页面未加载")


def hit_ratelimit(page) -> bool:
    try:
        for f in page.frames:
            u = f.url or ""
            if "errors/406" in u or "%25E8%25AE%25BF%25E9%2597%25AE%25E5%25A4%25AA%25E9%25A2%2591%25E7%25B9%2581" in u:
                return True
    except Exception:
        pass
    return False


async def wait_btn_enabled(page, zx, timeout_s: float = 20.0) -> bool:
    """等『检索』按钮可点（上一次自动查询/检索结束）。"""
    steps = int(timeout_s / 0.25)
    for _ in range(steps):
        try:
            ok = await zx.evaluate("() => { const b = document.getElementById('btnQry'); return !!(b && !b.disabled); }")
            if ok:
                return True
        except Exception:
            pass
        await page.wait_for_timeout(250)
    return False


async def trigger_search(page, zx):
    """点击检索并等待列表刷新完成。"""
    if hit_ratelimit(page):
        raise RateLimitedError("账号访问太频繁（青果 406 风控）")
    await wait_btn_enabled(page, zx, 20.0)
    pred = lambda r: ("DataTable.jsp" in r.url) and ("tableId=2568" in r.url)
    async with page.expect_response(pred, timeout=20000):
        await zx.evaluate("() => { const b = document.getElementById('btnQry'); if (b) b.click(); }")
    await page.wait_for_timeout(600)
    if hit_ratelimit(page):
        raise RateLimitedError("账号访问太频繁（检索被重定向到 406）")


async def prepare_and_refresh_list(page, label, mode: str = "zxggrx"):
    """切到指定课程范围（zxggrx=主修(公共任选) / zxbnj=主修(本年级/专业)）+ 取消限未选满 + 检索，返回列表 frame。"""
    zx = await open_zx_page(page, label)
    st = await zx.evaluate(
        """() => ({
            kcfw: (document.getElementById('kcfw') || {}).value || '',
            chk: !!(document.getElementById('xwxmkc') || {}).checked
        })"""
    )
    need_wait = False
    if st.get("kcfw") != mode:
        ok = await zx.evaluate(
            """(mode) => {
                const s = document.getElementById('kcfw');
                if (!s) return false;
                const o = Array.from(s.options).find(o => o.value === mode || (o.textContent || '').includes(mode));
                if (!o) return false;
                s.value = o.value;
                s.dispatchEvent(new Event('change', {bubbles: true}));
                return true;
            }""",
            mode,
        )
        if not ok:
            raise RuntimeError(f"选课页没有课程范围 {mode}")
        need_wait = True
    if need_wait:
        # 切换课程范围后页面会自动查询一次，先等它跑完（按钮恢复可点）
        await page.wait_for_timeout(350)
        await wait_btn_enabled(page, zx, 20.0)
    chk = await zx.evaluate("() => !!(document.getElementById('xwxmkc') || {}).checked")
    if chk:
        await zx.evaluate(
            """() => {
                const cb = document.getElementById('xwxmkc');
                if (cb) { cb.click(); }
            }"""
        )
        await page.wait_for_timeout(200)

    try:
        await trigger_search(page, zx)
    except PwTimeout:
        # 可能刚切范围时自动查询还在跑，重试一次
        await page.wait_for_timeout(1200)
        await trigger_search(page, zx)

    rep = get_report_frame(zx, "tableId=2568")
    if not rep:
        raise RuntimeError("找不到课程列表数据框（tableId=2568）")
    return zx, rep


# ---------------------------------------------------------------- 对话框（教学班列表）
async def close_all_promts(page):
    for f in promt_frames(page):
        try:
            await f.evaluate(
                """() => {
                    try {
                        const b = document.getElementById('btnReturn');
                        if (b) { b.click(); return; }
                        parent.closePop();
                    } catch (e) {}
                }"""
            )
        except Exception:
            pass
    for _ in range(15):
        if not promt_frames(page):
            return
        await page.wait_for_timeout(120)
    # 最后手段
    for f in promt_frames(page):
        try:
            await f.evaluate("() => { try { parent.closePop(); } catch (e) {} }")
        except Exception:
            pass


READ_DIALOG_JS = """() => Array.from(document.querySelectorAll('tbody tr')).map(tr => {
    const g = (n) => {
        const td = tr.querySelector('td[name="' + n + '"]');
        if (!td) return '';
        const v = td.getAttribute('title');
        return (v !== null && v !== '' ? v : (td.innerText || '')).trim();
    };
    return {
        id: tr.id,
        ban: g('curent_skbjdm'),
        kxrs: g('kxrs'),
        xkrs: g('xkrs'),
        xkrssx: g('xkrssx'),
        sksj: g('sksj'),
        skdd: g('skdd'),
        skfs: g('skfs_mc'),
        xqmc: g('xqmc'),
        js: g('rkjs'),
        skbjdm: g('skbjdm')
    };
})"""


async def open_target_dialog(page, rep, code: str, target: dict | None = None):
    """在列表里找到目标课程（核对课程代码/名称/学分），点击『选择』打开教学班弹窗。
    返回 (info, err, rows)：info={promt, rep, rows}。err 取值：
      None / "RATELIMIT" / "absent" / "name_mismatch:..." / "selected:..." / "nosel:..." / "timeout:..."
    """
    target = target or {}
    cands = await rep.evaluate(
        """(code) => {
            const out = [];
            for (const tr of Array.from(document.querySelectorAll('tbody tr'))) {
                const kc = tr.querySelector('td[name="kc"]');
                if (!kc) continue;
                const kt = (kc.innerText || '').trim();
                if (!kt.includes('[' + code + ']')) continue;
                const xfTd = tr.querySelector('td[name="xf"]');
                const links = Array.from(tr.querySelectorAll('a'));
                const sel = links.find(a => ['选择','选课','选课报名'].includes((a.innerText || '').trim()));
                out.push({
                    kc: kt,
                    xf: xfTd ? xfTd.innerText.trim() : '',
                    rowText: (tr.innerText || '').replace(/\\s+/g, ' ').trim().slice(0, 200),
                    hasSel: !!sel,
                    op: links.map(a => (a.innerText || '').trim()).filter(Boolean).join('/')
                });
            }
            return out;
        }""",
        code,
    )
    if not cands:
        return None, "absent", []

    exp_name = norm_text(target.get("name"))
    exp_xf = target.get("xf")
    picked = []
    for i, c in enumerate(cands):
        actual_name = c["kc"].split("]", 1)[-1].strip() if "]" in c["kc"] else c["kc"]
        if exp_name and exp_name not in norm_text(actual_name) and norm_text(actual_name) not in exp_name:
            continue
        if exp_xf and c.get("xf"):
            try:
                if abs(float(str(exp_xf)) - float(c["xf"])) >= 0.01:
                    continue
            except Exception:
                pass
        picked.append(i)
    if not picked:
        c = cands[0]
        actual_name = c["kc"].split("]", 1)[-1].strip() if "]" in c["kc"] else c["kc"]
        why = []
        if exp_name and exp_name not in norm_text(actual_name) and norm_text(actual_name) not in exp_name:
            why.append(f"课程名称不符(清单{target.get('name')}，系统{actual_name})")
        if exp_xf and c.get("xf"):
            try:
                if abs(float(str(exp_xf)) - float(c["xf"])) >= 0.01:
                    why.append(f"学分不符(清单{exp_xf}，系统{c['xf']})")
            except Exception:
                pass
        return None, "name_mismatch:" + ("；".join(why) or "课程信息不符"), []

    c0 = cands[picked[0]]
    if not c0["hasSel"]:
        op = c0.get("op") or ""
        if "退选" in op or "已选" in c0["rowText"]:
            return None, "selected:" + c0["rowText"], []
        return None, "nosel:该行没有『选择』按钮（操作列：" + op + "）", []

    clicked = await rep.evaluate(
        """([code, idx]) => {
            const rows = Array.from(document.querySelectorAll('tbody tr'));
            let n = 0;
            for (const tr of rows) {
                const kc = tr.querySelector('td[name="kc"]');
                if (!kc || !(kc.innerText || '').includes('[' + code + ']')) continue;
                if (n === idx) {
                    const links = Array.from(tr.querySelectorAll('a'));
                    const sel = links.find(a => ['选择','选课','选课报名'].includes((a.innerText || '').trim()));
                    if (sel) { sel.click(); return true; }
                    return false;
                }
                n++;
            }
            return false;
        }""",
        [code, picked[0]],
    )
    if not clicked:
        return None, "nosel:点击『选择』失败", []

    promt = None
    for _ in range(60):
        await page.wait_for_timeout(200)
        if hit_ratelimit(page):
            await close_all_promts(page)
            return None, "RATELIMIT", []
        fs = promt_frames(page)
        if fs:
            promt = fs[-1]
            break
    if not promt:
        return None, "timeout:教学班弹窗打开超时", []

    rep6142 = None
    rows = []
    for _ in range(80):
        await page.wait_for_timeout(200)
        if hit_ratelimit(page):
            await close_all_promts(page)
            return None, "RATELIMIT", []
        cand = None
        try:
            for cf in promt.child_frames:
                if "tableId=6142" in cf.url:
                    cand = cf
                    break
        except Exception:
            pass
        if cand is None:
            for f in page.frames:
                if "tableId=6142" in f.url:
                    cand = f
                    break
        if cand is not None:
            try:
                rows = await cand.evaluate(READ_DIALOG_JS)
                if rows:
                    rep6142 = cand
                    break
            except Exception:
                pass
    if rep6142 is None:
        return {"promt": promt, "rep": None, "rows": []}, None, []
    return {"promt": promt, "rep": rep6142, "rows": rows}, None, rows


async def submit_in_dialog(page, promt, rep6142, row_id: str, alerts, allow_conflict: bool = False):
    """勾选教学班并点击提交，返回 (ok, message)。"""
    mark = len(alerts)
    try:
        r = await rep6142.evaluate(
            """(rid) => {
                const tr = document.getElementById(rid);
                if (!tr) return 'no-row';
                const radio = tr.querySelector('input[type=radio]');
                if (!radio) return 'no-radio';
                radio.click();
                return 'ok';
            }""",
            row_id,
        )
    except Exception as e:
        return False, "勾选失败：" + str(e)[:80]
    if r != "ok":
        return False, "勾选失败：" + str(r)
    await page.wait_for_timeout(180)

    chk = await promt.evaluate(
        """(allowConflict) => {
            try {
                if (allowConflict) {
                    const cb = document.getElementById('is_sjct_radio');
                    if (cb && !cb.checked) cb.click();
                }
                const doc = window.frames['frmReport'] ? window.frames['frmReport'].document : document;
                const checked = doc.querySelectorAll('input[type=radio]:checked');
                if (!checked.length) return 'no-radio-checked';
                const b = document.getElementById('btnSubmit');
                if (!b) return 'no-btn';
                if (b.disabled) return 'btn-disabled';
                b.click();
                return 'clicked';
            } catch (e) { return 'err:' + e.message; }
        }""",
        allow_conflict,
    )
    if chk != "clicked":
        return False, "提交按钮不可用：" + str(chk)

    # 等待结果：成功 => 弹窗被 closePop4Save 关闭；失败 => alert 消息
    for _ in range(72):  # 最多 18s
        await page.wait_for_timeout(250)
        if len(alerts) > mark:
            msgs = [a["msg"] for a in alerts[mark:]]
            return False, (msgs[-1] if msgs else "提交失败（有弹窗提示）")
        if not promt_frames(page):
            return True, "提交成功（弹窗已关闭）"
    return False, "提交后等待超时（请查看页面）"


# ---------------------------------------------------------------- 单个目标检测
async def check_target(page, rep, target, alerts, acc_label, do_submit: bool, allow_conflict: bool = False, mode: str = ""):
    """打开目标课程弹窗→核对教学班→读取余量→有余量且 do_submit 时提交。
    返回 dict: state / detail / kxrs / rows / submitted / submit_ok / submit_msg
    """
    code = target["code"]
    ban = str(target.get("ban", "") or "").strip()
    out = {"code": code, "name": target.get("name", ""), "ban": ban,
           "state": "unknown", "detail": "", "kxrs": None, "rows": [],
           "submitted": False, "submit_ok": False, "submit_msg": ""}

    info, err, rows = await open_target_dialog(page, rep, code, target)
    if err:
        if err == "RATELIMIT":
            out["state"] = "ratelimit"
            out["detail"] = "账号访问太频繁，已进入冷却"
            await close_all_promts(page)
            return out
        if err == "absent":
            out["state"] = "absent"
            out["detail"] = f"课程代码 {code} 不在当前课程范围（{mode or '-'}）列表里"
            return out
        if err.startswith("name_mismatch:"):
            out["state"] = "mismatch"
            out["detail"] = err.split(":", 1)[1]
            return out
        if err.startswith("selected:") or err.startswith("nosel:"):
            out["state"] = "nosel"
            out["detail"] = err.split(":", 1)[1][:180]
            if info and info.get("promt"):
                await close_all_promts(page)
            return out
        out["state"] = "notfound"
        out["detail"] = err.split(":", 1)[-1]
        if info and info.get("promt"):
            await close_all_promts(page)
        return out

    promt = info["promt"]
    rep6142 = info.get("rep")
    if not rows:
        out["state"] = "empty"
        out["detail"] = "弹窗内没有教学班数据"
        await close_all_promts(page)
        return out

    out["rows"] = rows
    matched = [r for r in rows if ban == "" or norm_ban(r.get("ban")) == norm_ban(ban)]
    if not matched:
        avail = "；".join(f"{r.get('ban')}班 {r.get('sksj', '')}" for r in rows[:8])
        out["state"] = "noban"
        out["detail"] = f"弹窗里没有 {ban} 班（实际教学班：{avail}）"
        await close_all_promts(page)
        return out

    # 用清单里的周次/节次/地点/校区/授课方式核对，确认选的是同一个教学班
    valid = []
    bad = []
    for r in matched:
        iss = spec_issues_for_row(target, r)
        if iss:
            bad.append((r, iss))
        else:
            valid.append(r)
    if not valid:
        detail = "；".join(f"{r.get('ban')}班: " + "，".join(iss) for r, iss in bad)
        out["state"] = "mismatch"
        out["detail"] = "教学班与清单信息不符，已拒绝提交：" + detail[:320]
        await close_all_promts(page)
        return out

    parsed = []
    for r in valid:
        k = to_int(r.get("kxrs"))
        parsed.append((k, r))
    parsed.sort(key=lambda x: (-1 if x[0] is None else x[0]), reverse=True)
    best_k, best_row = parsed[0]

    def fmt_row(r):
        k = to_int(r.get("kxrs"))
        kk = "?" if k is None else str(k)
        return (f"{r.get('ban')}班 可选{kk} / 已选{r.get('xkrs') or '?'} / 限选{r.get('xkrssx') or '?'} · "
                f"{r.get('sksj', '')} {r.get('skdd', '')} {r.get('xqmc', '')} {r.get('skfs', '')} {r.get('js', '')}").strip()

    desc = "；".join(fmt_row(r) for _, r in parsed)
    out["detail"] = desc
    out["kxrs"] = best_k

    has_free = any((k is not None and k > 0) for k, _ in parsed)
    if not has_free:
        if all(k is None for k, _ in parsed):
            out["state"] = "unknown"
            out["detail"] = "余量字段无法解析：" + desc
        else:
            out["state"] = "full"
        await close_all_promts(page)
        return out

    out["state"] = "free"
    if not do_submit:
        out["detail"] = "有余量(演练不提交)：" + desc
        await close_all_promts(page)
        return out

    free_rows = [(k, r) for k, r in parsed if k is not None and k > 0]
    pick_k, pick_row = free_rows[0]
    log(acc_label, f"★ 发现余量！{target.get('name', code)} {pick_row.get('ban')}班 可选{pick_k} 人 → 立即提交", "hit")

    out["submitted"] = True
    ok, msg = await submit_in_dialog(page, promt, rep6142, pick_row["id"], alerts, allow_conflict)
    out["submit_ok"] = ok
    out["submit_msg"] = msg
    if ok:
        out["state"] = "grabbed"
    elif any(k in msg for k in ("人数上限", "已满", "满员", "人数已满", "无余量")):
        out["state"] = "full"
        out["detail"] = desc + " ｜ 提交时提示：" + msg
    else:
        out["state"] = "submit_fail"
    await page.wait_for_timeout(400)
    if promt_frames(page):
        await close_all_promts(page)
    return out


# ---------------------------------------------------------------- 单账号主循环
def account_state_init(acc, targets):
    with STATE_LOCK:
        STATE["accounts"][acc["label"]] = {
            "username": acc["username"],
            "status": "启动中",
            "cycle": 0,
            "interval": None,
            "last_scan": "",
            "next_in": None,
            "targets": [
                {"code": t["code"], "name": t.get("name", ""), "ban": t.get("ban", ""),
                 "state": "pending", "detail": "", "kxrs": None}
                for t in targets
            ],
            "logs": STATE["accounts"].get(acc["label"], {}).get("logs", []),
            "window_end": None,
        }


def account_state_update(acc, **kw):
    with STATE_LOCK:
        STATE["accounts"].setdefault(acc["label"], {}).update(kw)
        STATE["updated"] = datetime.now().strftime("%Y-%m-%d %H:%M:%S")


def account_targets_update(acc, results):
    with STATE_LOCK:
        st = STATE["accounts"].setdefault(acc["label"], {})
        cur = {t["code"]: t for t in st.get("targets", [])}
        for r in results:
            t = cur.get(r["code"])
            if not t:
                continue
            t["state"] = r["state"]
            t["detail"] = r["detail"]
            t["kxrs"] = r["kxrs"]
        STATE["updated"] = datetime.now().strftime("%Y-%m-%d %H:%M:%S")


FATAL_MARKERS = (
    "has been collected",
    "has been closed",
    "Target closed",
    "Target page, context or browser",
    "Connection closed",
    "Frame was detached",
)


def is_fatal_error(e) -> bool:
    """Playwright 页面/上下文级致命错误：必须重建浏览器会话，不能原地重试。"""
    m = str(e)
    return any(k in m for k in FATAL_MARKERS)


async def run_account(browser, acc, targets, cfg, args, start_delay: float):
    label = acc["label"]
    interval = float(args.interval) if args.interval else float(cfg["interval_seconds"])
    # 每号最多抢几门：max_courses_per_account 优先；未配置时兼容旧的 stop_after_first（true=1门，false=不限）
    if "max_courses_per_account" in cfg:
        max_n = int(cfg.get("max_courses_per_account") or 0)
    else:
        max_n = 1 if cfg.get("stop_after_first", True) else 0
    if args.all:
        max_n = 0
    stop_after_first = max_n > 0  # 兼容旧变量名：表示“有上限”
    allow_conflict = bool(cfg.get("allow_time_conflict", False))

    account_state_init(acc, targets)
    account_state_update(acc, interval=interval)
    alerts = []
    dlg_tasks = set()
    gap = float(cfg.get("request_gap_seconds", 2.2) or 0)
    cooldown_s = float(cfg.get("ratelimit_cooldown_seconds", 90) or 90)
    max_cycles = int(cfg.get("max_cycles_per_context", 45) or 0)
    max_minutes = float(cfg.get("max_minutes_per_context", 25) or 0)
    last_pace = [0.0]

    async def pace():
        """让每个目标的检测间隔 >= request_gap_seconds，避免短时间请求过密被 406 风控。"""
        if gap > 0 and last_pace[0] > 0:
            wait = gap - (time.monotonic() - last_pace[0])
            if wait > 0:
                await asyncio.sleep(wait)
        last_pace[0] = time.monotonic()

    def _keep_task(t):
        dlg_tasks.add(t)
        t.add_done_callback(dlg_tasks.discard)

    def on_dialog(d):
        msg = d.message or ""
        alerts.append({"type": d.type, "msg": msg, "t": time.time()})
        if d.type == "confirm":
            log(label, f"出现确认框（自动确定）：{msg[:120]}", "warn")
            _keep_task(asyncio.create_task(d.accept()))
        else:
            _keep_task(asyncio.create_task(d.accept()))

    def target_state(code):
        for tt in STATE["accounts"].get(label, {}).get("targets", []):
            if tt["code"] == code:
                return tt.get("state")
        return None

    if start_delay > 0:
        await asyncio.sleep(start_delay)

    while True:
        ctx = None
        try:
            ctx = await browser.new_context(
                viewport={"width": 1500, "height": 950},
                locale="zh-CN",
                user_agent=NORMAL_UA,
            )
            page = await ctx.new_page()
            page.set_default_timeout(15000)
            page.on("dialog", on_dialog)
            ctx_started = time.time()

            account_state_update(acc, status="登录中")
            await ensure_logged_in(page, acc, args.headed or not cfg.get("headless", True))

            account_state_update(acc, status="准备选课页面")
            modes = active_modes(targets)
            last_mode = modes[-1]
            if len(modes) > 1:
                log(label, f"本轮启用课程范围：{' + '.join(modes)}（主修公共任选 + 主修本年级/专业）", "info")
            await open_zx_page(page, label)
            await prepare_and_refresh_list(page, label, modes[0])

            cycle = 0
            ctx_cycles = 0
            prep_fail = 0
            while True:
                if stop_after_first:
                    got = [t for t in STATE["accounts"].get(label, {}).get("targets", []) if t.get("state") == "grabbed"]
                    if len(got) >= max_n:
                        account_state_update(acc, status=f"✅ 已抢到 {len(got)} 门（达到上限，自动停止）")
                        log(label, f"已抢到 {len(got)} 门（上限 {max_n} 门），本账号停止自动抢课。")
                        return

                cycle += 1
                ctx_cycles += 1
                t_start = time.monotonic()
                account_state_update(acc, cycle=cycle, status="扫描中", next_in=None)
                results = []
                grabbed_now = None
                rl_hit = False

                prep_abort = False
                auto_done = set()
                for mi, mode in enumerate(modes):
                    if grabbed_now or rl_hit or prep_abort:
                        break
                    # 该模式下没有还需要检测的目标（例如 auto 目标已在上一模式找到）就不必切范围/检索
                    need = False
                    for t in targets:
                        tm = target_mode(t)
                        if tm != "auto" and tm != mode:
                            continue
                        if tm == "auto" and t["code"] in auto_done:
                            continue
                        if target_state(t["code"]) in ("grabbed", "conflict"):
                            continue
                        need = True
                        break
                    if not need:
                        continue
                    try:
                        zx, rep = await prepare_and_refresh_list(page, label, mode)
                        prep_fail = 0
                    except RateLimitedError:
                        log(label, f"⚠ 账号访问太频繁（406 风控），冷却 {int(cooldown_s)} 秒后再试…", "warn")
                        account_state_update(acc, status=f"频率保护，冷却 {int(cooldown_s)} 秒")
                        last_pace[0] = 0.0
                        rl_hit = True
                        break
                    except Exception as e:
                        if is_fatal_error(e):
                            raise RuntimeError(f"页面状态异常：{str(e)[:120]}")
                        if any_cas_login(page):
                            raise RuntimeError("会话已过期")
                        prep_fail += 1
                        log(label, f"刷新课程列表失败（第 {prep_fail} 次）：{e}", "err")
                        if prep_fail >= 3:
                            raise RuntimeError("课程列表连续刷新失败，重建会话：" + str(e)[:80])
                        account_state_update(acc, status="列表刷新失败，稍后重试")
                        prep_abort = True
                        break

                    for idx, t in enumerate(targets):
                        tmode = target_mode(t)
                        if tmode != "auto" and tmode != mode:
                            continue
                        if tmode == "auto" and t["code"] in auto_done:
                            continue
                        st = target_state(t["code"])
                        if st in ("grabbed", "conflict"):
                            continue
                        await pace()
                        try:
                            r = await check_target(page, rep, t, alerts, label, do_submit=not args.dry_run, allow_conflict=allow_conflict, mode=mode)
                        except Exception as e:
                            if is_fatal_error(e):
                                raise RuntimeError(f"页面状态异常：{str(e)[:120]}")
                            if any_cas_login(page):
                                raise RuntimeError("会话已过期")
                            r = {"code": t["code"], "name": t.get("name", ""), "ban": t.get("ban", ""),
                                 "state": "error", "detail": f"检测异常：{str(e)[:120]}", "kxrs": None,
                                 "submitted": False, "submit_ok": False, "submit_msg": ""}
                            log(label, f"检测 {t['code']} 出错：{e}", "err")
                            try:
                                await close_all_promts(page)
                            except Exception:
                                pass
                            try:
                                zx, rep = await prepare_and_refresh_list(page, label, mode)
                            except RateLimitedError:
                                r["state"] = "ratelimit"
                                r["detail"] = "账号访问太频繁，已进入冷却"
                            except Exception as e2:
                                if is_fatal_error(e2):
                                    raise RuntimeError(f"页面状态异常：{str(e2)[:120]}")

                        if r["state"] == "absent":
                            if tmode == "auto" and mode != last_mode:
                                continue  # 自动模式：留给另一个课程范围再找
                            r["state"] = "notfound"
                            r["detail"] = f"未在课程范围 {mode} 列表中找到该课程（{r['detail']}）"

                        if tmode == "auto":
                            auto_done.add(t["code"])
                        results.append(r)

                        if r["state"] == "free":
                            log(label, f"{self_ban(r)} {r['name'] or r['code']}：{r['detail']}", "hit")
                        elif r["state"] == "grabbed":
                            log(label, f"🎉 抢课成功：{r['name']}（{r['ban']}班）{r['submit_msg']}：{r['detail']}", "ok")
                            grabbed_now = r
                            break
                        elif r["state"] == "submit_fail":
                            msg = r.get("submit_msg", "")
                            if "时间冲突" in msg:
                                if allow_conflict:
                                    log(label, f"⚠ {r['name']}（{r['ban']}班）已勾选“允许时间冲突”仍被拒：{msg}（继续重试，不跳过）", "warn")
                                else:
                                    r["state"] = "conflict"
                                    log(label, f"⚠ {r['name']}（{r['ban']}班）与已选课程时间冲突：{msg}。本账号不再尝试这门课（如需强行冲突选课，把 accounts.json 的 allow_time_conflict 改为 true 后重启）", "warn")
                            elif any(k in msg for k in ("人数上限", "已满", "满员", "人数已满", "无余量")):
                                log(label, f"· {r['name']}（{r['ban']}班）提交被拒：{msg}（多半是刚被抢走/已满）", "warn")
                            else:
                                log(label, f"✗ 提交失败 {r['name']}（{r['ban']}班）：{msg}", "err")
                            if "频繁" in msg or "验证码" in msg or "安全" in msg:
                                log(label, "疑似触发系统风控，暂停 120 秒…", "warn")
                                await asyncio.sleep(120)
                            elif any(k in msg for k in ("学分上限", "门数", "超过上限", "已达上限", "不能超过")):
                                account_state_update(acc, status="⚠ 选课受限，已停止：" + msg[:60])
                                log(label, "触发选课学分/门数限制，本账号停止自动抢课，请手动处理。", "err")
                                return
                        elif r["state"] == "ratelimit":
                            log(label, f"⚠ 触发频率保护（账号访问太频繁），本轮中止，冷却 {int(cooldown_s)} 秒…", "warn")
                            rl_hit = True
                            break
                        elif r["state"] == "mismatch":
                            log(label, f"⚠ {r['code']} {r['name']}：{r['detail']}（未提交，请核对清单字段）", "warn")
                        elif r["state"] == "notfound":
                            log(label, f"· {r['code']} {r['name']}：{r['detail']}", "info")
                        else:
                            # 每轮都简要打印状态，方便看日志确认在跑
                            log(label, f"· {r['code']} {r['name']}（{r['ban']}班）：{r['detail'] or r['state']}", "info")

                if prep_abort:
                    await asyncio.sleep(min(6, interval))
                    continue

                account_targets_update(acc, results)

                if rl_hit:
                    account_state_update(acc, status=f"频率保护，冷却 {int(cooldown_s)} 秒")
                    last_pace[0] = 0.0
                    await asyncio.sleep(cooldown_s)
                    account_state_update(acc, status="冷却结束，继续扫描")
                    continue

                if grabbed_now:
                    got_n = len([t for t in STATE["accounts"].get(label, {}).get("targets", []) if t.get("state") == "grabbed"])
                    if stop_after_first and got_n >= max_n:
                        account_state_update(acc, status=f"✅ 已抢到 {got_n} 门（达到上限）：" + (grabbed_now["name"] or grabbed_now["code"]))
                        return
                    account_state_update(acc, status=f"✅ 已抢到 {got_n}/{max_n if max_n else '∞'} 门，继续下一轮")
                    # 不停止时，下轮跳过已抢到的
                    await page.wait_for_timeout(1500)

                # 对齐 30 秒节奏
                elapsed = time.monotonic() - t_start
                wait_left = max(0.5, interval - elapsed)
                with STATE_LOCK:
                    STATE["accounts"][label]["last_scan"] = datetime.now().strftime("%H:%M:%S")
                end_at = time.time() + wait_left
                account_state_update(acc, status="等待下一次刷新", window_end=end_at)
                while time.time() < end_at:
                    remain = max(0.0, end_at - time.time())
                    account_state_update(acc, next_in=round(remain, 1))
                    if args.dry_run:
                        break
                    await asyncio.sleep(0.25)
                account_state_update(acc, next_in=None, window_end=None)
                if args.dry_run:
                    account_state_update(acc, status="dry-run 完成（未提交）")
                    log(label, "dry-run：只扫描一轮，结束。")
                    return

                # 定期重建 context：防止长时间运行后 Playwright 页面/对象失效
                if max_cycles and ctx_cycles >= max_cycles:
                    raise RuntimeError(f"__REBUILD__:已运行 {ctx_cycles} 轮")
                if max_minutes and (time.time() - ctx_started) >= max_minutes * 60:
                    raise RuntimeError(f"__REBUILD__:已运行 {int((time.time() - ctx_started) / 60)} 分钟")

        except Exception as e:
            msg = str(e)
            if msg.startswith("__REBUILD__"):
                log(label, f"定期重建浏览器会话（{msg.split(':', 1)[-1]}），清理页面状态后继续…", "info")
                account_state_update(acc, status="定期重建会话中")
                if ctx is not None:
                    try:
                        await ctx.close()
                    except Exception:
                        pass
                await asyncio.sleep(0.8)
                continue
            log(label, f"账号循环异常：{msg[:200]}，重建浏览器会话后继续…", "err")
            account_state_update(acc, status="异常恢复：重建会话中")
            if "登录失败" in msg and ("密码" in msg or "锁定" in msg):
                account_state_update(acc, status="❌ " + msg[:100])
                log(label, "账号或密码错误/被锁定，停止该账号。", "err")
                return
            if ctx is not None:
                try:
                    await ctx.close()
                except Exception:
                    pass
            if args.dry_run:
                return
            await asyncio.sleep(4)
            continue


def self_ban(r):
    return f"{r.get('ban') or ''}班"


# ---------------------------------------------------------------- 本地监控面板（端口）
def _render_dashboard() -> str:
    with STATE_LOCK:
        snapshot = json.loads(json.dumps(STATE, ensure_ascii=False))

    def esc(x):
        return html.escape(str(x if x is not None else ""))

    CSS_STATE = {
        "full": ("已满", "#b45309", "#fef3c7"),
        "free": ("有余量", "#15803d", "#dcfce7"),
        "grabbed": ("✅ 已选上", "#15803d", "#bbf7d0"),
        "unknown": ("未知", "#6b7280", "#f3f4f6"),
        "pending": ("待扫描", "#6b7280", "#f3f4f6"),
        "notfound": ("未找到", "#b91c1c", "#fee2e2"),
        "nosel": ("已选/不可选", "#1d4ed8", "#dbeafe"),
        "submit_fail": ("提交失败", "#b91c1c", "#fee2e2"),
        "error": ("异常", "#b91c1c", "#fee2e2"),
        "empty": ("无教学班", "#6b7280", "#f3f4f6"),
        "noban": ("班号不符", "#b91c1c", "#fee2e2"),
        "ratelimit": ("频率保护中", "#92400e", "#fef3c7"),
        "conflict": ("时间冲突", "#b91c1c", "#fee2e2"),
        "mismatch": ("信息不符", "#b91c1c", "#fee2e2"),
        "absent": ("列表无此课", "#6b7280", "#f3f4f6"),
    }

    acc_html = []
    for label, a in snapshot.get("accounts", {}).items():
        rows = []
        for t in a.get("targets", []):
            st = t.get("state", "pending")
            txt, col, bg = CSS_STATE.get(st, (st, "#374151", "#f3f4f6"))
            rows.append(
                f"<tr>"
                f"<td><b>{esc(t.get('code'))}</b><br><span class='muted'>{esc(t.get('name'))}</span></td>"
                f"<td style='text-align:center'>{esc(t.get('ban') or '-')}</td>"
                f"<td><span class='pill' style='color:{col};background:{bg}'>{esc(txt)}</span></td>"
                f"<td class='detail'>{esc(t.get('detail') or '')}</td>"
                f"</tr>"
            )
        nxt = a.get("next_in")
        nxt_txt = f"下一次刷新：{nxt:.0f} 秒后" if isinstance(nxt, (int, float)) else ""
        logs = "".join(
            f"<div class='logline lv-{esc(l.get('lv'))}'><span class='lt'>{esc(l.get('t'))}</span> {esc(l.get('msg'))}</div>"
            for l in a.get("logs", [])[-40:]
        )
        acc_html.append(
            f"""<div class="card">
              <div class="card-head">
                <div><span class="who">{esc(label)}</span> <span class="muted">账号 {esc(a.get('username'))}</span></div>
                <div class="status">{esc(a.get('status'))}</div>
              </div>
              <div class="meta">第 {esc(a.get('cycle'))} 轮 · 上次扫描 {esc(a.get('last_scan') or '-')} · 间隔 {esc(a.get('interval'))} 秒 · {esc(nxt_txt)}</div>
              <table>
                <thead><tr><th>课程</th><th>班号</th><th>状态</th><th>实时余量 / 说明</th></tr></thead>
                <tbody>{''.join(rows)}</tbody>
              </table>
              <div class="logs">{logs or '<span class="muted">等待日志…</span>'}</div>
            </div>"""
        )

    return f"""<!doctype html>
<html lang="zh-CN"><head><meta charset="utf-8">
<meta http-equiv="refresh" content="2">
<title>陕师大公共任选 · 抢课监控</title>
<style>
  * {{ box-sizing: border-box; }}
  body {{ margin: 0; padding: 18px 22px; background: #0f172a; color: #e2e8f0;
         font-family: "Microsoft YaHei", "PingFang SC", system-ui, sans-serif; font-size: 13px; }}
  h1 {{ font-size: 18px; margin: 0 0 4px; }}
  .sub {{ color: #94a3b8; margin-bottom: 16px; font-size: 12px; }}
  .grid {{ display: flex; flex-direction: column; gap: 16px; }}
  .card {{ background: #1e293b; border: 1px solid #334155; border-radius: 12px; padding: 14px 16px; }}
  .card-head {{ display: flex; justify-content: space-between; align-items: center; gap: 12px; flex-wrap: wrap; }}
  .who {{ font-size: 16px; font-weight: 700; color: #f8fafc; }}
  .status {{ font-weight: 700; color: #7dd3fc; }}
  .muted {{ color: #94a3b8; }}
  .meta {{ margin: 4px 0 10px; color: #94a3b8; font-size: 12px; }}
  table {{ width: 100%; border-collapse: collapse; }}
  th {{ text-align: left; color: #94a3b8; font-weight: 600; font-size: 12px; padding: 6px 8px; border-bottom: 1px solid #334155; }}
  td {{ padding: 7px 8px; border-bottom: 1px solid #273449; vertical-align: top; }}
  td.detail {{ color: #cbd5e1; }}
  .pill {{ display: inline-block; padding: 2px 8px; border-radius: 999px; font-weight: 700; font-size: 12px; white-space: nowrap; }}
  .logs {{ margin-top: 10px; background: #0b1220; border: 1px solid #1f2a3d; border-radius: 8px;
           padding: 8px 10px; max-height: 220px; overflow-y: auto; font-family: Consolas, "Microsoft YaHei", monospace; font-size: 12px; }}
  .logline {{ padding: 2px 0; color: #cbd5e1; word-break: break-word; }}
  .logline .lt {{ color: #64748b; margin-right: 6px; }}
  .lv-hit {{ color: #fde68a; font-weight: 700; }}
  .lv-ok {{ color: #86efac; font-weight: 700; }}
  .lv-err {{ color: #fca5a5; }}
  .lv-warn {{ color: #fcd34d; }}
</style></head>
<body>
  <h1>陕西师范大学 · 公共任选课捡漏监控</h1>
  <div class="sub">启动时间 {esc(snapshot.get('started'))} ｜ 更新时间 {esc(snapshot.get('updated'))} ｜ 每 2 秒自动刷新页面</div>
  <div class="grid">{''.join(acc_html) or '<div class="card">等待账号启动…</div>'}</div>
</body></html>"""


class _DashHandler(BaseHTTPRequestHandler):
    def do_GET(self):
        try:
            if self.path.startswith("/api/state"):
                body = json.dumps(STATE, ensure_ascii=False).encode("utf-8")
                self.send_response(200)
                self.send_header("Content-Type", "application/json; charset=utf-8")
                self.send_header("Cache-Control", "no-store")
                self.end_headers()
                self.wfile.write(body)
                return
            body = _render_dashboard().encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            self.wfile.write(body)
        except Exception:
            try:
                self.send_response(500)
                self.end_headers()
            except Exception:
                pass

    def log_message(self, *a):
        pass


def start_dashboard(port: int):
    try:
        srv = ThreadingHTTPServer(("127.0.0.1", port), _DashHandler)
    except OSError as e:
        print(f"[面板] 端口 {port} 无法监听（{e}），跳过本地面板。", flush=True)
        return None
    th = threading.Thread(target=srv.serve_forever, daemon=True)
    th.start()
    print(f"[面板] 本地监控面板已启动：http://127.0.0.1:{port}", flush=True)
    return srv


# ---------------------------------------------------------------- 入口
async def main_async(cfg, args):
    accounts = cfg["accounts"]
    if args.account:
        accounts = [a for a in accounts if str(a["username"]) == str(args.account)]
        if not accounts:
            raise SystemExit(f"配置里没有账号 {args.account}")
    targets = cfg["targets"]
    if not accounts:
        raise SystemExit("accounts.json 里没有配置账号")
    if not targets:
        raise SystemExit("accounts.json 里没有配置目标课程")

    with STATE_LOCK:
        STATE["config"] = {
            "interval": args.interval or cfg["interval_seconds"],
            "stop_after_first": cfg["stop_after_first"] and not args.all,
            "dry_run": args.dry_run,
            "targets": targets,
        }

    async with async_playwright() as pw:
        browser = await pw.chromium.launch(
            channel="msedge",
            headless=(not args.headed) and bool(cfg.get("headless", True)),
            args=["--disable-blink-features=AutomationControlled"],
        )
        tasks = []
        for i, acc in enumerate(accounts):
            # 两个号错开 2.5 秒，避免同一瞬间一起请求
            tasks.append(asyncio.create_task(run_account(browser, acc, targets, cfg, args, start_delay=i * 2.5)))
        try:
            await asyncio.gather(*tasks)
            if not args.dry_run:
                # 所有账号都结束（被抓到/出错）时保持进程，方便看面板；Ctrl+C 退出
                print("\n所有账号的主循环已结束（可能已抢到/停止）。面板仍可查看；按 Ctrl+C 退出。", flush=True)
                while True:
                    await asyncio.sleep(3600)
        except asyncio.CancelledError:
            pass
        finally:
            try:
                await browser.close()
            except Exception:
                pass


def main():
    try:
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    except Exception:
        pass
    ap = argparse.ArgumentParser(description="陕师大公共任选课捡漏自动抢课脚本")
    ap.add_argument("--dry-run", action="store_true", help="只扫描一轮，不提交选课")
    ap.add_argument("--headed", action="store_true", help="显示浏览器窗口")
    ap.add_argument("--all", action="store_true", help="抢到一门后继续抢其他课程")
    ap.add_argument("--account", default="", help="只运行指定学号")
    ap.add_argument("--interval", type=float, default=0, help="刷新间隔秒数（默认用 accounts.json 的 30）")
    ap.add_argument("--no-dashboard", action="store_true", help="不启动本地监控面板")
    ap.add_argument("--config", default="", help="指定配置文件路径（默认 accounts.json，演练时可指向临时配置）")
    ap.add_argument("--targets", default="", help="临时覆盖抢课清单，按优先级顺序：CODE:BAN[:模式],...（模式 zxggrx=公共任选、zxbnj=本年级专业，可省略自动判断；如 GE2012149:002:zxggrx,GE2011001:001:zxbnj），不写盘")
    ap.add_argument("--max-courses", type=int, default=-1, help="临时覆盖每号最多抢几门（0=不限）")
    args = ap.parse_args()

    if args.config:
        global CFG_PATH
        CFG_PATH = Path(args.config).resolve()
    cfg = load_config()
    if args.max_courses >= 0:
        cfg["max_courses_per_account"] = args.max_courses
    if args.targets:
        parsed = []
        for part in args.targets.replace("，", ",").split(","):
            part = part.strip()
            if not part:
                continue
            bits = part.split(":")
            code = bits[0].strip().upper()
            ban = bits[1].strip() if len(bits) > 1 and bits[1].strip() else "001"
            item = {"code": code, "name": "", "ban": ban}
            if len(bits) > 2 and bits[2].strip():
                item["kcfw"] = bits[2].strip()
            parsed.append(item)
        if not parsed:
            raise SystemExit("--targets 解析为空，格式应为 CODE:BAN,CODE:BAN")
        cfg["targets"] = parsed
    port = int(cfg.get("dashboard_port") or 8765)
    if not args.no_dashboard:
        start_dashboard(port)

    print("=" * 70, flush=True)
    print(" 陕西师范大学 · 公共任选课捡漏抢课", flush=True)
    print(f" 目标课程：{[t['code'] + '(' + str(t.get('ban', '')) + '班)' for t in cfg['targets']]}", flush=True)
    print(f" 刷新间隔：{args.interval or cfg['interval_seconds']} 秒 | 账号数：{len(cfg['accounts'])} | dry-run：{args.dry_run}", flush=True)
    print("=" * 70, flush=True)

    try:
        asyncio.run(main_async(cfg, args))
    except KeyboardInterrupt:
        print("\n已手动停止。", flush=True)


if __name__ == "__main__":
    main()
