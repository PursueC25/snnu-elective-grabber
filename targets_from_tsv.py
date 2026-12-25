# -*- coding: utf-8 -*-
"""把教务处导出的选课清单（Excel 复制出来的 TSV）转成 snnu_grab.py 的 targets 配置。

支持列（中文表头，顺序不限，多余列自动忽略）：
  课程代码 课程名称 学分 上课班号 授课方式 周次 节次 上课地点 所在校区 课程属性
备注会被忽略；课程代码/上课班号必填。

用法：
  python targets_from_tsv.py 清单.txt            # 预览生成的 targets（JSON）
  python targets_from_tsv.py 清单.txt --write    # 直接写入 accounts.json 的 targets（其它配置不变）
（不传文件则从剪贴板/标准输入读取，Ctrl+Z 回车结束）
"""
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
CFG = ROOT / "accounts.json"

ALIASES = {
    "code": ["课程代码", "课程号", "课号"],
    "name": ["课程名称", "课程名"],
    "xf": ["学分"],
    "ban": ["上课班号", "教学班", "班号"],
    "skfs": ["授课方式", "授课形式"],
    "zc": ["周次", "上课周次"],
    "jc": ["节次", "上课节次", "时间"],
    "skdd": ["上课地点", "地点", "教室"],
    "xqmc": ["所在校区", "校区"],
    "attr": ["课程属性", "课程类别", "属性"],
}


def split_cells(line: str):
    if "\t" in line:
        return [c.strip() for c in line.split("\t")]
    if "|" in line and line.count("|") >= 4:
        return [c.strip() for c in line.strip("|").split("|")]
    return [c.strip() for c in re.split(r"\s{2,}", line.strip())]


def norm_ban(v: str) -> str:
    v = str(v or "").strip()
    return v.zfill(3) if v.isdigit() and len(v) < 3 else v


def parse(text: str):
    lines = [l for l in text.replace("\r", "").split("\n") if l.strip()]
    if not lines:
        raise SystemExit("清单为空")
    header = split_cells(lines[0])
    idx = {}
    for key, names in ALIASES.items():
        for i, h in enumerate(header):
            if any(n == h or n in h for n in names):
                idx[key] = i
                break
    if "code" not in idx:
        raise SystemExit("表头里找不到『课程代码』列，当前表头：" + str(header))
    targets = []
    for line in lines[1:]:
        cells = split_cells(line)
        if len(cells) <= idx["code"]:
            continue
        def g(k):
            i = idx.get(k)
            return cells[i].strip() if i is not None and i < len(cells) else ""
        code = g("code").upper()
        if not code or code == "课程代码":
            continue
        t = {"code": code, "name": g("name"), "ban": norm_ban(g("ban") or "001")}
        if g("xf"):
            t["xf"] = g("xf")
        if g("skfs"):
            t["skfs"] = g("skfs").replace("授课", "").replace("方式", "").strip() or g("skfs")
        if g("zc"):
            t["zc"] = g("zc")
        if g("jc"):
            t["jc"] = g("jc")
        if g("skdd"):
            t["skdd"] = g("skdd")
        if g("xqmc"):
            t["xqmc"] = g("xqmc")
        attr = g("attr")
        if attr:
            t["attr"] = attr
            if "通识" in attr or "公共任选" in attr or ("任选" in attr and "专业" not in attr):
                t["kcfw"] = "zxggrx"
            elif any(k in attr for k in ("必修", "限选", "专业", "辅修", "计划")):
                t["kcfw"] = "zxbnj"
        targets.append(t)
    return targets


def main():
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    write = "--write" in sys.argv
    if args:
        text = Path(args[0]).read_text(encoding="utf-8-sig")
    else:
        print("请粘贴清单（含表头），输入完按 Ctrl+Z 回车：", file=sys.stderr)
        text = sys.stdin.read()
    targets = parse(text)
    if not targets:
        raise SystemExit("没有解析到任何课程行")
    print(json.dumps(targets, ensure_ascii=False, indent=2))
    if write:
        cfg = json.loads(CFG.read_text(encoding="utf-8"))
        cfg["targets"] = targets
        CFG.write_text(json.dumps(cfg, ensure_ascii=False, indent=2), encoding="utf-8")
        print(f"\n已写入 accounts.json：{len(targets)} 门目标（优先级按清单顺序）", file=sys.stderr)


if __name__ == "__main__":
    try:
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    except Exception:
        pass
    main()
