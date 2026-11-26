#!/usr/bin/env python3
"""MF6 item 1: move MF4's hand edits of generated MF.lean files into the MF configs.
fold patches -> config "foldRecords": [kinds]; `let x := h.<agg>;` patches -> flat fix "records": true; CO doc sentence.
Backups: work/cfgbak/<ver>.<cc>.json (once). Prints what it set."""
import json, os, re, glob, shutil, sys
C = os.path.expanduser("global/loopholes/cover")
sys.path.insert(0, f"{C}/MF6/bin")
import mf_gen as G  # noqa
AMT = G.AMT
os.makedirs(f"{C}/MF6/work/cfgbak", exist_ok=True)
out = {}
for pj in sorted(glob.glob(f"{C}/MF4/work/patches/*.json")):
    for p in json.load(open(pj)):
        if not p["file"].endswith("/MF.lean"):
            continue
        cc = os.path.basename(pj)[:2]
        ver = G.cfg_dir(cc)
        cp = f"{C}/{ver}/work/cfg/{cc}.json"
        bk = f"{C}/MF6/work/cfgbak/{ver}.{cc}.json"
        if not os.path.exists(bk):
            shutil.copy2(cp, bk)
        cfg = json.load(open(cp))
        for r in p["reps"]:
            old, new = r[0], r[1]
            m = re.search(r"foldRecords \[([^\]]*)\] g \(m\.route g\)", new)
            if m:
                ks = [k.strip().lstrip(".") for k in m.group(1).split(",")]
                cfg["foldRecords"] = ks
                if ", route := fun g => foldRecords" in new:
                    cfg["foldStyle"] = "after"
                out.setdefault(cc, []).append(f"foldRecords {ks}")
                continue
            m = re.search(r"let x := (h\.\w+);", old)
            if m and "isum ((g.incomes.filter" in new:
                agg = m.group(1)
                hits = [f for f in cfg["fixes"] if f["kind"] == "flat" and AMT.get(f["amt"], f["amt"]) == agg]
                if not hits:
                    # a hand-written rule (kind lean): the same edit in its code
                    if any(f["kind"] in ("lean", "colean") and new in f["code"] for f in cfg["fixes"]):
                        out.setdefault(cc, []).append(f"code {agg} (already)")
                        continue
                    codes = [f for f in cfg["fixes"] if f["kind"] in ("lean", "colean") and old in f["code"]]
                    assert len(codes) == 1 and codes[0]["code"].count(old) == 1, (cc, agg, len(codes))
                    codes[0]["code"] = codes[0]["code"].replace(old, new)
                    out.setdefault(cc, []).append(f"code {codes[0].get('id')} {agg}")
                    continue
                assert len(hits) == 1, (cc, agg, len(hits))
                hits[0]["records"] = True
                out.setdefault(cc, []).append(f"records {hits[0].get('id')} {agg}")
                continue
            m = re.search(r"let a := split g (h\.\w+);", old)
            if m and "isum ((g.incomes.filter" in new:
                agg = m.group(1)
                hits = [f for f in cfg["fixes"] if f["kind"] == "stack" and any(AMT.get(a) == agg for a in f["adds"])]
                assert len(hits) == 1, (cc, agg, len(hits))
                hits[0]["records"] = True
                out.setdefault(cc, []).append(f"records(stack) {hits[0].get('id')} {agg}")
                continue
            if cc == "co" and "2026" in new:
                s = "The 2026 key keeps its own figures (its minimum wage not re-read here)."
                add = (" 2026 (MF4): the same rule with SMMLV 2026 COP 1,750,905 (Decreto 1469 de 2025 art. 1, as cited in the "
                       "model's Y2026/Social.lean).")
                if add not in cfg["doc"]:
                    assert cfg["doc"].count(s) == 1
                    cfg["doc"] = cfg["doc"].replace(s, s + add)
                out.setdefault(cc, []).append("doc 2026 sentence")
                continue
            raise SystemExit(f"unhandled {pj}: {old[:80]}")
        json.dump(cfg, open(cp, "w"), indent=1, ensure_ascii=False)
        open(cp, "a").write("\n")
# layouts of earlier generator versions, read once from the live files (so a regeneration keeps them byte for byte)
for line in open(f"{C}/MF6/work/mflist.txt"):
    rel = line.strip().lstrip("./")
    cc = rel.split("/")[1]
    live = open(os.path.expanduser("global/") + rel).read()
    flags = []
    if "def addSE" not in live: flags.append("noAddSE")
    if "def payerOf" not in live: flags.append("noPayerOf")
    if "def otherPayer" not in live: flags.append("noOtherPayer")
    if "def viaRecord" not in live: flags.append("noViaRecord")
    if "def coCharges" not in live: flags.append("noCoCharges")
    if "-- base:" not in live: flags.append("oldDated")
    if "def dropDivs" in live: flags.append("dropDivs")
    if '(m.year == "2025" || m.year == "2026")' in live: flags.append("yearsBoth")
    if "gradeC" not in live and ("\n\n\ndef withMF" in live or "\n\n\n/-- MF4: `incomes[]`" in live): flags.append("blankBeforeWithMF")
    ver = G.cfg_dir(cc)
    cp = f"{C}/{ver}/work/cfg/{cc}.json"
    cfg = json.load(open(cp))
    if flags and cfg.get("_legacy") != flags:
        bk = f"{C}/MF6/work/cfgbak/{ver}.{cc}.json"
        if not os.path.exists(bk):
            shutil.copy2(cp, bk)
        cfg["_legacy"] = flags
        json.dump(cfg, open(cp, "w"), indent=1, ensure_ascii=False)
        open(cp, "a").write("\n")
        out.setdefault(cc, []).append(f"_legacy {flags}")
for k, v in sorted(out.items()):
    print(k, G.cfg_dir(k), "; ".join(v))
