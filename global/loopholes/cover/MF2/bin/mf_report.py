#!/usr/bin/env python3
"""mf_report.py <region/cc>: write cover/MF/changes/<cc>.md (provision, before/after of every moved output grouped
by the fix that explains it, probe rates before/after) and append one line per fix to cover/MF/FIXED.jsonl.
Reads work/cfg/<cc>.json (fixes with id, error, source, statute), work/cfg/<cc>.fixes.json, work/diff/<cc>.json,
work/probe_before.json and a fresh probe of the new exe."""
import json, os, sys, collections, datetime, subprocess
MF = os.path.expanduser("global/loopholes/cover/MF2")
sys.path.insert(0, os.path.expanduser("global/loopholes/cover/MF/bin"))
import mf_probe  # noqa


def main():
    rel = sys.argv[1]
    cc = rel.split("/")[1]
    CC = cc.upper()
    cfg = json.load(open(os.path.join(MF, "work", "cfg", f"{cc}.json")))
    fx = json.load(open(os.path.join(MF, "work", "cfg", f"{cc}.fixes.json")))
    d = json.load(open(os.path.join(MF, "work", "diff", f"{cc}.json")))
    pb = json.load(open(os.path.join(MF, "work", f"probe_before_{cc}.json"))).get(CC, {})
    pa = mf_probe.probe(CC)
    by = collections.defaultdict(list)
    for m in d["moved"]:
        by[",".join(m["fixes"]) or "-"].append(m)
    nmoved = d["total"]["moved"]
    L = [f"# {CC}: statutory corrections (MF2)", "",
         f"Model `{rel}`; old exe `{os.path.basename(d['old'])}`, new exe `{os.path.basename(d['new'])}`; run {d['at']}.", "",
         "## Provisions", "", cfg.get("doc2", ""), "",
         "## Test sets (old exe vs new exe, both years: each global set also with every 2025 date moved to 2026)", "",
         f"Lines {d['total']['lines']}, moved {nmoved}, explained {d['total']['explained']}, unexplained {d['unexplained']}.", "",
         "| set | lines | moved | explained |", "|---|---|---|---|"]
    for r in d["sets"]:
        if r["moved"]:
            L.append(f"| {r['set']} | {r['lines']} | {r['moved']} | {r['explained']} |")
    L += ["", "Fixes and their triggers (a moved line is explained when a trigger holds and every charge that moved belongs to a triggered fix):", ""]
    for k, v in fx.items():
        if not k.startswith("_"):
            L.append(f"* `{k}`: trigger `{v['trigger']}`; charges `{'`, `'.join(v['charges'])}`")
    if fx.get("_allow_other"):
        L.append(f"* fields that may change on every line: {', '.join(fx['_allow_other'])} (a heading newly covered)")
    L += ["", "## Moved outputs by fix (examples: before -> after of each moved charge; null = no such charge before)", ""]
    for k, ms in sorted(by.items(), key=lambda x: -len(x[1])):
        withch = [m for m in ms if m["charges"]]
        L.append(f"### {k} ({len(ms)} recorded, {len(withch)} with charges moved)")
        for m in withch[:6]:
            L.append(f"* {m['set']} `{m['id']}`: total {m['total'][0]} -> {m['total'][1]}; " +
                     "; ".join(f"{c}: {a} -> {b}" for c, (a, b) in list(m["charges"].items())[:5]))
        if not withch:
            L.append(f"* only {', '.join(sorted(set(o for m in ms for o in m['other'])))} changed")
        L.append("")
    L += ["## Probe (tax change as % of 5 x a USD 50,000 wage added to one head; coDividend: company tax change when half its profit is a dividend from a 100 % subsidiary)", "",
          "| year | head | before | after |", "|---|---|---|---|"]
    for y in ("2025", "2026"):
        for h in mf_probe.HEADS:
            b, a = pb.get(y, {}).get(h), pa.get(y, {}).get(h)
            if b != a:
                L.append(f"| {y} | {h} | {b} | {a} |")
    open(os.path.join(MF, "changes", f"{cc}.md"), "w").write("\n".join(L) + "\n")
    cnt = collections.Counter(f for m in d["moved"] for f in m["fixes"])
    with open(os.path.join(MF, "FIXED.jsonl"), "a") as fo:
        for f in cfg["fixes"]:
            if not f.get("id") or f.get("by") != "MF2":
                continue
            fo.write(json.dumps({"error": f.get("error"), "source": f.get("source"), "country": CC,
                                 "years": f.get("years", [2025, 2026]),
                                 "provision": f.get("statute") or f.get("provision"),
                                 "files": [f"{rel}/lean/*Global/MF.lean", f"{rel}/lean/*Global/Main.lean"],
                                 "tests_before": {"sets": len(d["sets"]), "lines": d["total"]["lines"]},
                                 "tests_after": {"lines": d["total"]["lines"], "moved": nmoved,
                                                 "explained": d["total"]["explained"], "unexplained": d["unexplained"]},
                                 "outputs_changed": cnt.get(f["id"], 0),
                                 "note": f.get("note", ""), "at": datetime.datetime.now(datetime.timezone.utc).isoformat()},
                                ensure_ascii=False) + "\n")
    json.dump(pa, open(os.path.join(MF, "work", f"probe_after_{cc}.json"), "w"))
    print(json.dumps({"cc": CC, "moved": nmoved, "unexplained": d["unexplained"], "probe_after": pa}))


if __name__ == "__main__":
    main()
