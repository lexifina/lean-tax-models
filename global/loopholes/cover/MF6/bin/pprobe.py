#!/usr/bin/env python3
"""pprobe.py [CC ...]: an adult of 67 with 40,000 USD of wages vs the same amount as a pension (adults[].pension), every
model and year; prints the models whose pension line books no income tax while the wage line does.
Output: work/pprobe.json (per model and year: totals and the pension line's taxes)."""
import json, os, sys
sys.argv, _a = ["x"], sys.argv
sys.path.insert(0, os.path.expanduser("global/loopholes/cover/MF3/bin"))
import relayer as R  # noqa
sys.argv = _a
want = [a.upper() for a in sys.argv[1:]]
out = {}
for cc, m in sorted(R.META.items()):
    if want and cc not in want:
        continue
    exe = m.get("exe")
    if not exe or not os.path.exists(exe):
        continue
    W = int(round(40000 * (m.get("fx") or 1.0)))
    for y in m.get("years", [2025]):
        ls = []
        for k in ("wages", "pension"):
            ls.append({"schema": "global/2.0", "entity": "household", "year": y,
                       "household": {"adults": [{"age": 67, k: W}], "married": False, "children": []}, "id": k})
        data = "".join(json.dumps(l) + "\n" for l in ls)
        try:
            o = [json.loads(l) for l in R.c21.run([exe, "--global"], data)[1].splitlines() if l.strip()]
        except Exception as ex:
            out[f"{cc}/{y}"] = {"error": str(ex)[:200]}
            continue
        if len(o) != 2:
            out[f"{cc}/{y}"] = {"error": "lines", "n": len(o)}
            continue
        w, p = o
        pit = lambda j: sum(t.get("amount", 0) for t in j.get("taxes", []) if str(t.get("level", "")) not in ("social",)
                            and not str(t.get("code", "")).startswith("2"))
        out[f"{cc}/{y}"] = {"W": W, "wage_total": w.get("total"), "pension_total": p.get("total"),
                            "wage_taxes": [[t.get("code"), t.get("name") or t.get("tax"), t.get("amount")] for t in w.get("taxes", [])][:8],
                            "pension_taxes": [[t.get("code"), t.get("name") or t.get("tax"), t.get("amount")] for t in p.get("taxes", [])][:8],
                            "unsupported": p.get("unsupported"), "wage_oecd": w.get("byOecd"), "pension_oecd": p.get("byOecd")}
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "work", "pprobe.json"), "w"), indent=1, ensure_ascii=False)
bad = sorted({k.split("/")[0] for k, v in out.items() if not v.get("error") and (v["wage_oecd"] or {}).get("1100", 0) > 0 and not (v["pension_oecd"] or {}).get("1100", 0)})
print(len(out), "lines;", len(bad), "models with no tax on the pension:", " ".join(bad))
print("errors:", [k for k, v in out.items() if v.get("error")][:20])
