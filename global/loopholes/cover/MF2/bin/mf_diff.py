#!/usr/bin/env python3
"""mf_diff.py <region/cc> <old exe> <new exe> <fixes.json>: run every test set of the model (the compat inputs of
y2026/tools/check_model_2025.py: legacy grid, global grid, kernel extras, results/cases.jsonl, FT grids; each global set
also with every 2025 year/date moved to 2026) plus the MF probe lines, with the old and the new exe. Every output
line that moved must be explained by a fix: the fix's trigger (a Python expression over the input line `L`,
household `H`, company `C`, first adult `A`, year `Y`) holds and every charge that moved matches one of the fix's
charge patterns. Writes work/diff/<cc>.json and prints a summary; exit 1 on an unexplained change."""
import json, os, sys, re, datetime
G = os.path.expanduser("global")
MF = os.path.join(G, "loopholes", "cover", "MF2")
MF1 = os.path.join(G, "loopholes", "cover", "MF")
sys.path.insert(0, os.path.join(G, "y2026", "tools"))
sys.path.insert(0, os.path.join(MF1, "bin"))
import check_model_2025 as cm  # noqa
import mf_probe  # noqa
c21 = cm.c21

def to2026(s):
    try:
        j = json.loads(s)
    except Exception:
        return s
    def fix(o):
        if isinstance(o, dict):
            return {k: (2026 if k == "year" and o[k] == 2025 else fix(v)) for k, v in o.items()}
        if isinstance(o, list):
            return [fix(x) for x in o]
        if isinstance(o, str) and re.match(r"^2025-\d\d-\d\d$", o):
            return "2026" + o[4:]
        return o
    return json.dumps(fix(j))

def charges(o):
    out = {}
    for c in o.get("taxes") or []:
        k = (c.get("tax", ""), c.get("event", ""), c.get("oecd", ""))
        out[k] = out.get(k, 0) + (c.get("due") or 0)
    return out

class D(dict):
    def __getattr__(self, k):
        v = self.get(k, 0)
        return D(v) if isinstance(v, dict) else v

def ctx(inp):
    try:
        L = json.loads(inp)
    except Exception:
        return None
    if not isinstance(L, dict):
        return None
    H = L.get("household") if isinstance(L.get("household"), dict) else (L if "adults" in L else {})
    C = L.get("company") if isinstance(L.get("company"), dict) else {}
    ad = (H.get("adults") or [{}]) if isinstance(H, dict) else [{}]
    Y = L.get("year") or (H.get("year") if isinstance(H, dict) else None) or 2025
    adults = [D(a) for a in ad if isinstance(a, dict)]
    return {"L": D(L), "H": D(H or {}), "C": D(C), "A": D(ad[0] if ad and isinstance(ad[0], dict) else {}),
            "AS": adults, "Y": Y, "SE": sum((a.get("selfEmployment") or 0) for a in adults),
            "INC": lambda k: sum((i.get("amount") or 0) for i in (L.get("incomes") or []) if isinstance(i, dict) and i.get("kind") == k),
            "DISP": lambda k: [D(d) for d in (L.get("disposals") or []) if isinstance(d, dict) and d.get("kind") == k],
            "company": (L.get("entity") == "company"), "any": any, "sum": sum, "len": len, "max": max, "min": min}

def main():
    rel, old, new, fx = sys.argv[1:5]
    cc = rel.split("/")[1].upper()
    fixes = json.load(open(fx))
    d = os.path.join(G, rel, "lean")
    sets = []
    for name, args, data in cm.inputs(d):
        sets.append((name, args, data))
        if "--global" in args:
            sets.append((name + "@2026", args, "".join(to2026(l) + "\n" for l in data.splitlines() if l.strip())))
    pl = []
    for y in (2025, 2026):
        pl += mf_probe.lines_for(cc if cc in mf_probe.META else cc, y)[2]
        pl += [json.loads(l) for l in fixes.get("_probe_lines", {}).get(str(y), [])]
    sets.append(("mf_probe", ["--global"], "".join(json.dumps(l) + "\n" for l in pl)))
    for i, extra in enumerate(fixes.get("_extra_lines", [])):
        sets.append((f"mf_extra{i}", ["--global"], "".join(json.dumps(l) + "\n" for l in extra)))
    res = {"project": rel, "old": old, "new": new, "at": datetime.datetime.utcnow().isoformat() + "Z", "sets": [], "moved": []}
    unexplained = 0; tot = {"lines": 0, "moved": 0, "explained": 0}
    pats = {f: [re.compile(p) for p in v.get("charges", [])] for f, v in fixes.items() if not f.startswith("_")}
    for name, args, data in sets:
        ins = [l.strip() for l in data.splitlines() if l.strip()]
        o = [l for l in c21.run([old] + args, data)[1].splitlines() if l.strip()]
        n = [l for l in c21.run([new] + args, data)[1].splitlines() if l.strip()]
        row = {"set": name, "lines": len(o), "moved": 0, "explained": 0, "len_ok": len(o) == len(n)}
        if len(o) != len(n):
            unexplained += 1
        for k, (x, y) in enumerate(zip(o, n)):
            tot["lines"] += 1
            if x == y:
                continue
            row["moved"] += 1; tot["moved"] += 1
            try:
                jo, jn = json.loads(x), json.loads(y)
            except Exception:
                jo, jn = {}, {}
            co, cn = charges(jo), charges(jn)
            ch = {"|".join(kk): [co.get(kk), cn.get(kk)] for kk in set(co) | set(cn) if co.get(kk) != cn.get(kk)}
            other = sorted(kk for kk in set(jo) | set(jn) if kk not in ("taxes", "total", "net", "byOecd", "borne", "pit")
                           and jo.get(kk) != jn.get(kk))
            c = ctx(ins[k]) if k < len(ins) else None
            why = []
            for f, v in fixes.items():
                if f.startswith("_") or c is None:
                    continue
                try:
                    trig = bool(eval(v["trigger"], {}, c))
                except Exception:
                    trig = False
                if trig:
                    why.append(f)
            allow = set(fixes.get("_allow_other", []))
            if c is not None and c["Y"] not in (2025, 2026, "2025", "2026") and not ch:
                allow |= {"unsupported"}   # a year outside the model: the heading list of what is not computed
            if not ch and other == ["unsupported"]:
                added = set(jn.get("unsupported") or []) - set(jo.get("unsupported") or [])
                gone = set(jo.get("unsupported") or []) - set(jn.get("unsupported") or [])
                if not gone and added and all("not modelled (grade C)" in a for a in added):
                    allow |= {"unsupported"}   # a date in a period outside the model: the new heading is listed, not computed
            ok_ch = all(any(p.search(kk) for f in why for p in pats[f]) for kk in ch)
            okx = bool((bool(why) and ok_ch and set(other) <= allow) or (not ch and other and set(other) <= allow))
            if not ch and other and set(other) <= allow:
                why = why or ["_coverage"]
            row["explained"] += okx; tot["explained"] += okx
            if not okx:
                unexplained += 1
            nexp = sum(1 for r in res["moved"] if r["explained"])
            if (not okx and len(res["moved"]) < 3000) or (okx and nexp < 300 and (ch or nexp < 20)):
                res["moved"].append({"set": name, "line": k + 1, "id": (jo.get("id") or jn.get("id")), "fixes": why,
                                     "explained": okx, "total": [jo.get("total"), jn.get("total")], "charges": ch,
                                     "other": other, "input": ins[k][:600] if k < len(ins) else ""})
        res["sets"].append(row)
    res["total"] = tot; res["unexplained"] = unexplained
    os.makedirs(os.path.join(MF, "work", "diff"), exist_ok=True)
    tag = os.environ.get("MF_TAG", "")
    json.dump(res, open(os.path.join(MF, "work", "diff", f"{cc.lower()}{'.' + tag if tag else ''}.json"), "w"), indent=1)
    print(json.dumps({"project": rel, **tot, "unexplained": unexplained,
                      "sets_moved": {r["set"]: r["moved"] for r in res["sets"] if r["moved"]}}))
    return 1 if unexplained else 0

if __name__ == "__main__":
    sys.exit(main())
