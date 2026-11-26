#!/usr/bin/env python3
"""pprobe2.py CC ...: a pension of 40,000 / 150,000 / 400,000 USD at 67 (adults[].pension and an incomes[] pension
record), and the same amounts as wages; per model and year the income-tax heading (1100) of each line."""
import json, os, sys
sys.argv, _a = ["x"], sys.argv
sys.path.insert(0, os.path.expanduser("global/loopholes/cover/MF3/bin"))
import relayer as R  # noqa
sys.argv = _a
AM = (40000, 150000, 400000)
for cc in [a.upper() for a in sys.argv[1:]]:
    m = R.META[cc]
    fx = m.get("fx") or 1.0
    for y in m.get("years", [2025]):
        ls = []
        for a in AM:
            W = int(round(a * fx))
            for k in ("wages", "pension"):
                ls.append({"schema": "global/2.0", "entity": "household", "year": y,
                           "household": {"adults": [{"age": 67, k: W}], "married": False, "children": []}, "id": f"{k}{a}"})
            ls.append({"schema": "global/2.0", "entity": "household", "year": y,
                       "household": {"adults": [{"age": 67}], "married": False, "children": []}, "id": f"rec{a}",
                       "incomes": [{"kind": "pension", "amount": W}]})
        data = "".join(json.dumps(l) + "\n" for l in ls)
        o = [json.loads(l) for l in R.c21.run([m["exe"], "--global"], data)[1].splitlines() if l.strip()]
        row = []
        for j in o:
            row.append(f"{j.get('id')}={(j.get('byOecd') or {}).get('1100', 0)}")
        print(cc, y, m.get("currency"), " ".join(row))
