#!/usr/bin/env python3
"""compat.py CC PRE_EXE NEW_EXE: lines without the concept keys must give byte-identical output, both years.
Inputs: the project's results/cases.jsonl (up to 300 lines, each in every model year) and a company grid that
exercises the kernel company fields. Writes cover/CXE/compat/<cc>.txt; exit 1 on any difference."""
import json, os, subprocess, sys, hashlib

CXE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
COVER = os.path.dirname(CXE)
META = json.load(open(f"{COVER}/data/meta.json"))


def run(exe, lines):
    r = subprocess.run(["nice", "-n", "10", exe, "--global"], input="\n".join(lines) + "\n", capture_output=True,
                       text=True, timeout=1800)
    return r.stdout


def grid(cc):
    m = META[cc]
    fx = m.get("fx") or 1
    U = lambda usd: int(usd * fx)
    years = [y for y in m.get("years", [2025]) if y in (2025, 2026)] or [2025]
    proj = m["exe"].split("/.lake/")[0]
    lines = []
    cases = f"{os.path.dirname(proj)}/results/cases.jsonl"
    if os.path.exists(cases):
        raw = [l for l in open(cases) if l.strip()][:300]
        for i, l in enumerate(raw):
            try:
                j = json.loads(l)
            except Exception:
                continue
            for y in years:
                k = dict(j)
                k["id"] = f"case{i}-{y}"
                k["year"] = y
                lines.append(json.dumps(k))
    base = {"turnover": U(5e6), "profit": U(1e6), "employees": 50, "assets": U(4e6), "payroll": U(1e6)}
    variants = [{}, {"exemptIncome": U(3e5)}, {"addBacks": U(3e5)}, {"dividendsReceived": U(3e5), "participationBp": 10000},
                {"dividendsReceived": U(3e5), "participationBp": 500}, {"lossesForward": U(3e5)},
                {"turnover": U(5e4), "employees": 2, "profit": U(1e4)}, {"profit": U(-2e5)},
                {"interestExpense": U(4e5), "ebitda": U(1e6), "debt": U(8e6), "equity": U(1e6)},
                {"flags": ["reit"]}, {"dividendsPaid": U(5e5)},
                {"paymentsAbroad": [{"kind": "dividend", "amount": U(2e5), "toCompany": True, "stakeBp": 10000}]}]
    for y in years:
        for i, v in enumerate(variants):
            lines.append(json.dumps({"id": f"co{i}-{y}", "year": y, "entity": "company", "company": {**base, **v}}))
        lines.append(json.dumps({"id": f"reit-{y}", "year": y, "entity": "company", "entityKind": "reit", "company": base}))
        lines.append(json.dumps({"id": f"coop-{y}", "year": y, "entity": "company", "entityKind": "cooperative", "company": base}))
        lines.append(json.dumps({"id": f"hh-{y}", "year": y, "household": {"adults": [{"age": 40, "wages": U(6e4)}], "children": [{"age": 5}], "married": False, "interest": U(1e3), "dividends": U(2e3)}}))
    return lines


def main():
    cc, pre, new = sys.argv[1:4]
    lines = grid(cc)
    a = run(pre, lines)
    b = run(new, lines)
    al, bl = a.splitlines(), b.splitlines()
    diffs = [i for i in range(max(len(al), len(bl))) if (al[i] if i < len(al) else None) != (bl[i] if i < len(bl) else None)]
    os.makedirs(f"{CXE}/compat", exist_ok=True)
    h = lambda s: hashlib.sha256(s.encode()).hexdigest()[:16]
    rep = [f"# {cc}: compat of the CxeConcepts wrapper (lines without concept keys)",
           f"pre exe: {pre} (moved aside before the rebuild)", f"new exe: {new}",
           f"input lines: {len(lines)} (results/cases.jsonl in every model year + company grid + household line)",
           f"output lines: pre {len(al)}, new {len(bl)}; sha256/16 pre {h(a)}, new {h(b)}",
           f"different lines: {len(diffs)}", "RESULT: " + ("byte-identical" if not diffs and a == b else "DIFFERENT")]
    for i in diffs[:5]:
        rep.append(f"line {i}: pre {al[i][:300] if i < len(al) else None}")
        rep.append(f"line {i}: new {bl[i][:300] if i < len(bl) else None}")
    open(f"{CXE}/compat/{cc}.txt", "w").write("\n".join(rep) + "\n")
    print(rep[-1] if not diffs else "\n".join(rep[-11:]))
    sys.exit(0 if not diffs and a == b else 1)


if __name__ == "__main__":
    main()
