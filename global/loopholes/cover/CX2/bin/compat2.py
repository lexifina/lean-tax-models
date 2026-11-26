#!/usr/bin/env python3
"""compat2.py CC PRE_EXE NEW_EXE: CXE's compat grid (lines without concept keys: must be byte-identical, both years)
plus, for information, the CXE sample lines that carry the older concept keys (reported, not required: a statute fix
changes some of them on purpose). Writes cover/CX2/compat/<cc>.txt; exit 1 on any difference in the strict part."""
import json, os, subprocess, sys, hashlib

X = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
COVER = os.path.dirname(X)
sys.path.insert(0, f"{COVER}/CXE/bin")
import compat as cxe_compat  # noqa: E402
import gen  # noqa: E402


def run(exe, lines):
    r = subprocess.run(["nice", "-n", "10", exe, "--global"], input="\n".join(lines) + "\n", capture_output=True,
                       text=True, timeout=1800)
    return r.stdout


def main():
    cc, pre, new = sys.argv[1:4]
    lines = cxe_compat.grid(cc)
    a, b = run(pre, lines), run(new, lines)
    al, bl = a.splitlines(), b.splitlines()
    diffs = [i for i in range(max(len(al), len(bl))) if (al[i] if i < len(al) else None) != (bl[i] if i < len(bl) else None)]
    info = []
    for y in (2025, 2026):
        for k, ln in enumerate(gen.sample_lines(cc, gen.year_params(cc, y))):
            if any(x in json.dumps(ln) for x in ("participationListed", "domesticPropertyHeld", "qualifyingEquity", "associatedCompanies")):
                continue
            info.append(json.dumps({"id": f"old{k}-{y}", "year": y, "entity": "company", **ln}))
    ia, ib = run(pre, info).splitlines(), run(new, info).splitlines()
    idiff = [info[i] for i in range(min(len(ia), len(ib))) if ia[i] != ib[i]]
    h = lambda s: hashlib.sha256(s.encode()).hexdigest()[:16]
    ok = not diffs and a == b
    rep = [f"# {cc}: compat of the CX2 change to the CxeConcepts module (lines without concept keys)",
           f"pre exe: {pre} (moved aside before the rebuild)", f"new exe: {new}",
           f"input lines: {len(lines)} (CXE grid: results/cases.jsonl in every model year + company grid + household line)",
           f"output lines: pre {len(al)}, new {len(bl)}; sha256/16 pre {h(a)}, new {h(b)}",
           f"different lines: {len(diffs)}", "RESULT: " + ("byte-identical" if ok else "DIFFERENT"),
           f"info: CXE sample lines with older concept keys: {len(info)}, changed {len(idiff)} (statute fixes)"]
    rep += [f"  changed: {l[:240]}" for l in idiff[:8]]
    for i in diffs[:5]:
        rep.append(f"line {i}: pre {al[i][:300] if i < len(al) else None}")
        rep.append(f"line {i}: new {bl[i][:300] if i < len(bl) else None}")
    os.makedirs(f"{X}/compat", exist_ok=True)
    open(f"{X}/compat/{cc}.txt", "w").write("\n".join(rep) + "\n")
    print("\n".join(rep[5:8]) if ok else "\n".join(rep[-11:]))
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
