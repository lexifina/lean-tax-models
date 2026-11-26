#!/usr/bin/env python3
"""Activation certificates for the bundles of cover/registry/bundles.jsonl.

A bundle names the facts a provision reads together, where each sits on the line, how each relates to an aggregate
(included in it, additional to it, or an attribute), the relations they must keep, and the headings the provision
moves. For each country and year this runs the model on the bundle's context without the facts, with all of them, and
with each alone, and writes what moved to cover/registry/bundle_certs.jsonl (replacing the bundle's earlier lines).

    python3 cover/shared/bin/bundle_check.py [bundle ...] [--countries US,UK] [--years 2025,2026] [--dry]

Amounts are whole local-currency units; {"wages": x} means x times the country's reference wage.
"""
import argparse, copy, fcntl, hashlib, json, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
COVER = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, f"{COVER}/bin")
import compose as C  # noqa: E402

REG = f"{COVER}/registry"
OPS = {"<=": lambda a, b: a <= b, "<": lambda a, b: a < b, ">=": lambda a, b: a >= b, ">": lambda a, b: a > b,
       "==": lambda a, b: a == b}


def amount(v, cc):
    if isinstance(v, dict) and set(v) == {"wages"}:
        return int(v["wages"] * C.ref_wage(cc))
    if isinstance(v, dict):
        return {k: amount(x, cc) for k, x in v.items()}
    if isinstance(v, list):
        return [amount(x, cc) for x in v]
    return v


def dated(v, Y):
    """"{year}" in a string is the line's year; a string that is only "{year}" is the year as a number"""
    if isinstance(v, str):
        return Y if v == "{year}" else v.replace("{year}", str(Y))
    if isinstance(v, dict):
        return {k: dated(x, Y) for k, x in v.items()}
    if isinstance(v, list):
        return [dated(x, Y) for x in v]
    return v


def readers(key):
    out = set()
    for r in C._jsonl(f"{REG}/inputs.jsonl"):
        if r.get("key") == key:
            out |= set(r.get("read_by") or [])
    return sorted(out - {"composer", "kernel"})


def default_at(line):
    return "company" if line["entity"] == "company" else "adult"


def base_line(b, cc, Y):
    ctx = dated(amount(copy.deepcopy(b.get("context") or {}), cc), Y)
    if b.get("entity", "household") == "company":
        w = C.ref_wage(cc)
        line = {"schema": "global/2.0", "entity": "company", "year": Y,
                "company": {"turnover": 1000 * w, "profit": 200 * w}}
        line["company"].update(ctx.pop("company", {}))
    else:
        hh = C._hh(Y, 2 * C.ref_wage(cc))
        ad = ctx.pop("adult", {})
        hh.update(ctx.pop("household", {}))
        hh["adults"][0].update(ad)
        line = {"schema": "global/2.0", "entity": "household", "year": Y, "household": hh}
    line.update(ctx)
    return line


def holder(line, at, make=False):
    if at == "company":
        return line["company"]
    if at == "adult":
        return line["household"]["adults"][0]
    if at == "household":
        return line["household"]
    if at == "top":
        return line
    if at.endswith("[]"):                 # the first record of a list on the line
        if make:
            return line.setdefault(at[:-2], [{}])[0]
        return (line.get(at[:-2]) or [{}])[0]
    raise ValueError(f"at: {at}")


def find(line, key, facts):
    """the value of a fact, or of an aggregate named in a relation (looked up where the line keeps it)"""
    if key in facts:
        return holder(line, facts[key].get("at") or default_at(line)).get(key)
    for at in ("company", "adult", "household", "top"):
        try:
            v = holder(line, at).get(key)
        except (KeyError, IndexError):
            v = None
        if v is not None:
            return v
    return None


def vec(o):
    return dict(sorted((o.get("byOecd") or {}).items()))


def check(b, cc, Y):
    exe = C.exe_of(cc)
    if not exe or Y not in ((C.meta(cc) or {}).get("years") or []):
        return {"status": "noModelYear"}
    base = base_line(b, cc, Y)
    facts = {k: dict(s, active=dated(amount(s.get("active"), cc), Y)) for k, s in b["facts"].items()}
    full = copy.deepcopy(base)
    for k, s in facts.items():
        holder(full, s.get("at") or default_at(full), True)[k] = s["active"]
    bad = []
    for a, op, c in b.get("require") or []:
        va = find(full, a, facts)
        vc = find(full, c, facts) if isinstance(c, str) else c
        if va is None or vc is None or not OPS[op](va, vc):
            bad.append([a, op, c])
    if bad:
        return {"status": "relationsNotKept", "relations": bad}
    lines = [dict(base, id="absent"), dict(full, id="all")]
    for k, s in facts.items():
        one = copy.deepcopy(base)
        holder(one, s.get("at") or default_at(one), True)[k] = s["active"]
        lines.append(dict(one, id=f"only:{k}"))
    outs = C.run_exe(exe, lines)
    if any("error" in o for o in outs[:2]):
        return {"status": "error", "error": str([o.get("error") for o in outs[:2]])[:200]}
    v0, v1 = vec(outs[0]), vec(outs[1])
    moved = sorted(h for h in set(v0) | set(v1) if v0.get(h, 0) != v1.get(h, 0))
    want = b.get("moves") or []
    alone = {k: sorted(h for h in set(v0) | set(vec(o)) if v0.get(h, 0) != vec(o).get(h, 0))
             for k, o in zip(facts, outs[2:]) if "error" not in o}
    un = [u for u in (outs[1].get("unsupported") or []) if u not in (outs[0].get("unsupported") or [])]
    if moved and (not want or set(want) & set(moved)):
        status = "active"
    else:
        status = "otherHeading" if moved else "inactive"
    return {"status": status, "moved": {h: [v0.get(h, 0), v1.get(h, 0)] for h in moved}, "alone": alone,
            **({"caveats": un[:3]} if un else {}),
            "exe": hashlib.sha256(open(exe, "rb").read()).hexdigest()[:16],
            "line": {k: v for k, v in full.items() if k != "schema"}}


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("bundles", nargs="*")
    ap.add_argument("--countries")
    ap.add_argument("--years", default="2025,2026")
    ap.add_argument("--dry", action="store_true", help="print, do not write bundle_certs.jsonl")
    a = ap.parse_args()
    bs = {}
    for b in C._jsonl(f"{REG}/bundles.jsonl"):       # a later line of the same name replaces the earlier
        bs[b["bundle"]] = b
    names = a.bundles or list(bs)
    certs = []
    for n in names:
        b = bs[n]
        ccs = b.get("countries")
        if isinstance(ccs, dict):
            ccs = readers(ccs["readersOf"])
        if a.countries:
            ccs = [c for c in ccs if c in a.countries.split(",")]
        for cc in ccs:
            for Y in (int(y) for y in a.years.split(",")):
                try:
                    r = check(b, cc, Y)
                except Exception as ex:      # a malformed bundle line is reported, not fatal
                    r = {"status": "error", "error": f"{type(ex).__name__}: {ex}"[:200]}
                certs.append({"bundle": n, "country": cc, "year": Y, **r})
                print(n, cc, Y, r["status"], json.dumps(r.get("moved", r.get("error", "")))[:150], file=sys.stderr)
    if a.dry:
        for c in certs:
            print(json.dumps(c, ensure_ascii=False))
        return 0
    with open(f"{REG}/.lock", "a") as lk:
        fcntl.flock(lk, fcntl.LOCK_EX)
        p = f"{REG}/bundle_certs.jsonl"
        done = {(c["bundle"], c["country"], c["year"]) for c in certs}
        keep = [c for c in (C._jsonl(p) if os.path.exists(p) else [])
                if (c["bundle"], c["country"], c["year"]) not in done]
        with open(p + ".tmp", "w") as f:
            for c in keep + certs:
                f.write(json.dumps(c, ensure_ascii=False) + "\n")
        os.replace(p + ".tmp", p)
    return 0


if __name__ == "__main__":
    sys.exit(main())
