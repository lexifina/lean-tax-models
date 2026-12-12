#!/usr/bin/env python3
"""CXH: append registry lines for the concept keys a wired country reads (under flock registry/.lock).
Usage: python3 bin/reg.py CC"""
import os, sys, json, re, fcntl

HOME = os.path.expanduser("~")
COVER = os.path.join(HOME, "cmp20/global/loopholes/cover")
CXH = os.path.join(COVER, "CXH")
REG = os.path.join(COVER, "registry/inputs.jsonl")
DISP = {"connectedRw": ["buyerConnected", "marketValueAtDisposal"],
        "basisRw": ["acquiredBy", "valueWhenAcquired", "priorOwnerCost"],
        "charityRw": ["donatedToCharity"], "charityRw2": ["donatedToCharity"], "flagRw": ["buyerConnected"]}
EXISTING_OK = {"serviceYears", "carCo2", "carFuelType"}  # plain allowed keys a concept rule reads (extends lines)


def keys_of(spec):
    """{key: statute} for every concept key the spec reads (rules and disposal rewrites)."""
    out = {}
    for blk in re.split(r"\n  \{", spec):
        km = re.search(r'key := "([^"]+)"', blk)
        sm = re.search(r'statute := "([^"]+)"', blk)
        if not km:
            continue
        st = sm.group(1) if sm else ""
        out.setdefault(km.group(1), st)
        for k in re.findall(r'(?:num|flag|str) [a-z] "([A-Za-z0-9.]+)"', blk):
            out.setdefault(k, st)
        for fn, ks in DISP.items():
            if fn in blk:
                for k in ks:
                    out.setdefault(k, st)
    attr = {"businessCosts": "businessRevenue", "simplifiedRegime": "businessRevenue", "businessActivity": "businessRevenue",
            "homeLoanBalance": "homeLoanInterest", "companyCarEngineCc": "companyCarListPrice", "carCo2": "companyCarListPrice",
            "carFuelType": "companyCarListPrice", "employeeShareScheme": "employeeShareBenefit",
            "childEmployedByParent": "childEarnings", "serviceYears": "terminationPayment",
            "marketValueAtDisposal": "buyerConnected", "valueWhenAcquired": "acquiredBy", "priorOwnerCost": "acquiredBy"}
    for k, main in attr.items():
        if k not in out and main in out and ('"%s"' % k) in spec:
            out[k] = out[main]
    return out


def main():
    cc = sys.argv[1]
    spec = open(os.path.join(CXH, "specs", cc + ".lean")).read()
    defs = json.load(open(os.path.join(CXH, "bin", "concepts.json")))
    ks = keys_of(spec)
    with open(os.path.join(COVER, "registry/.lock"), "w") as lk:
        fcntl.flock(lk, fcntl.LOCK_EX)
        rows = [json.loads(l) for l in open(REG) if l.strip()]
        mine = [r for r in rows if r.get("by") == "CXH"]
        have = {r["key"] for r in mine if not r.get("extends")}
        read = {(r["key"], c) for r in mine for c in r.get("read_by", [])}
        new = []
        for k, st in ks.items():
            if k in defs:
                if (k, cc) in read:
                    continue
                if k not in have:
                    d = defs[k]
                    line = {"key": k, "record": d["record"], "type": d["type"]}
                    if "values" in d:
                        line["values"] = d["values"]
                    line.update({"class": d["class"], "substitutes_for": d["substitutes_for"], "unit": d["unit"],
                                 "read_by": [cc], "since": "concept-1", "by": "CXH", "concept": True,
                                 "subsumes": d["subsumes"], "description": d["description"], "statute": {cc: st}})
                    have.add(k)
                else:
                    line = {"key": k, "extends": True, "concept": True, "read_by": [cc], "since": "concept-1", "by": "CXH",
                            "statute": {cc: st}}
                new.append(line)
                read.add((k, cc))
            elif k in EXISTING_OK and (k, cc) not in read:
                if any(r["key"] == k and cc in (r.get("read_by") or []) for r in rows):
                    continue
                new.append({"key": k, "extends": True, "read_by": [cc], "since": "concept-1", "by": "CXH", "statute": {cc: st}})
                read.add((k, cc))
        with open(REG, "a") as f:
            for l in new:
                f.write(json.dumps(l, ensure_ascii=False) + "\n")
        fcntl.flock(lk, fcntl.LOCK_UN)
    print(f"{cc}: registry +{len(new)} lines ({', '.join(l['key'] for l in new)})")


if __name__ == "__main__":
    main()
