#!/usr/bin/env python3
"""CX2 evidence for the household items (item 3): one pair per rule changed, both years, appended to
cover/CX2/evidence.jsonl (replacing earlier CX2 lines for the same country and concept)."""
import json, os, subprocess
C = os.path.expanduser("global/loopholes/cover")
META = json.load(open(f"{C}/data/meta.json"))


def hh(adults, **kw):
    return {"adults": adults, "children": [], "married": False, **kw}


PAIRS = {
    "AU": [("terminationPayment", ["terminationPayment", "serviceYears", "genuineRedundancy"],
            "ITAA 1997 s. 83-170 (tax-free part of a genuine redundancy payment: 12,524 AUD + 6,264 AUD a year of service in 2024-25, 13,100 AUD + 6,552 AUD in 2025-26), s. 82-10 (ETP taxable component: 30 % below preservation age within the ETP cap, top rate above; Medicare levy 2 %)",
            hh([{"age": 58, "wages": 90000, "terminationPayment": 150000, "serviceYears": 10}]),
            hh([{"age": 58, "wages": 90000, "terminationPayment": 150000, "serviceYears": 10, "genuineRedundancy": True}]),
            "not a genuine redundancy: the whole payment is an ETP under the whole-of-income cap (90,000); genuine redundancy: 75,164 (2025-26: 78,620) tax-free, the rest within the ETP cap")],
    "FR": [("companyCarListPrice", ["companyCarListPrice", "carFuelProvided", "carFuelType"],
            "arrêté du 10 décembre 2002 art. 3 as amended by the arrêté du 25 février 2025 (15 % of the purchase cost, 20 % with fuel; electric: 70 % abatement within 4,582 EUR in 2025, 4,641.60 EUR in 2026); CGI art. 82",
            hh([{"age": 40, "wages": 60000, "companyCarListPrice": 40000, "carFuelType": "petrol", "carFuelProvided": True}]),
            hh([{"age": 40, "wages": 60000, "companyCarListPrice": 40000, "carFuelType": "electric"}]),
            "petrol car with fuel: benefit 8,000; electric car: 6,000 less 4,200 = 1,800")],
    "AR": [("businessRevenue", ["businessRevenue", "businessCosts", "simplifiedRegime", "businessActivity"],
            "Ley 24.977 Anexo (Monotributo: categoría por ingresos brutos anuales; impuesto integrado, SIPA y obra social mensuales, ARCA cuadro de categorías) vs Ley 20.628 (t.o. 2019) (régimen general)",
            hh([{"age": 40, "wages": 0, "businessRevenue": 30000000, "businessCosts": 6000000, "businessActivity": "services"}]),
            hh([{"age": 40, "wages": 0, "businessRevenue": 30000000, "businessCosts": 6000000, "businessActivity": "services", "simplifiedRegime": True}]),
            "30 m pesos of services: category F in 2025 (12 x 112,907), category D in 2026 (12 x 84,613), instead of the general regime")],
}


def total(j):
    return sum((j.get("byOecd") or {}).values()) if "byOecd" in j else None


out = []
for cc, ps in PAIRS.items():
    exe = META[cc]["exe"]
    for concept, keys, statute, a, b, note in ps:
        for y in (2025, 2026):
            ls = [dict(a, id="a", year=y), dict(b, id="b", year=y)]
            r = subprocess.run(["nice", "-n", "10", exe, "--global"], input="\n".join(json.dumps(l) for l in ls) + "\n",
                               capture_output=True, text=True, timeout=600).stdout.splitlines()
            ja, jb = json.loads(r[0]), json.loads(r[1])
            ta, tb = total(ja), total(jb)
            out.append({"cc": cc, "concept": concept, "keys": keys, "year": y, "statute": statute, "by": "CX2",
                        "line_a": ls[0], "line_b": ls[1], "total_a": ta, "total_b": tb,
                        "change": (tb - ta) if ta is not None and tb is not None else None, "note": note,
                        "charges_b": [(t["tax"], t["due"]) for t in jb.get("taxes", []) if t.get("due")][:10],
                        "error": ja.get("error") or jb.get("error")})
            print(cc, concept, y, ta, "->", tb)
p = f"{C}/CX2/evidence.jsonl"
keep = [l for l in open(p)] if os.path.exists(p) else []
done = {(e["cc"], e["concept"]) for e in out}
keep = [l for l in keep if (json.loads(l).get("cc"), json.loads(l).get("concept")) not in done]
with open(p, "w") as f:
    f.writelines(keep)
    for e in out:
        f.write(json.dumps(e, ensure_ascii=False) + "\n")
