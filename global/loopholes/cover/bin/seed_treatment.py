#!/usr/bin/env python3
"""Seed data/entity_treatment.json: every country with an exe, the default treatment of each entity kind, and the
country exceptions known from the statutes cited. Re-running keeps entries already there (requests win in compose)."""
import os, sys, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import compose as C

DEFAULT = {"company": "opaque", "captive": "opaque", "branch": "opaque", "cooperative": "opaque",
           "partnership": "transparent", "llp": "transparent", "limitedPartnership": "transparent",
           "llc": "opaque", "trust": "model", "foundation": "model", "fund": "model", "reit": "model",
           "huf": "model"}
# country exceptions: (kind, treatment, statute)
EXC = {
    "US": [("llc", "transparent", "Treas. Reg. s. 301.7701-3 (b) (1): an eligible entity with two or more members is a partnership by default"),
           ("llp", "transparent", "IRC s. 701; Treas. Reg. s. 301.7701-3")],
    "BE": [("partnership", "opaque", "CIR 92 art. 2 s. 1 5 deg and art. 179: partnerships with legal personality (SNC/VOF, SCS/CommV) are subject to corporate income tax"),
           ("limitedPartnership", "opaque", "CIR 92 art. 179")],
    "ES": [("partnership", "opaque", "Ley 27/2014 art. 7.1 a): entities with legal personality, sociedades colectivas and comanditarias included, are subject to IS"),
           ("limitedPartnership", "opaque", "Ley 27/2014 art. 7.1 a)")],
    "HU": [("partnership", "opaque", "Tao. tv. 2. s. (2) b): general and limited partnerships are subject to corporate tax"),
           ("limitedPartnership", "opaque", "Tao. tv. 2. s. (2) b)")],
    "MX": [("partnership", "opaque", "LISR art. 7: sociedades mercantiles, the sociedad en nombre colectivo included, are personas morales"),
           ("limitedPartnership", "opaque", "LISR art. 7")],
    "PL": [("limitedPartnership", "opaque", "CIT Act art. 1 (3) (1): limited partnerships with a seat in Poland are CIT payers (from 2021)")],
    "CZ": [("limitedPartnership", "model", "ZDP s. 18 (3), s. 20 (5): the limited partners' share of a k.s. is taxed as corporate income")],
    "SK": [("limitedPartnership", "model", "ZDP s. 2 (h), s. 14: the limited partners' share of a k.s. is taxed as corporate income")],
    "RO": [("partnership", "transparent", "Codul fiscal art. 125-127: associations without legal personality are transparent")],
    "JP": [("partnership", "transparent", "a nin'i kumiai (Civil Code art. 667) is not a taxable person; its partners are taxed"),
           ("company", "opaque", "Corporation Tax Act art. 4")],
    "CL": [("partnership", "opaque", "LIR art. 14 and art. 20: sociedades de personas pay first-category tax")],
    "CO": [("partnership", "opaque", "Estatuto Tributario art. 12-13: limitadas and asimiladas are corporate taxpayers")],
    "AR": [("partnership", "opaque", "Ley 27.630 / LIG art. 73 a): sociedades de personas are corporate taxpayers")],
    "PE": [("partnership", "opaque", "LIR art. 14: sociedades colectivas, en comandita are persons for income tax")],
    "BR": [("partnership", "opaque", "RIR 2018 art. 158: sociedades personificadas are legal-entity taxpayers")],
    "IN": [("partnership", "opaque", "Income-tax Act 1961 s. 2 (23), s. 2 (31) (iv): a firm is a person taxed at 30 % (s. 40 (b) partner remuneration deductible; s. 10 (2A) share exempt)"),
           ("llp", "opaque", "Income-tax Act 1961 s. 2 (23): an LLP is a firm"),
           ("huf", "model", "Income-tax Act 1961 s. 2 (31) (ii)")],
}


def main():
    path = f"{C.DATA}/entity_treatment.json"
    cur = C._load(path, {})
    out = {"about": cur.get("about") or "entity kind -> opaque | transparent | exempt | model, by country (ISO code as in the exes; UK for GB). '*' is the default; a country entry overrides it; data/requests.jsonl overrides both at run time. Each country's 'statutes' cites the exceptions.",
           "*": dict(DEFAULT)}
    for cc in sorted(C.exes()):
        e = dict(DEFAULT)
        st = {}
        for kind, t, s in EXC.get(cc, []):
            e[kind] = t
            st[kind] = s
        old = cur.get(cc) or {}
        for k, v in old.items():
            if k != "statutes":
                e[k] = v
        st.update(old.get("statutes") or {})
        if st:
            e["statutes"] = st
        out[cc] = e
    tmp = path + ".tmp"
    with open(tmp, "w") as f:
        json.dump(out, f, indent=1, sort_keys=True, ensure_ascii=False)
    os.replace(tmp, path)
    print(len(out) - 2, "countries")


if __name__ == "__main__":
    main()
