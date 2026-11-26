#!/usr/bin/env python3
"""concepts_md.py: write cover/CXE/CONCEPTS.md (inventory, survey, ranking) from register.CONCEPTS, params.json,
the allowed keys of CXE's records and the wiring evidence."""
import json, os, sys, collections

CXE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, f"{CXE}/bin")
import register as R  # noqa: E402

PARAMS = R.PARAMS
GROUPS = [
 ("Participation exemption: holding period and cost", ["participationHeldDays", "participationCost"], ["div", "gain"],
  ["LC-004", "LB-035", "LB-036", "LA-109", "GX-019"]),
 ("Participation exemption: gains on shares", ["shareGain"], ["gain"], ["GX-032", "LC-004", "LC-016", "GA-010", "GX-019"]),
 ("IP regime", ["ipRegimeIncome", "ipNexusBp"], ["ip"], ["LC-012"]),
 ("Tonnage regime", ["shippingProfit", "netTonnage"], ["ton"], ["LC-014"]),
 ("Group loss relief and consolidation", ["groupLossClaimed", "groupStakeBp"], ["grp"], ["GA-032", "GN-020", "GX-040"]),
 ("Statutory tax holiday", ["incentiveYear"], ["hol"], ["LC-008"]),
 ("R&D additional deduction or credit", ["rdSpend"], ["rd"], ["LC-033", "LC-073", "GE-030"]),
 ("Ring-fenced losses", ["ringFencedLoss"], ["ring"], ["LC-021"]),
 ("Turnover-based small-company regime", ["turnoverRegime"], ["turn"], ["LB-052"]),
 ("Property investment company regime", ["distributedBp"], ["reit"], ["GW-011", "GN-017", "GX-027", "LC-032"]),
 ("Cooperative refunds to members", ["patronageRefunds"], ["coop"], []),
 ("Loans to shareholders", ["shareholderLoans", "shareholderLoanRateBp"], ["loan"], ["LC-026"]),
 ("Corporate donations", ["charitableDonations"], ["don"], ["LA-028", "GJ-018"]),
]
ALIAS_RULE = {"ipRegimeIncome": "ip", "rdSpend": "rd", "ringFencedLoss": "ring", "turnoverRegime": "turn"}


def main():
    wired = set(R.wired())
    out = ["# CXE concepts: company, entity and flow records (phase 1)", "",
           "Each concept is an optional input on a company line (`company.<key>`), read by every model whose statute has the rule,",
           "through one generated file per country (`<Cc>Global/CxeConcepts.lean`: the same engine, the country's statute table for",
           "the 2025 model and the 2026 key). A line without the keys is byte-identical (compat/<cc>.txt). Statutes per country are",
           "below and in the registry lines (`statute`). Evidence pairs: evidence.jsonl.", "",
           "## 1. Concepts (definition, record, type, class, substitutes_for, subsumes)", ""]
    for k, c in R.CONCEPTS.items():
        out.append(f"* **`{k}`** ({c['record']}, {c['type']}, class {c['cls']}, substitutes_for {json.dumps(c['sub'])}; unit {c['unit']}): {c['desc']}.")
        out.append(f"  Statutory idea: {c['idea']}. subsumes: `{json.dumps(c['subsumes'])}`")
    out += ["", "Subsumed keys keep working: the models that read them are unchanged, and where such a model implements the",
            "statute, the concept key is passed to it (`alias`: JP ipRegimeIncome/ipNexusBp -> qualifyingIpIncome/nexusBp, AU rdSpend ->",
            "rdExpenditure, GH ringFencedLoss -> otherAreaLoss, BR turnoverRegime -> company flag lucroPresumido).", ""]
    # inventory of allowed keys
    rows = [l.rstrip("\n").split("\t") for l in open(f"{CXE}/_scope_keys.tsv")]
    sub = {old: k for k, c in R.CONCEPTS.items() for old in c["subsumes"]}
    out += ["## 2. Inventory: the allowed keys of the company, entity and flow records", "",
            "| key | record | type | read_by | concept |", "|---|---|---|---|---|"]
    by = collections.Counter()
    for r in rows:
        rec, key, typ, _, cls, _, rb = r[:7]
        if key in sub:
            con = f"subsumed by `{sub[key]}`"
        elif rb in ("kernel", "composer") or rb.startswith("kernel") or rb.startswith("composer"):
            con = "shared already (kernel or composer input)"
        elif cls in ("regime-election",) and ("Before" in key or key.startswith("pre")):
            con = "dated-law switch (CXX: lawAsOf)"
        else:
            con = "single-model statute detail (no shared concept found)"
        by[con.split(" `")[0]] += 1
        out.append(f"| `{key}` | {rec} | {typ} | {rb} | {con} |")
    out += ["", "Counts: " + "; ".join(f"{k}: {v}" for k, v in by.most_common()), ""]
    # survey
    out += ["## 3. Survey and wiring (countries with the rule, provision cited; wired = built, compat byte-identical, evidence pair)", ""]
    rank = []
    for name, keys, rules, dev in GROUPS:
        ccs = sorted({cc for cc, p in PARAMS.items() if any(r in p for r in rules)} |
                     {cc for cc, p in PARAMS.items() for k, _ in (p.get("alias") or []) + (p.get("flagAlias") or []) if k in keys})
        w = [cc for cc in ccs if cc in wired]
        rank.append((len(w) + len(dev), name, len(w), dev))
        out.append(f"### {name} (`{'`, `'.join(keys)}`): {len(w)} wired of {len(ccs)}")
        out.append(f"Dev entries served: {', '.join(dev) or 'none'}.")
        out.append("")
        for cc in ccs:
            p = PARAMS[cc]
            st = "; ".join(p[r]["statute"] for r in rules if r in p) or "read as the model's own input (alias)"
            out.append(f"* {cc}{'' if cc in wired else ' (not wired)'}: {st}")
        out.append("")
    out += ["## 4. Ranking (countries wired + dev entries served)", "", "| rank | concept | countries | dev entries |", "|---|---|---|---|"]
    for i, (s, name, n, dev) in enumerate(sorted(rank, reverse=True), 1):
        out.append(f"| {i} | {name} | {n} | {len(dev)} |")
    out += ["", "## 5. Entity kinds (record entity)", "",
            "`entity_treatment.json[cc].cooperative` is `model` where a cooperative rule is wired (the composer then sends",
            "`entityKind: cooperative`, which the concept engine reads with `patronageRefunds`); `reit` was already `model`",
            "everywhere. See REPORT.md for the table changes.", ""]
    open(f"{CXE}/CONCEPTS.md", "w").write("\n".join(out) + "\n")
    print("CONCEPTS.md written:", len(out), "lines; wired", len(wired))


if __name__ == "__main__":
    main()
