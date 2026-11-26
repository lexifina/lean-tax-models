#!/usr/bin/env python3
"""register.py [--dry]: append CXE concept lines to cover/registry/inputs.jsonl (under flock cover/registry/.lock).
First run: one base line per concept key (read_by = wired countries reading it); later runs: an "extends" line for
countries wired since. Wired = compat/<cc>.txt says byte-identical and evidence.jsonl holds the country."""
import json, os, sys, fcntl

CXE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
COVER = os.path.dirname(CXE)
REG = f"{COVER}/registry/inputs.jsonl"
PARAMS = json.load(open(f"{CXE}/params.json"))

CONCEPTS = {
 "participationHeldDays": dict(record="company", type="count", cls="asset-attribute", sub=None, unit="days", subsumes={},
   desc="days the company has held without interruption the shares on which its dividendsReceived or shareGain arise, at the dividend or disposal date (counting a later holding where the statute lets the period be completed afterwards); read with participationBp and participationCost",
   idea="a participation exemption or dividend deduction applies only after a minimum holding period"),
 "participationCost": dict(record="company", type="amount", cls="valuation", sub=None, unit="local currency", subsumes={},
   desc="acquisition cost of the shareholding on which dividendsReceived or shareGain arise",
   idea="a participation exemption accepts a minimum acquisition cost instead of a minimum stake"),
 "shareGain": dict(record="company", type="amount", cls="gain", sub="dividendsReceived", unit="local currency / year", subsumes={"participationGain": True},
   desc="gain realised by the company on a disposal of shares in the year, included in profit; read with participationBp, participationHeldDays and participationCost",
   idea="gains on shareholdings are exempt in whole or part when stake and holding-period conditions are met"),
 "ipRegimeIncome": dict(record="company", type="amount", cls="business-income", sub="profit", unit="local currency / year", subsumes={"qualifyingIpIncome": True},
   desc="net income from qualifying intellectual property (patents, software and similar rights) included in profit",
   idea="income from qualifying intellectual property is taxed at a reduced effective rate (an exemption or deduction of part of it)"),
 "ipNexusBp": dict(record="company", type="bp", cls="asset-attribute", sub=None, unit="bp", subsumes={"nexusBp": True},
   desc="nexus fraction of the IP income: qualifying R&D expenditure (as the statute uplifts it) over total expenditure on the asset, at most 10000; absent: 10000",
   idea="the reduced rate on IP income is limited to the share of the asset developed by the company itself"),
 "shippingProfit": dict(record="company", type="amount", cls="business-income", sub="profit", unit="local currency / year", subsumes={},
   desc="profit from operating qualifying sea-going ships in international traffic, included in profit",
   idea="shipping profit is replaced by a deemed profit computed from the ships' net tonnage, or exempt"),
 "netTonnage": dict(record="company", type="count", cls="asset-attribute", sub=None, unit="net tons (operated all year)", subsumes={},
   desc="net tonnage of the qualifying ships the company operates in the year (365 operating days); giving it elects the tonnage regime where it is elective",
   idea="the deemed profit of the tonnage regime is a daily amount per net ton by tonnage bands"),
 "groupLossClaimed": dict(record="company", type="amount", cls="deduction", sub="lossesForward", unit="local currency / year", subsumes={},
   desc="loss of the year of another group company surrendered to, or consolidated with, this company's profit; read with groupStakeBp",
   idea="losses of one group company are set against the profit of another when the ownership link meets the statute's threshold"),
 "groupStakeBp": dict(record="company", type="bp", cls="entity-status", sub=None, unit="bp", subsumes={},
   desc="the ownership link between this company and the loss company (the parent's direct and indirect holding in the subsidiary, or their common owner's lower holding)",
   idea="group relief and consolidation need a minimum common ownership (50 %, 66 %, 75 %, 80 %, 90 %, 95 % or 100 %)"),
 "incentiveYear": dict(record="company", type="count", cls="regime-election", sub=None, unit="year of the incentive period (1 = first)", subsumes={"pioneerYear": True},
   desc="the year of a statutory tax holiday the company holds (pioneer or incentive status granted under the statute), counted from its first year",
   idea="profits are exempt or reduced for a fixed number of years after a qualifying start"),
 "rdSpend": dict(record="company", type="amount", cls="deduction", sub=None, unit="local currency / year", subsumes={"rdExpenditure": True, "rdCosts": True},
   desc="qualifying research and development expenditure of the year, deducted as an expense in profit",
   idea="R&D expenditure earns an additional deduction or a tax credit"),
 "ringFencedLoss": dict(record="company", type="amount", cls="deduction", sub=None, unit="local currency / year", subsumes={"otherAreaLoss": True},
   desc="loss of the year of another licence area, project or mineral operation of the company, not included in profit; a statute without ring-fencing deducts it, one with ring-fencing does not",
   idea="losses of one ring-fenced activity are not set against the profit of another"),
 "turnoverRegime": dict(record="company", type="flag", cls="regime-election", sub=None, unit=None, subsumes={"lucroPresumido": True},
   desc="the company opts for (or falls under) the statute's turnover-based regime for small companies; applies only within its turnover and other limits",
   idea="small companies pay a tax on turnover (or presumed profit) instead of the profit tax"),
 "distributedBp": dict(record="company", type="bp", cls="entity-status", sub=None, unit="bp", subsumes={},
   desc="share of the year's distributable profit paid out as dividends within the statute's period, read for a property investment company (entityKind reit or company flag reit)",
   idea="a property investment company is exempt, or deducts its distributions, when it distributes at least the statute's share of its profit"),
 "patronageRefunds": dict(record="company", type="amount", cls="transfer", sub="dividendsPaid", unit="local currency / year", subsumes={},
   desc="refunds paid by a cooperative (entityKind cooperative or company flag cooperative) to its members in proportion to their business with it, out of the year's profit",
   idea="a cooperative deducts refunds paid to members in proportion to their dealings"),
 "shareholderLoans": dict(record="company", type="amount", cls="transfer", sub="dividendsPaid", unit="local currency", subsumes={},
   desc="loans by the company to its individual shareholders (participators) and their associates outstanding at the date the statute tests; read with shareholderLoanRateBp",
   idea="a loan by a closely held company to its shareholder is taxed at the company (a tax on the loan or a deemed interest)"),
 "shareholderLoanRateBp": dict(record="company", type="bp", cls="asset-attribute", sub=None, unit="bp a year", subsumes={},
   desc="interest rate the shareholder pays on shareholderLoans; absent: 0",
   idea="the deemed interest on a loan to a shareholder is the statutory rate less the rate charged"),
 "charitableDonations": dict(record="company", type="amount", cls="deduction", sub=None, unit="local currency / year", subsumes={},
   desc="donations of the year by the company to qualifying public-benefit bodies, deducted as an expense in profit",
   idea="corporate donations are deductible within caps (a share of income or turnover, or an amount), deductible with an uplift, or give a credit"),
}

RULE_KEYS = {"div": ["participationHeldDays", "participationCost"], "gain": ["shareGain", "participationHeldDays", "participationCost"],
             "ip": ["ipRegimeIncome", "ipNexusBp"], "ton": ["shippingProfit", "netTonnage"], "grp": ["groupLossClaimed", "groupStakeBp"],
             "hol": ["incentiveYear"], "rd": ["rdSpend"], "ring": ["ringFencedLoss"], "turn": ["turnoverRegime"], "reit": ["distributedBp"],
             "coop": ["patronageRefunds"], "loan": ["shareholderLoans", "shareholderLoanRateBp"], "don": ["charitableDonations"]}


def reads(cc):
    """{key: statute} for the keys country cc reads"""
    p = PARAMS[cc]
    out = {}
    for r, keys in RULE_KEYS.items():
        if r not in p:
            continue
        rule = p[r]
        for k in keys:
            if k == "participationHeldDays" and not any(t[2] > 0 for t in rule["tiers"]):
                continue
            if k == "participationCost" and not any(t[1] >= 0 for t in rule["tiers"]):
                continue
            if k == "ipNexusBp" and not rule.get("nexus", True):
                continue
            if k == "netTonnage" and not rule.get("bands"):
                continue
            if k == "shareholderLoanRateBp" and rule.get("deemedRateBp", -1) < 0:
                continue
            if k == "participationHeldDays" and r == "div" and "participationHeldDays" in out:
                out[k] += "; " + rule["statute"]
                continue
            out[k] = rule["statute"] if k not in out else out[k] + "; " + rule["statute"]
    for k, old in (p.get("alias") or []) + (p.get("flagAlias") or []):
        out[k] = f"read as the model's own input {old} (the model implements the statute)"
    return out


def wired():
    ev = set()
    if os.path.exists(f"{CXE}/evidence.jsonl"):
        ev = {json.loads(l)["cc"] for l in open(f"{CXE}/evidence.jsonl")}
    ok = []
    for cc in PARAMS:
        f = f"{CXE}/compat/{cc}.txt"
        if os.path.exists(f) and "RESULT: byte-identical" in open(f).read() and (cc in ev or PARAMS[cc].get("alias") or PARAMS[cc].get("flagAlias")):
            ok.append(cc)
    return ok


def main():
    dry = "--dry" in sys.argv
    ok = wired()
    lock = open(f"{COVER}/registry/.lock", "a")
    fcntl.flock(lock, fcntl.LOCK_EX)
    have = {}
    for l in open(REG):
        try:
            r = json.loads(l)
        except Exception:
            continue
        if r.get("by") == "CXE" and r.get("key") in CONCEPTS:
            have.setdefault(r["key"], set()).update(r.get("read_by", []))
    lines = []
    for k, c in CONCEPTS.items():
        st = {cc: reads(cc)[k] for cc in ok if k in reads(cc)}
        if not st:
            continue
        if k not in have:
            lines.append({"key": k, "record": c["record"], "type": c["type"], "class": c["cls"], "substitutes_for": c["sub"],
                          "unit": c["unit"], "read_by": sorted(st), "since": "concept-1", "by": "CXE", "concept": True,
                          "subsumes": c["subsumes"], "path": f"company.{k}", "description": c["desc"],
                          "statutory_idea": c["idea"], "statute": dict(sorted(st.items()))})
        else:
            new = {cc: s for cc, s in st.items() if cc not in have[k]}
            if new:
                lines.append({"key": k, "extends": True, "record": c["record"], "read_by": sorted(new), "since": "concept-1",
                              "by": "CXE", "concept": True, "statute": dict(sorted(new.items()))})
    if dry:
        for l in lines:
            print(json.dumps(l, ensure_ascii=False)[:300])
    else:
        with open(REG, "a") as f:
            for l in lines:
                f.write(json.dumps(l, ensure_ascii=False) + "\n")
    fcntl.flock(lock, fcntl.LOCK_UN)
    print(f"{len(lines)} lines {'(dry)' if dry else 'appended'}; wired countries {len(ok)}: {' '.join(ok)}")


if __name__ == "__main__":
    main()
