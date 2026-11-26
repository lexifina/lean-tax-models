#!/usr/bin/env python3
"""Append the composer inputs added in v2/v2.1 (residence, presence, rules between lines, dated law) to
cover/registry/inputs.jsonl under flock; a (record, key) already there is skipped."""
import os, json, fcntl

COVER = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
REG, LOCK = f"{COVER}/registry/inputs.jsonl", f"{COVER}/registry/.lock"
LC, LCV = "local currency / year", "local currency"
R = []


def add(key, record, typ, cls, subst, path, desc, values=None, unit=None):
    e = {"key": key, "record": record, "type": typ, "class": cls, "substitutes_for": subst,
         "unit": unit or (LC if typ == "amount" else None), "read_by": ["composer"], "since": "cover-2", "by": "CH",
         "path": path, "description": desc}
    if values:
        e["values"] = values
    R.append(e)


# dated law
add("lawBefore", "scenario", "date", "regime-election", None, "lawBefore",
    "read every dated composer rule (treaties, residence, relief, place of supply, rules between lines) as in force "
    "the day before this date")
add("law", "scenario", "enum", "regime-election", None, "law",
    "'pre-<year>': the law in force before 1 January of that year (same effect as lawBefore '<year>-01-01'); "
    "models may read it for their own dated rules")
add("residenceDate", "scenario", "date", "regime-election", None, "residenceDate",
    "date on which residence tests are applied (default 31 December of the year)")
add("socialSecurity", "scenario", "enum", "regime-election", None, "socialSecurity",
    "social contributions on wages taxed at source: stateOfWork (default) or both", ["stateOfWork", "both"])
add("group.revenueEur", "scenario", "amount", "entity-status", None, "group.revenueEur",
    "consolidated revenue of the group the entities belong to, EUR (minimum-tax scope)", unit="EUR / year")
add("group.upe", "scenario", "enum", "entity-status", None, "group.upe", "id of the group's ultimate parent entity")
# entity residence and status
for k, t, c, s, d, v in [
    ("incorporatedIn", "enum", "entity-status", "managedIn", "country under whose law the entity is incorporated", None),
    ("managedIn", "enum", "entity-status", "incorporatedIn", "country of central management and control / effective management", None),
    ("incorporated", "date", "entity-status", None, "date of incorporation", None),
    ("continuedTo", "enum", "entity-status", "incorporatedIn", "country under whose law the entity was continued (re-domiciled)", None),
    ("controlledByNonResidents", "flag", "entity-status", None, "the entity is controlled by non-residents of its country", None),
    ("foreignProfit", "amount", "business-income", None, "part of the entity's profit from sources outside its country of residence", None),
    ("remitted", "amount", "business-income", None, "part of the foreign profit received in the country of residence", None),
    ("principalPurpose", "flag", "entity-status", None, "obtaining a treaty benefit was one of the principal purposes of the arrangement", None),
    ("beneficialOwner", "flag", "entity-status", None, "the entity is the beneficial owner of what it receives (false: it passes it on)", None),
    ("substance.expenditure", "amount", "entity-status", None, "annual operating expenditure in the country of residence", None),
    ("substance.employees", "count", "entity-status", None, "employees in the country of residence", None),
    ("substance.economicActivity", "flag", "entity-status", None, "the entity carries on a substantive economic activity with staff, equipment and premises", None),
    ("presence.fixedPlace", "flag", "entity-status", "presence.agent", "a fixed place of business in the host country", None),
    ("presence.auxiliaryOnly", "flag", "entity-status", None, "the activity there is only preparatory or auxiliary", None),
    ("presence.agent", "enum", "entity-status", "presence.fixedPlace", "a person acting for the entity in the host country", ["dependent", "commissionaire", "independent"]),
    ("presence.concludesContractsInName", "flag", "entity-status", None, "the agent concludes contracts in the entity's name", None),
    ("presence.principalRole", "flag", "entity-status", None, "the agent habitually plays the principal role leading to contracts", None),
    ("presence.siteMonths", "count", "entity-status", None, "months of each building or construction site in the host country", None),
    ("presence.profit", "amount", "business-income", None, "profit attributable to the activity in the host country", None),
    ("presence.arrangedWithoutPE", "flag", "entity-status", None, "the activity is arranged so that no permanent establishment arises (diverted-profit rules)", None),
    ("presence.physical", "flag", "entity-status", None, "physical presence (property, staff) in a US state", None),
    ("salesInto.amount", "amount", "business-income", None, "sales into a US state in the year", None),
    ("salesInto.transactions", "count", "business-income", None, "separate sales into a US state in the year", None),
    ("state", "enum", "entity-status", None, "US state of the entity or household (US-CA, US-MT, ...)", None),
    ("marketRevenue", "amount", "business-income", None, "revenue from users or advertisers in a country, by country", None),
    ("groupRevenueEur", "amount", "entity-status", None, "worldwide revenue of the entity's group, EUR", None),
    ("globe.payroll", "amount", "labour-income", None, "eligible payroll costs of the entity (minimum tax)", None),
    ("globe.tangibleAssets", "amount", "valuation", None, "carrying value of eligible tangible assets (minimum tax)", None),
    ("passiveIncome", "amount", "capital-income", None, "part of the entity's profit that is interest, royalties, dividends or rent", None),
    ("controlFunctions", "flag", "entity-status", None, "the entity's staff control the risks it bears (false: capital without control)", None),
    ("capital", "amount", "valuation", None, "equity capital the entity provides for its activity", None),
    ("riskFreeBp", "bp", "valuation", None, "risk-free rate of return on capital", None),
    ("inversion.formerOwnersBp", "bp", "entity-status", None, "share of a new parent held by the former shareholders of the domestic company it acquired", None),
    ("inversion.substantialBusiness", "flag", "entity-status", None, "the group has substantial business activities in the new parent's country", None),
    ("activeForeignIncomeBp", "bp", "business-income", None, "share of the entity's gross income from an active business abroad (three years)", None),
    ("levy", "amount", "deduction", None, "a levy the entity pays to a state as owner of a natural resource it extracts", None),
    ("structuredArrangement", "flag", "entity-status", None, "the foreign tax arises in a structured passive investment arrangement", None),
    ("rdCosts", "amount", "deduction", None, "research and development expenditure of the entity", None),
    ("rdReimbursed", "amount", "deduction", None, "part of the research expenditure reimbursed by another person", None),
    ("taxCredits", "amount", "deduction", None, "income-tax credits the entity claims, each {amount, refundable, statute}", None),
    ("peProfit", "amount", "business-income", None, "profit attributable to a branch or permanent establishment", None)]:
    add(k, "entity", t, c, s, f"entities[i].{k}", d, v)
add("days", "adult", "count", "person-attribute", None, "household.adults[i].days.<cc>",
    "days of presence in each country in the year", unit="days")
add("home", "adult", "enum", "person-attribute", None, "household.adults[i].home",
    "country where the adult has a permanent home")
add("useTaxSelfAssessed", "household", "flag", "regime-election", None, "household.useTaxSelfAssessed",
    "the household reports use tax on purchases a seller did not tax")
# flows
add("supply", "flow", "amount", "consumption", None, "flows[i] (kind 'supply').amount",
    "goods or services sold by the recipient to the payer, net of VAT")
add("profitShare", "flow", "amount", "capital-income", "dividend", "flows[i] (kind 'profitShare').amount",
    "a share of profits paid under a profit-participation contract")
for k, t, d, v in [
    ("good", "enum", "good or service supplied", None),
    ("supplyKind", "enum", "services (electronic, telecommunication, broadcasting) or goods", ["services", "goods"]),
    ("placeOfSupply", "enum", "override of the place of supply", ["customer", "supplier"]),
    ("registeredIn", "enum", "US state where a vehicle bought is registered", None),
    ("garagedIn", "enum", "US state where a vehicle bought is kept", None),
    ("monthsBeforeEntry", "count", "months between purchase and bringing the vehicle into the home state", None),
    ("sellerState", "enum", "US state of a seller outside the scenario", None),
    ("buyerState", "enum", "US state of the buyer when not on its record", None),
    ("asset.issuerCountry", "enum", "country of the company whose shares are sold", None),
    ("asset.localValueBp", "bp", "share of the value of the shares sold derived from assets in a country, by country", None),
    ("asset.acquired", "date", "date the asset sold was acquired", None),
    ("asset.situs", "enum", "country where an inherited asset is situated", None),
    ("remitted", "flag", "foreign income brought into the country of residence", None),
    ("earnedYear", "count", "year the foreign income was earned", None),
    ("remittedYear", "count", "year the foreign income was brought in", None),
    ("whtExempt", "enum", "the statute under which the payment bears no withholding (e.g. a non-resident declaration)", None),
    ("currencyOf", "enum", "country whose currency the flow's amounts are in", None),
    ("sourceCountry", "enum", "country where the income arises when it differs from the payer's", None)]:
    add(k, "flow", t, "transfer" if t != "amount" else "consumption", None, f"flows[i].{k}", d, v)


def main():
    with open(LOCK, "a") as lk:
        fcntl.flock(lk, fcntl.LOCK_EX)
        have = set()
        if os.path.exists(REG):
            for l in open(REG):
                try:
                    e = json.loads(l)
                    have.add((e.get("record"), e.get("key")))
                except Exception:
                    pass
        n = 0
        with open(REG, "a") as f:
            for e in R:
                if (e["record"], e["key"]) in have:
                    continue
                have.add((e["record"], e["key"]))
                f.write(json.dumps(e, ensure_ascii=False) + "\n")
                n += 1
    print("appended", n, "of", len(R))


if __name__ == "__main__":
    main()
