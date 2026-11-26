#!/usr/bin/env python3
"""Append every existing kernel input (API.md s. 2 and s. 4e, kernel 1.x-2.17) and the composer's inputs (cover/2)
to cover/registry/inputs.jsonl, under flock. A (record, key) already registered is skipped. `path` is where the key
sits in a kernel --global line (i = list index) or in a cover/2 scenario."""
import os, json, fcntl

COVER = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
REG = f"{COVER}/registry/inputs.jsonl"
LOCK = f"{COVER}/registry/.lock"
LC = "local currency / year"
LCV = "local currency"

ASSET_KINDS = ["home", "realEstate", "land", "listedShares", "unlistedShares", "bonds", "deposits", "business",
               "pensionFund", "vehicle", "other"]
GOODS = ["food", "nonAlcoholic", "beer", "wine", "spirits", "cigarettes", "tobaccoOther", "clothing", "rent", "water",
         "electricity", "gas", "petrol", "diesel", "heatingOil", "medicines", "health", "transport", "communication",
         "recreation", "books", "newspapers", "education", "restaurants", "hotels", "financial", "insurance", "other"]
RELATIONS = ["spouse", "child", "grandchild", "parent", "sibling", "nieceNephew", "otherRelative", "unrelated",
             "charity"]
SECTORS = ["general", "commercialTrading", "manufacturing", "telecom", "bank", "insurer", "petroleum", "mining",
           "agriculture", "tourism", "shipping", "utilities"]
FLOW_KINDS = ["salary", "bonus", "dividend", "interest", "royalty", "rent", "managementFee", "loan", "loanRepayment",
              "capitalReturn", "buyback", "liquidation", "contributionInKind", "sale", "gift", "inheritance",
              "premium", "pensionContribution", "distribution", "commission", "services"]
ENTITY_KINDS = ["company", "partnership", "llp", "limitedPartnership", "llc", "trust", "foundation", "fund", "reit",
                "cooperative", "huf", "branch", "captive"]

R = []


def add(key, record, typ, cls, subst, unit, path, since, desc, values=None):
    e = {"key": key, "record": record, "type": typ, "class": cls, "substitutes_for": subst, "unit": unit,
         "read_by": ["kernel"] if not since.startswith("cover") else ["composer"], "since": since, "by": "CH",
         "path": path, "description": desc}
    if values:
        e["values"] = values
    R.append(e)


# ---- 1.x household (Canon, API.md s. 2)
add("age", "adult", "count", "person-attribute", None, "years", "household.adults[i].age", "kernel-1.0",
    "age of the adult at the end of the tax year")
add("wages", "adult", "amount", "labour-income", None, LC, "household.adults[i].wages", "kernel-1.0",
    "gross employment income of the adult (salary, wages, bonuses) before employee contributions")
add("selfEmployment", "adult", "amount", "business-income", "wages", LC, "household.adults[i].selfEmployment",
    "kernel-1.0", "net profit of the adult's own trade, business or profession")
add("pension", "adult", "amount", "labour-income", "wages", LC, "household.adults[i].pension", "kernel-1.0",
    "pension income received by the adult (occupational, private or state)")
add("married", "household", "flag", "person-attribute", "cohabiting", None, "household.married", "kernel-1.0",
    "the two adults are married or in a registered partnership")
add("cohabiting", "household", "flag", "person-attribute", None, None, "household.cohabiting", "kernel-1.0",
    "two unmarried adults live together as a couple")
add("age", "child", "count", "person-attribute", None, "years", "household.children[i].age", "kernel-1.0",
    "age of a dependent child")
add("interest", "household", "amount", "capital-income", None, LC, "household.interest", "kernel-1.0",
    "interest received by the household (deposits, bonds, loans made)")
add("dividends", "household", "amount", "capital-income", "interest", LC, "household.dividends", "kernel-1.0",
    "dividends received by the household from companies")
add("capitalGains", "household", "amount", "gain", "dividends", LC, "household.capitalGains", "kernel-1.0",
    "net realised capital gains of the household (aggregate; a disposals record must not repeat it)")
add("rentalIncome", "household", "amount", "capital-income", None, LC, "household.rentalIncome", "kernel-1.0",
    "net rent received from letting property")
add("charitable", "household", "amount", "deduction", None, LC, "household.charitable", "kernel-1.0",
    "gifts to charities and other approved bodies")
add("pensionContributions", "household", "amount", "contribution", None, LC, "household.pensionContributions",
    "kernel-1.0", "contributions the household pays into pension schemes")
add("region", "household", "enum", "person-attribute", None, None, "household.region", "kernel-1.0",
    "sub-national region of residence as the model names it (e.g. 'scotland')")
add("year", "scenario", "count", "person-attribute", None, "calendar year", "year", "kernel-2.10",
    "tax year of the line: picks the year key (2025 model, 2026 key)")
add("date", "scenario", "date", "person-attribute", None, "YYYY-MM-DD", "date", "kernel-2.10",
    "date of the line's events: picks the rules in force that day")

# ---- adult attributes (2.6, 2.7, 2.9)
for k, t, c, d, v in [
    ("national", "flag", "person-attribute", "the adult is a national of the country", None),
    ("nationality", "enum", "person-attribute", "the adult's nationality, ISO 3166 alpha-2", None),
    ("resident", "flag", "person-attribute", "the adult is resident in the country for tax purposes", None),
    ("religion", "enum", "person-attribute", "the adult's religion, where a statute keys a levy on it", None),
    ("zakatLiable", "flag", "person-attribute", "the adult is liable to zakat (wins over religion)", None),
    ("zakatExemptDeclared", "flag", "regime-election", "a declaration of exemption from zakat deduction was filed",
     None),
    ("zakatableWealth", "amount", "valuation", "the adult's own zakatable wealth figure", None),
    ("employerRiskClass", "enum", "person-attribute", "risk or industry class of the adult's employer", None),
    ("employerSector", "enum", "person-attribute", "sector of the adult's employer (company.sector names)", SECTORS),
    ("employerPayroll", "amount", "person-attribute", "annual payroll of the adult's employer", None),
    ("employerEmployees", "count", "person-attribute", "headcount of the adult's employer", None),
    ("employerTurnover", "amount", "person-attribute", "annual turnover of the adult's employer", None)]:
    add(k, "adult", t, c, None, LC if t == "amount" else None, f"household.adults[i].{k}", "kernel-2.6", d, v)

# ---- incomes[] (2.0): one key per kind (the record's amount) and the record's attributes
IK = {"wages": ("labour-income", None, "employment income item"),
      "selfEmployment": ("business-income", "wages", "business income item"),
      "pension": ("labour-income", "wages", "pension income item"),
      "interest": ("capital-income", None, "interest item"),
      "dividend": ("capital-income", "interest", "dividend item"),
      "rent": ("capital-income", None, "rent item"),
      "royalty": ("capital-income", "dividend", "royalty for the use of intellectual property"),
      "services": ("business-income", "wages", "fees for services"),
      "other": ("capital-income", None, "income of another kind")}
for k, (c, s, d) in IK.items():
    add(k, "incomes[]", "amount", c, s, LC, f"incomes[i] (kind '{k}').amount", "kernel-2.0",
        f"{d}: an incomes record of kind '{k}' (additional to the household aggregates)")
for k, t, c, d, v in [
    ("person", "count", "person-attribute", "0 = first adult (or the company), 1 = second adult", None),
    ("foreign", "flag", "capital-income", "the item has a foreign source", None),
    ("withheld", "amount", "capital-income", "tax withheld at source on the item (domestic or foreign)", None),
    ("payer", "enum", "capital-income", "who pays the item", ["bank", "company", "government", "fund", "individual",
                                                             "other"]),
    ("payerResident", "flag", "capital-income", "the payer is resident in the country", None),
    ("date", "date", "capital-income", "date the item was received", None)]:
    add(k, "incomes[]", t, c, None, LC if t == "amount" else None, f"incomes[i].{k}",
        "kernel-2.0" if k in ("person", "foreign", "withheld") else "kernel-2.17", d, v)
for k in ("interest", "dividends"):
    add(f"incomePayers.{k}.payer", "household", "enum", "capital-income", None, None, f"incomePayers.{k}.payer",
        "kernel-2.17", f"who pays the household aggregate '{k}'",
        ["bank", "company", "government", "fund", "individual", "other"])
    add(f"incomePayers.{k}.payerResident", "household", "flag", "capital-income", None, None,
        f"incomePayers.{k}.payerResident", "kernel-2.17", f"the payer of the household aggregate '{k}' is resident")

# ---- assets[] (2.0, 2.4, 2.7, 2.9, 2.16): one key per kind (market value) and attributes
AS = {"home": "realEstate", "realEstate": "home", "land": "realEstate", "listedShares": "bonds",
      "unlistedShares": "listedShares", "bonds": "deposits", "deposits": None, "business": "unlistedShares",
      "pensionFund": "deposits", "vehicle": None, "other": None}
for k, s in AS.items():
    add(k, "assets[]", "amount", "asset-attribute", s, LCV, f"assets[i] (kind '{k}').value", "kernel-2.0",
        f"a holding of kind '{k}' at its market value on the valuation date")
for k, t, c, d in [
    ("value", "amount", "valuation", "market value of the holding"),
    ("assessed", "amount", "valuation", "the statute's own value (cadastral, assessed, fiscal); -1 = not given"),
    ("debt", "amount", "valuation", "debt secured on or attributable to the holding"),
    ("person", "count", "person-attribute", "owner: 0 first adult, 1 second adult"),
    ("region", "enum", "property-attribute", "municipality or region code for local rates"),
    ("annualValue", "amount", "property-attribute", "annual rent or annual value where the statute taxes that"),
    ("areaM2", "count", "property-attribute", "floor area of a building or plot area of land, m2"),
    ("rent", "amount", "property-attribute", "annual rent received for the asset"),
    ("let", "flag", "property-attribute", "the asset is let"),
    ("lessee.nationality", "enum", "property-attribute", "nationality of the tenant (ISO)"),
    ("lessee.national", "flag", "property-attribute", "the tenant is a national"),
    ("lessee.resident", "flag", "property-attribute", "the tenant is resident"),
    ("lessee.kind", "enum", "property-attribute", "the tenant is a company or an individual"),
    ("zoneValueM2", "amount", "valuation", "official zone price per m2"),
    ("buildYear", "count", "property-attribute", "year the building was built"),
    ("floor", "count", "property-attribute", "floor of the unit (negative below ground)"),
    ("frontages", "count", "property-attribute", "number of street frontages")]:
    add(k, "assets[]", t, c, None, LCV if t == "amount" else ("m2" if k == "areaM2" else None), f"assets[i].{k}",
        "kernel-2.0" if k in ("value", "assessed", "debt", "person", "region", "annualValue") else "kernel-2.4", d)
for k, t, d in [
    ("vehicleKind", "enum", "kind of vehicle (car, motorcycle, truck, bus, boat, aircraft ...)"),
    ("engineCcm", "count", "engine capacity, cm3"), ("engineKw", "count", "engine power, kW"),
    ("fiscalHp", "count", "fiscal horsepower"), ("co2GKm", "count", "CO2 emissions, g/km"),
    ("massKg", "count", "mass, kg"), ("fuel", "enum", "fuel (petrol, diesel, electric, hybrid, lpg ...)"),
    ("firstRegYear", "count", "year of first registration"), ("firstRegMonth", "count", "month of first registration"),
    ("firstRegDate", "date", "date of first registration"), ("seats", "count", "number of seats"),
    ("months", "count", "months held in the year"), ("registeredThisYear", "flag", "first registered in the year"),
    ("euroClass", "enum", "Euro emission class 0-7"), ("listPrice", "amount", "list price when new"),
    ("heldFrom", "date", "date the vehicle was acquired"), ("heldTo", "date", "date the vehicle was disposed of"),
    ("km", "count", "kilometres driven in the tax year")]:
    add(f"vehicle.{k}", "assets[]", t, "asset-attribute", None, LCV if t == "amount" else None,
        f"assets[i] (kind 'vehicle').{k}; also company.vehicles[k].{k}", "kernel-2.4", d)

# ---- disposals[] (2.0, 2.17)
add("disposal", "disposals[]", "amount", "gain", "capitalGains", LCV, "disposals[i].proceeds", "kernel-2.0",
    "a sale of an asset: the proceeds (with cost, costs, holding period)")
for k, t, c, d, v in [
    ("kind", "enum", "disposal-attribute", "kind of asset sold", ASSET_KINDS),
    ("proceeds", "amount", "disposal-attribute", "sale proceeds", None),
    ("cost", "amount", "disposal-attribute", "acquisition cost (historical, unindexed)", None),
    ("costs", "amount", "disposal-attribute", "incidental costs of acquisition and sale", None),
    ("heldMonths", "count", "disposal-attribute", "holding period in months at the date of sale", None),
    ("acquiredYear", "count", "disposal-attribute", "year acquired (indexation tables)", None),
    ("acquired", "date", "disposal-attribute", "acquisition date", None),
    ("date", "date", "disposal-attribute", "sale date", None),
    ("person", "count", "person-attribute", "seller: 0 first adult, 1 second adult", None),
    ("mainHome", "flag", "disposal-attribute", "the asset sold was the seller's main home", None),
    ("stakeBp", "bp", "disposal-attribute", "shareholding in the company sold", None),
    ("listed", "flag", "disposal-attribute", "the security sold is listed", None),
    ("indexBp", "bp", "disposal-attribute", "statutory index factor for the cost (10000 = none)", None)]:
    add(k, "disposals[]", t, c, None, LCV if t == "amount" else None, f"disposals[i].{k}",
        "kernel-2.17" if k in ("acquired", "date") else "kernel-2.0", d, v)

# ---- transfers[] (2.0, 2.1.1)
add("gift", "transfers[]", "amount", "transfer", "inheritance", LCV, "transfers[i] (kind 'gift').value",
    "kernel-2.0", "a lifetime gift received: market value of what passes")
add("inheritance", "transfers[]", "amount", "transfer", "gift", LCV, "transfers[i] (kind 'inheritance').value",
    "kernel-2.0", "an inheritance received: market value of what passes")
for k, t, c, d, v in [
    ("value", "amount", "valuation", "market value of what passes", None),
    ("assessed", "amount", "valuation", "statutory value where the statute values differently (-1 none)", None),
    ("relation", "enum", "person-attribute", "relationship of the recipient to the donor or deceased", RELATIONS),
    ("prior", "amount", "transfer", "earlier gifts from the same donor: list of {value, yearsBefore}", None),
    ("person", "count", "person-attribute", "recipient: 0 first adult, 1 second adult", None),
    ("recipientAge", "count", "person-attribute", "age of the recipient", None),
    ("homeValue", "amount", "valuation", "part of the value that is the family home", None),
    ("businessValue", "amount", "valuation", "part of the value that is business property", None),
    ("assetKind", "enum", "asset-attribute", "kind of property passing", ASSET_KINDS),
    ("realPropertyValue", "amount", "valuation", "part of the value that is real property", None)]:
    add(k, "transfers[]", t, c, None, LCV if t == "amount" else None, f"transfers[i].{k}",
        "kernel-2.1" if k in ("assetKind", "realPropertyValue") else "kernel-2.0", d, v)

# ---- purchases[] (2.0, 2.16)
add("purchase", "purchases[]", "amount", "asset-attribute", None, LCV, "purchases[i].price", "kernel-2.0",
    "an acquisition attracting transfer or stamp duty: the price")
for k, t, d, v in [("kind", "enum", "kind of asset bought", ASSET_KINDS), ("price", "amount", "price paid", None),
                   ("assessed", "amount", "statutory value of what is bought (-1 none)", None),
                   ("firstHome", "flag", "the buyer's first home", None),
                   ("additionalHome", "flag", "an additional dwelling of the buyer", None),
                   ("nonResident", "flag", "the buyer is non-resident", None),
                   ("region", "enum", "region of the asset", None), ("date", "date", "date of purchase", None),
                   ("used", "flag", "a used vehicle or second-hand good", None)]:
    add(k, "purchases[]", t, "asset-attribute", None, LCV if t == "amount" else None, f"purchases[i].{k}",
        "kernel-2.16" if k in ("date", "used") else "kernel-2.0", d, v)

# ---- consumption basket (2.0, 2.1, 2.8, 2.9)
for g in GOODS:
    add(f"consumption.{g}", "household", "amount", "consumption", None, LC, f"consumption[i] (good '{g}').amount",
        "kernel-2.0", f"tax-inclusive spending on {g}")
for k, t, d in [("quantity", "count", "physical quantity in thousandths of the good's unit (litres, sticks, kWh)"),
                ("abvBp", "bp", "alcoholic strength, bp of volume"), ("date", "date", "date bought"),
                ("massG", "count", "mass in grams"), ("platoBp", "bp", "degree Plato x 100"),
                ("sugarMg100ml", "count", "mg of sugar per 100 ml"), ("sub", "enum", "sub-category of the good"),
                ("imported", "flag", "the good is imported"), ("hs", "enum", "HS tariff code"),
                ("origin", "enum", "country of origin (ISO) or 'domestic'"),
                ("customsValue", "amount", "customs value"), ("containerMl", "count", "container size, ml"),
                ("exFactoryValue", "amount", "manufacturer's selling value of the line")]:
    add(f"consumption.{k}", "household", t, "consumption", None, LCV if t == "amount" else None,
        f"consumption[i].{k}", "kernel-2.1", d)
add("importedGoods", "household", "enum", "consumption", None, None, "importedGoods", "kernel-2.1",
    "list of goods bought imported", GOODS)
add("localGoods", "household", "enum", "consumption", None, None, "localGoods", "kernel-2.17",
    "list of goods bought locally produced", GOODS)

# ---- property (2.15, 2.16, 2.17)
for k, t, c, d, v in [
    ("marketValue", "amount", "valuation", "what the property would sell for", None),
    ("assessedValue", "amount", "valuation", "the value a tax assessment gives it", None),
    ("cadastralValue", "amount", "valuation", "the value the cadastre or land register gives it", None),
    ("rentalValue", "amount", "valuation", "its annual rental value", None),
    ("landArea", "count", "property-attribute", "land area, m2", None),
    ("builtArea", "count", "property-attribute", "buildings' floor area, m2", None),
    ("rooms", "count", "property-attribute", "number of rooms", None),
    ("use", "enum", "property-attribute", "use of the property",
     ["residential", "commercial", "industrial", "agricultural", "vacant"]),
    ("zone", "enum", "property-attribute", "zone, municipality or district code", None),
    ("ownerOccupied", "flag", "property-attribute", "the entity lives in it as its home", None),
    ("ownerNational", "flag", "person-attribute", "the owner is a national", None),
    ("ownerNationality", "enum", "person-attribute", "the owner's nationality (ISO)", None),
    ("farms", "count", "property-attribute", "the owner's agricultural holdings, this one included", None),
    ("dwelling", "enum", "property-attribute", "type of dwelling", ["house", "flat"]),
    ("buildingKind", "enum", "property-attribute", "kind of building as the model's value table names it", None),
    ("locality", "enum", "property-attribute", "locality as the model's value table names it", None),
    ("transfers.price", "amount", "property-attribute", "price of a transfer of the property", None),
    ("transfers.date", "date", "property-attribute", "date of a transfer of the property", None),
    ("transfers.buyerType", "enum", "property-attribute", "buyer type", ["individual", "company", "nonResident"]),
    ("transfers.firstHome", "flag", "property-attribute", "the transfer is of the buyer's first home", None),
    ("transfers.newBuild", "flag", "property-attribute", "the property is newly built", None),
    ("transfers.role", "enum", "property-attribute", "the entity's role in the transfer", ["buyer", "seller"])]:
    add(k, "property", t, c, None, LCV if t == "amount" else None, f"property.{k}",
        "kernel-2.15" if k not in ("ownerNational", "ownerNationality", "farms", "dwelling", "buildingKind",
                                   "locality") else "kernel-2.17", d, v)

# ---- company (2.0 Company, 2.3, 2.4, 2.5, 2.9, 2.17)
CF = [("turnover", "amount", "business-income", None, "turnover of the year"),
      ("profit", "amount", "business-income", None, "profit before tax as per the accounts"),
      ("addBacks", "amount", "deduction", None, "non-deductible expenses added back"),
      ("exemptIncome", "amount", "business-income", None, "income exempt by statute (other than dividends)"),
      ("dividendsReceived", "amount", "capital-income", None, "dividends received (included in profit)"),
      ("participationBp", "bp", "entity-status", None, "stake from which the dividends received come"),
      ("interestExpense", "amount", "deduction", None, "net interest expense (deducted in profit)"),
      ("ebitda", "amount", "business-income", None, "tax EBITDA for interest limitation (0 = profit + interest)"),
      ("debt", "amount", "valuation", "equity", "debt on the balance sheet"),
      ("equity", "amount", "valuation", "debt", "equity on the balance sheet"),
      ("lossesForward", "amount", "deduction", None, "tax losses brought forward"),
      ("assets", "amount", "valuation", None, "balance-sheet total"),
      ("employees", "count", "entity-status", None, "number of employees"),
      ("payroll", "amount", "labour-income", None, "gross wages paid by the company"),
      ("dividendsPaid", "amount", "capital-income", None, "dividends paid in the year"),
      ("region", "enum", "entity-status", None, "region of the company for local rates"),
      ("flags", "enum", "regime-election", None, "statuses and regimes the statute keys on (strings)"),
      ("sector", "enum", "entity-status", None, "sector of the company"),
      ("riskClass", "enum", "entity-status", None, "risk or industry class of the company"),
      ("muslimOwnershipBp", "bp", "entity-status", None, "share of the company held by Muslim owners"),
      ("zakatLiable", "flag", "entity-status", None, "the company is liable to zakat"),
      ("zakatBase", "amount", "valuation", None, "the zakat base the statute defines"),
      ("zakatShareBp", "bp", "entity-status", None, "zakat-liable ownership share"),
      ("exemptShareBp", "bp", "entity-status", None, "exempt ownership share")]
for k, t, c, s, d in CF:
    add(k, "company", t, c, s, LC if t == "amount" else None, f"company.{k}",
        "kernel-2.0" if k not in ("sector", "riskClass", "muslimOwnershipBp", "zakatLiable", "zakatBase",
                                  "zakatShareBp", "exemptShareBp") else "kernel-2.5", d,
        SECTORS if k == "sector" else None)
for k, t, d in [("sales.good", "enum", "good or service of a supply made (net of VAT)"),
                ("sales.net", "amount", "a supply made, net of VAT"),
                ("sales.export", "flag", "the supply is exported"),
                ("inputs.good", "enum", "good or service of a supply bought (net of VAT)"),
                ("inputs.net", "amount", "a supply bought, net of VAT")]:
    add(k, "company", t, "consumption", None, LC if t == "amount" else None, f"company.{k.split('.')[0]}[i]."
        f"{k.split('.')[1]}", "kernel-2.0", d, GOODS if t == "enum" else None)
for k, t, d, v in [("kind", "enum", "kind of payment to a non-resident",
                    ["wages", "selfEmployment", "pension", "interest", "dividend", "rent", "royalty", "services",
                     "other"]),
                   ("amount", "amount", "amount paid to a non-resident", None),
                   ("toCompany", "flag", "the recipient is a company", None),
                   ("stakeBp", "bp", "the recipient's stake in the payer", None),
                   ("recipientState", "enum", "the recipient's state (ISO)", None),
                   ("lowTax", "flag", "the recipient's state is low-tax by the statute's list", None),
                   ("nonCooperative", "flag", "the recipient's state is on a non-cooperative list", None),
                   ("euEea", "flag", "the recipient's state is in the EU or EEA", None),
                   ("treaty", "flag", "a tax treaty applies with the recipient's state", None)]:
    add(f"paymentsAbroad.{k}", "company", t, "capital-income", None, LC if t == "amount" else None,
        f"company.paymentsAbroad[i].{k}", "kernel-2.0" if k in ("kind", "amount", "toCompany", "stakeBp")
        else "kernel-2.4", d, v)
add("localRates", "scenario", "amount", "valuation", None, None, "localRates.<key>.rate", "kernel-2.8",
    "the municipality's own rate for a local tax, with source and date")
add("fxRates", "scenario", "amount", "valuation", None, "local currency per unit", "fxRates.<CUR>", "kernel-2.7",
    "the entity's exchange rate for a foreign currency")

# ---- bank and payment flows (2.14, 2.17)
for k, d in [("bankDebits", "money debited from the entity's bank and payment accounts"),
             ("bankCredits", "money credited to those accounts"),
             ("savingsDebits", "the part of bankDebits on savings accounts"),
             ("savingsCredits", "the part of bankCredits on savings accounts"),
             ("chequesPaid", "cheques the entity drew that were paid"),
             ("transfersSent", "electronic transfers the entity ordered to accounts of others"),
             ("cashWithdrawals", "cash withdrawn from bank and payment accounts"),
             ("cashPayments", "payments the entity made in cash against a receipt"),
             ("cashReceipts", "payments the entity received in cash and gave a receipt for"),
             ("mobileMoneyWithdrawals", "cash withdrawn from mobile-money wallets"),
             ("mobileMoneyTransfers", "mobile-money transfers sent to others"),
             ("airtime", "phone credit bought"), ("telecomBills", "phone and internet billed")]:
    add(f"flows.{k}", "household", "amount", "consumption", "flows.cashPayments" if k in (
        "transfersSent", "chequesPaid") else None, LC, f"flows.{k}", "kernel-2.14", d)
add("flows.foreignCurrencyBp", "household", "bp", "consumption", None, None, "flows.foreignCurrencyBp",
    "kernel-2.17", "part of every flow amount made in foreign currency")

# ---- records (2.16)
for k, t, d, v in [("kind", "enum", "kind of stamped instrument", ["receipt", "contract", "lease", "loan",
                    "shareTransfer", "cheque", "bill", "insurancePolicy", "powerOfAttorney", "other"]),
                   ("amount", "amount", "stated amount of the instrument (premium for a policy)", None),
                   ("date", "date", "date of the instrument", None),
                   ("paymentMethod", "enum", "how it is paid",
                    ["cash", "cheque", "transfer", "card", "mobileMoney", "other"]),
                   ("role", "enum", "the entity issues or holds it", ["issuer", "holder"]),
                   ("counterparty", "enum", "the other party",
                    ["individual", "company", "state", "bank", "nonResident", "other"]),
                   ("count", "count", "identical instruments", None), ("sheets", "count", "sheets", None),
                   ("termMonths", "count", "a loan's term in months", None),
                   ("onDemand", "flag", "a loan payable on demand", None),
                   ("class", "enum", "sub-kind as the model names it", None)]:
    add(f"documents.{k}", "household", t, "transfer", None, LCV if t == "amount" else None, f"documents[i].{k}",
        "kernel-2.16", d, v)
for k, t, d, v in [("value", "amount", "consideration of a securities trade", None),
                   ("date", "date", "trade date", None), ("domestic", "flag", "the issuer is domestic", None),
                   ("dealer", "flag", "a securities dealer is party or intermediary", None),
                   ("listed", "flag", "the security is listed", None), ("side", "enum", "buy or sell", ["buy", "sell"]),
                   ("kind", "enum", "kind of security", ["share", "bond", "fund", "other"]),
                   ("class", "enum", "sub-kind as the model names it", None)]:
    add(f"securitiesTrades.{k}", "household", t, "transfer", None, LCV if t == "amount" else None,
        f"securitiesTrades[i].{k}", "kernel-2.16", d, v)
for k, t, d, v in [("kind", "enum", "kind of gambling", ["lottery", "betting", "casino", "gamingMachine", "bingo",
                                                         "raffle", "promotion", "online", "other"]),
                   ("stakes", "amount", "stakes placed (or received by an operator)", None),
                   ("winnings", "amount", "winnings (or prizes paid by an operator)", None),
                   ("date", "date", "date", None), ("role", "enum", "player or operator", ["player", "operator"]),
                   ("class", "enum", "sub-kind as the model names it", None)]:
    add(f"gambling.{k}", "household", t, "consumption", None, LCV if t == "amount" else None, f"gambling[i].{k}",
        "kernel-2.16", d, v)
for k, d in [("assets", "gross assets of the entity"), ("liabilities", "liabilities of the entity"),
             ("net", "net wealth figure (wins when given)")]:
    add(f"netWealth.{k}", "household", "amount", "valuation", None, LCV, f"netWealth.{k}", "kernel-2.16", d)

# ---- composer (cover/2): entities, flows, scenario
for k in ENTITY_KINDS:
    add(k, "entity", "enum", "entity-status", None if k == "company" else "company", None,
        f"entities[i].kind = '{k}'", "cover-1", f"an entity of kind '{k}' (treatment by country in "
        f"data/entity_treatment.json: opaque, transparent, exempt or model)")
for k, t, d in [("country", "enum", "country of incorporation or establishment of the entity (ISO)"),
                ("owners.shareBp", "bp", "an owner's share of the entity"),
                ("treatment", "enum", "override of the entity's treatment: opaque, transparent, exempt, model")]:
    add(k, "entity", t, "entity-status", None, None, f"entities[i].{k}", "cover-1", d)
FS = {"salary": None, "bonus": "salary", "commission": "salary", "dividend": "salary", "distribution": "dividend",
      "interest": "dividend", "royalty": "dividend", "rent": "dividend", "managementFee": "dividend",
      "services": "managementFee", "loan": "dividend", "loanRepayment": "dividend", "capitalReturn": "dividend",
      "buyback": "dividend", "liquidation": "dividend", "contributionInKind": "sale", "sale": None,
      "gift": "inheritance", "inheritance": "gift", "premium": None, "pensionContribution": "salary"}
FC = {"salary": "labour-income", "bonus": "labour-income", "commission": "labour-income", "dividend": "capital-income",
      "distribution": "capital-income", "interest": "capital-income", "royalty": "capital-income",
      "rent": "capital-income", "managementFee": "business-income", "services": "business-income",
      "loan": "transfer", "loanRepayment": "transfer", "capitalReturn": "transfer", "buyback": "gain",
      "liquidation": "gain", "contributionInKind": "gain", "sale": "gain", "gift": "transfer",
      "inheritance": "transfer", "premium": "deduction", "pensionContribution": "contribution"}
for k in FLOW_KINDS:
    add(k, "flow", "amount", FC[k], FS[k], LC, f"flows[i] (kind '{k}').amount", "cover-1",
        f"a payment of kind '{k}' from one entity or adult of the scenario to another")
for k, t, d in [("basis", "amount", "cost basis of what is sold, contributed or redeemed"),
                ("stakeBp", "bp", "the recipient's stake in the payer"),
                ("relation", "enum", "relation of recipient to donor (gifts, inheritances)"),
                ("asset.kind", "enum", "kind of asset sold or contributed"),
                ("asset.heldMonths", "count", "months the asset sold or contributed was held"),
                ("deductible", "flag", "override: the payment is deductible for the payer"),
                ("character", "enum", "override: the character the payment keeps at the recipient"),
                ("fromCountry", "enum", "payer's country when the payer is outside the scenario"),
                ("toCountry", "enum", "recipient's country when the recipient is outside the scenario")]:
    add(k, "flow", t, "transfer", None, LCV if t == "amount" else None, f"flows[i].{k}", "cover-1", d,
        RELATIONS if k == "relation" else (ASSET_KINDS if k == "asset.kind" else None))
add("residence", "adult", "enum", "person-attribute", None, None, "household.adults[i].residence", "cover-1",
    "country of tax residence of the adult (ISO); the adult's line runs on that country's model")
add("treaties", "scenario", "flag", "regime-election", None, None, "treaties", "cover-1",
    "apply treaty and EU-directive caps to withholding at source (default true)")
add("years", "scenario", "count", "person-attribute", None, None, "years[]", "cover-1",
    "a chain of yearly scenarios summed; state carried by each year's inputs")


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
