import BtGlobal.Corporate

/-!
# Bhutan 2026: corporate income tax and tax deducted at source from non-residents (1200)

Income Tax Act of Bhutan 2025, in force
1 January 2026, and the DRC public notification of
16.12.2025 on the new Act:
* para 1.2: "Company 22% Applies to all companies registered under applicable laws" (ITA 2001: 25 %, state enterprises 30 %). Trusts (30 %) and
  the significant-economic-presence option (5 % of turnover) are not in the input: not modelled.
* para 2 (Chapter 11 of the Act), TDS table: item 2 contractual income and service fees "5% for non-residents"
  (ITA 2001: 3 %); item 3 royalty income 5 % (unchanged) and rental income 5 % "for resident and non-resident" (no
  rule in the 2025 model); item 4 interest income "10% for resident and non-resident" (ITA 2001: 5 %); item 5 dividend
  income "10% for resident and non-resident individuals only" (ITA 2001: 10 % for every recipient). A dividend paid to a
  company abroad has no row in the table: it matches no rule and is listed as not read (incomplete), as any other payment.
-/

namespace BtGlobal.Y2026.Corporate
open TaxKernel TaxKernel.Global

/-- ITA 2025 s.36 and Schedule 3 para.12: "Dividends received or paid by a resident
company in respect of shareholding in another company." Full exemption, no positive
holding threshold; amounts are already included in company.profit. Source, URL/hash,
year and conditions: owners/BT/CORPORATE_DIVIDENDS.md. -/
def cit26 : CorpRegime :=
  { BtGlobal.Corporate.cit with
    sched := Schedule.flat 2200
    participationBp := 10000
    participationMinBp := 0 }

def explicitNonresident (co : Company) : Bool :=
  co.flags.any fun f => f.toLower == "nonresident"

def citStatute26 : String :=
  "Income Tax Act of Bhutan 2025 ss.28(1),36,193-194,229; Schedule 1 para.4: company 22%; Schedule 3 para.12: resident-company dividends from shareholdings exempt (2026)"

def notif : String := "Income Tax Act of Bhutan 2025 ch. 11; DRC public notification 16.12.2025 para 2, TDS table"

def wht26 : Wht :=
  { name := "Tax deducted at source from persons under limited tax liability (ITA 2025)", rules := [
      { kind := .dividend, toCompany := some false, rateBp := 1000,
        statute := notif ++ " item 5: dividend income 10 % for resident and non-resident individuals only" },
      { kind := .interest, rateBp := 1000, statute := notif ++ " item 4: interest income 10 % for resident and non-resident" },
      { kind := .royalty, rateBp := 500, statute := notif ++ " item 3: royalty income 5 % for resident and non-residents" },
      { kind := .rent, rateBp := 500, statute := notif ++ " item 3: rental income 5 % for resident and non-resident" },
      { kind := .services, rateBp := 500, statute := notif ++ " item 2: service fees and contractual income 5 % for non-residents" }] }

def families : List Family :=
  [{ name := "1200 corporate income tax and withholding", covers := [.cit],
     run := fun _ g _ => if g.entity != .company then [] else
       (if explicitNonresident g.company then [] else [cit26.citCharge g.company citStatute26])
       ++ wht26.charges g.company }]

def notes26 (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  if explicitNonresident g.company then
    ["1200 annual corporate income tax: explicit nonresident company needs source/PE/SEP treatment; not computed; resident participation exemption not applied"] else
    ["1200 ITA 2025: trusts (30 %) and the significant-economic-presence option (5 % of turnover) not modelled; the company rate 22 % applied"]

-- every changed value, 2026 and 2025 (the 2025 definitions in BtGlobal.Corporate)
#guard cit26.citTax { profit := 1000000 } == 220000
#guard BtGlobal.Corporate.cit.citTax { profit := 1000000 } == 250000   -- ITA 2001 s. 45.1A (2025-fix MC6)
#guard BtGlobal.Corporate.citState.citTax { profit := 1000000 } == 300000   -- ITA 2001 s. 45.1
#guard wht26.amount { kind := .services, amount := 100000 } == 5000
#guard BtGlobal.Corporate.wht.amount { kind := .services, amount := 100000 } == 3000
#guard wht26.amount { kind := .interest, amount := 100000 } == 10000
#guard BtGlobal.Corporate.wht.amount { kind := .interest, amount := 100000 } == 5000
#guard wht26.amount { kind := .dividend, amount := 100000, toCompany := false } == 10000
#guard (wht26.ruleFor { kind := .dividend, amount := 100000 }).isNone
#guard BtGlobal.Corporate.wht.amount { kind := .dividend, amount := 100000 } == 10000
#guard wht26.amount { kind := .royalty, amount := 100000 } == 5000
#guard BtGlobal.Corporate.wht.amount { kind := .royalty, amount := 100000 } == 5000
#guard wht26.amount { kind := .rent, amount := 100000 } == 5000
#guard (BtGlobal.Corporate.wht.ruleFor { kind := .rent, amount := 100000 }).isNone

end BtGlobal.Y2026.Corporate
