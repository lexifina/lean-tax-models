import NrGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Nauru 2025: business profits tax (1200) and non-resident tax (withholding)

Source: Business Tax Act 2016 (No. 31 of 2016), RONLAW consolidation "Service 6" (as amended to the Constitution
(Amendment) (No 2) Act 2026, which only renames the Republic) and the Business Tax (Amendment of Schedule 1)
Regulations 2024 (SL No. 22 of 2024, in force 1 July 2024), texts from the RONLAW search index
(`ronlaw.gov.nr/api/pdf/search`; `nr/law/nr_bta2016_serv6.txt`, `nr/law/nr_bta_sch1_regs2024.txt`, sha256 in `SHA256SUMS`).
* **s. 11** business profits tax at the Schedule 1 rates on taxable income. **Schedule 1 (1) (d)**: Category A resident
  company with annual gross revenue $0 - $15,000,000: 20 %; Category B above $15,000,000: 25 %; Category C resident
  company controlled by a non-resident associate 25 %; D (RPC business) 30 %. For 2025 and 2026: Category E,
  "Non-resident company conducting business in Naoero through a Permanent Establishment", 25 %; Category F,
  "through a Permanent Establishment in connection with the Regional Processing Centre", 30 %. A non-resident
  `entityKind: branch` carries the PE fact and its taxable profits. `company.sector: regionalProcessingCentre`
  states the Category F connection. A stated fishing branch is left unsupported (s. 11(3)(b) agreement conditions).
* **s. 17(2)(a)**: gross revenue excludes "a distribution by a resident company, partnership, or trust" (Act 27 of
  2020 s. 7, in force 1 January 2021; same in the 2026 consolidation). The resident company dividend portion of
  `company.dividendsReceived` is excluded; `company.foreignDividendsReceived` is the non-resident payer subset.
* **s. 13 (1)**: non-resident tax "on a non-resident person who has derived interest, a royalty, or insurance premium
  from sources in Naoero"; **Schedule 1 (3)**: "For any other person 20%" (30 % for RPC-related persons);
  **s. 44**: withheld by the payer. Dividends are not in s. 13: explicit 0 % rule (cited). Qualifying services
  fees are withheld separately under Employment and Services Tax Act 2014 ss. 12 and 18.
-/

namespace NrGlobal.Corporate
open TaxKernel TaxKernel.Global

def cit : CorpRegime :=
  { name := "Business profits tax",
    sched := Schedule.flat 2500,
    smallTurnover := 15000000,
    smallSched := Schedule.flat 2000 }

-- provenance: property (well-formedness of the parameter record)
theorem cit_valid : TaxKernel.Global.CorpRegime.wf cit = true := by decide

def citStatute : String := "Business Tax Act 2016 s. 11, Schedule 1 (1) (d) Categories A-B (SL 15 of 2018; SL 22 of 2024)"

def wht : Wht :=
  { name := "Non-resident tax (Business Tax Act 2016 s. 13)", rules := [
      { kind := .interest, rateBp := 2000, statute := "Business Tax Act 2016 s. 13 (1), s. 44 (1), Schedule 1 (3) (\"any other person 20%\")" },
      { kind := .royalty, rateBp := 2000, statute := "Business Tax Act 2016 s. 13 (1), s. 44 (1), Schedule 1 (3)" },
      { kind := .dividend, rateBp := 0, statute := "Business Tax Act 2016 s. 13 (1): non-resident tax covers interest, royalties and insurance premiums only" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

def servicesWht : Wht :=
  { name := "Services tax (Employment and Services Tax Act 2014 s. 12)", rules := [
      { kind := .services, rateBp := 2000, statute := "Employment and Services Tax Act 2014 s. 9 (1) (b) (i), s. 12 (1), (3), s. 18, Schedule (4) (c): any other non-resident person providing services 20 %" }] }

-- provenance: property (well-formedness of the parameter record)
theorem servicesWht_valid : TaxKernel.Global.Wht.wf servicesWht = true := by decide

def withholdingCharges (company : Company) : List Charge :=
  company.paymentsAbroad.zipIdx.map fun (payment, index) =>
    (if payment.kind == .services then servicesWht else wht).chargeOf payment index

def isNonresident (g : CanonGlobal) : Bool :=
  match g.raw.getObjVal? TaxKernel.K.«resident».name with
  | .ok (.bool false) => true
  | _ => false

def isNonresidentBranch (g : CanonGlobal) : Bool :=
  isNonresident g && TaxKernel.K.«entityKind».str g.raw == "branch"

def isNonresidentWithoutBranch (g : CanonGlobal) : Bool :=
  isNonresident g && TaxKernel.K.«entityKind».str g.raw != "branch"

def branchSector (g : CanonGlobal) (sector : String) : Bool :=
  let rawCompany := g.raw.getObjValD TaxKernel.K.«company».name
  TaxKernel.K.«sector».str rawCompany == sector ||
    (TaxKernel.K.«sector@list».arr rawCompany).any (fun value => value.getStr?.toOption == some sector)

def businessProfitsCharge (g : CanonGlobal) : Charge :=
  let company := g.company
  let branch := isNonresidentBranch g
  let centre := branch && branchSector g "regionalProcessingCentre"
  let regime := if branch then
    { cit with smallTurnover := -1, sched := Schedule.flat (if centre then 3000 else 2500) }
    else cit
  let statute := if branch then
    "Business Tax Act 2016 ss. 7, 9(2), 11, Schedule 1 (1) (d) Category " ++ (if centre then "F" else "E")
    else citStatute
  let foreignDividends := pos (TaxKernel.K.«foreignDividendsReceived».int (g.raw.getObjValD TaxKernel.K.«company».name))
  let domesticDividends := pos (company.dividendsReceived - foreignDividends)
  if domesticDividends == 0 then regime.citCharge company statute
  else regime.citCharge { company with exemptIncome := company.exemptIncome + domesticDividends }
    (statute ++ "; Business Tax Act 2016 s. 17(2)(a)")

def isPartnershipOrTrust (g : CanonGlobal) : Bool :=
  ["partnership", "trust"].contains (TaxKernel.K.«entityKind».str g.raw)

def families : List Family :=
  [{ name := "1200 corporate income tax and withholding", covers := [.cit],
     run := fun _ g _ => if g.entity != .company then [] else
       (if isPartnershipOrTrust g || isNonresidentWithoutBranch g || (isNonresidentBranch g && branchSector g "fishing") then [] else [businessProfitsCharge g])
       ++ withholdingCharges g.company }]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  (if !isNonresident g && !isPartnershipOrTrust g then ["Schedule 1 Categories C (resident company controlled by a non-resident associate, 25 %), D and F (Regional Processing Centre business, 30 %) are not distinguished: 20 %/25 % by turnover"] else [])
  ++ (if isNonresidentBranch g && branchSector g "fishing" then ["1200 Business profits tax: fishing branch agreement status under Business Tax Act 2016 s. 11(3)(b) not modelled (grade C)"] else [])
  ++ (if isPartnershipOrTrust g then ["1200 Business profits tax: partnership or trust under Business Tax Act 2016 Schedule 1 (1) (b)-(c) not modelled (grade C)"] else [])
  ++ (if isNonresidentWithoutBranch g && !isPartnershipOrTrust g then ["1200 Business profits tax: non-resident company without branch facts; applicable Business Tax Act 2016 Schedule 1 (1) category not determined (grade C)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cit.citTax { profit := 1000000, turnover := 10000000 } == 200000
#guard cit.citTax { profit := 1000000, turnover := 20000000 } == 250000
#guard wht.amount { kind := .interest, amount := 1000 } == 200
#guard servicesWht.amount { kind := .services, amount := 1000 } == 200

end NrGlobal.Corporate

-- B3 statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3, applied by B4; not the model's output)
-- provenance: statute (law/nr_bta2016_serv6.txt: "Category A: Resident company with annual gross revenue $0 - $15,000,000 20% Category B: Resident company with annual gross revenue above $15,000,000 25% Category C: Resident company control", quoted): 25 % of the profit; a company with profit 1,000,000 / 10,000,000 and turnover 15,000,001 (above the small-company limit) and no other item owes 250,000 / 2,500,000
#guard NrGlobal.Corporate.cit.citTax { profit := 1000000, turnover := 15000001 } == 250000
#guard NrGlobal.Corporate.cit.citTax { profit := 10000000, turnover := 15000001 } == 2500000
-- provenance: statute (law/nr_bta2016_serv6.txt: "Category A: Resident company with annual gross revenue $0 - $15,000,000 20% Category B: ... above $15,000,000 25%", quoted): small-company limit 15,000,000: turnover 14,999,999 and 15,000,000 pay 20 %, 15,000,001 pays 25 % (profit 1,000,000)
#guard NrGlobal.Corporate.cit.citTax { profit := 1000000, turnover := 14999999 } == 200000
#guard NrGlobal.Corporate.cit.citTax { profit := 1000000, turnover := 15000000 } == 200000
#guard NrGlobal.Corporate.cit.citTax { profit := 1000000, turnover := 15000001 } == 250000
-- B3 statute tests: end
