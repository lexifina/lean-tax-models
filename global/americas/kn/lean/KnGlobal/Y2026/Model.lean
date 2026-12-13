import KnGlobal.Place
import KnGlobal.Model
import KnGlobal.Y2026.PitLine
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# KN: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: y2026/research/kn.json. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/kn_cfg.json`.

| 2025 family | 2026 |
|---|---|
| all | unknown (C; 5121 fuel change B in research: builder_query) | |
-/

namespace KnGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 Corporation tax" =>
    .same "Complete list of 2026 measures (reviewer R9): the Budget Address 2026 (16.12.2025) changes no tax rate for 2026 (tax reform of VAT, corporate income tax, property tax and stamp du ...; Complete list of 2026 measures (reviewer R9): the Budget Address 2026 (16.12.2025) changes no tax rate for 2026 (tax reform of VAT, corporate income tax, property tax and stamp du ... (builder B12, B)"
  | "3000 Housing and Social Development Levy (employer 3 %)" =>
    .same "Complete list of 2026 measures (reviewer R9): the Budget Address 2026 (16.12.2025) changes no tax rate for 2026 (tax reform of VAT, corporate income tax, property tax and stamp duty only announced; (builder B12, B)"
  | "2200 Social Security employer" =>
    .same "Deloitte KN Highlights 2026 (updated January 2026): employer social security 5 % to XCD 6,500 a month, as modelled (employment injury 1 % and severance 1 % not modelled in 2025 either); Budget Address 2026 (R9): pension reform only announced. (builder B15, B)"
  | "1100 capital income and gains stacked on the 1.x model" =>
    .replace [KnGlobal.Y2026.capF26]
  | "Value Added Tax" =>
    .replace [{ KnGlobal.Consumption.vatF17 with run := fun a g p => (KnGlobal.Consumption.vatF17.run a g p).map fun ch => { ch with statute := ch.statute ++ "; 2026: standard rate 17 % all year (Budget Address 2026 para. 127 and no 2026 rate measure, reviewer R9, B); the 2025 reduction to 13 % ended 30.6.2025" } }]
  | _ => .unknown

/-- 2026 VAT measures read but not buildable: discounted-VAT days (dates and rate not read) and the VAT-free alternative-energy equipment from 20.4.2026. -/
def vatNotes26 (g : CanonGlobal) : List String :=
  if g.consumption.isEmpty then [] else
  ["VAT 2026: discounted-VAT days announced for 2026 (dates and rate not read) and alternative-energy equipment VAT-free from 20.4 to 31.12.2026 (good not separable) not applied: 17 % charged"]

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) pitEvidence26,
    families := familyYear,
    absent := [{ oecd := .salesTax, why := "Complete list of 2026 measures (reviewer R9): the Budget Address 2026 (16.12.2025) changes no tax rate for 2026 (tax reform of VAT, corporate income tax, property tax and stamp duty only announced; (builder B12)" }, { oecd := .wealth, why := "Complete list of 2026 measures (reviewer R9): the Budget Address 2026 (16.12.2025) changes no tax rate for 2026 (tax reform of VAT, corporate income tax, property tax and stamp duty only announced; (builder B12)" }] ++ [{ oecd := .estate, why := "4300: not levied in 2025 and 2026: Reviewer R21 (NEEDS25): not levied in 2025 and 2026: Deloitte Highlights 2025 (updated January 2025) and 2026 (updated January 2026) print the same text: \"There is no inheritance tax or estate tax.\" Grade B. (reviewer F1)" }],
    notes := ["KN 2026: kernel 2.10.0 dated model; family statuses in KnGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => KnGlobal.Y2026.vatNotes26 g }

/-- Social security contributions of a self-employed person (2 Dec 2026). Social Security Act Cap. 22.10 (Revised
Edition at 31 December 2017) s. 19 (5): «every person who, being over the age of sixteen years and under the age of
sixty-two years, is a self-employed person, shall be insured»; the self-employed persons regulations reg. 7 (3) (a):
the person shall «select one of the categories of weekly income (A) to (L) listed in Schedule 2»; Schedule 2 Part
One: weekly income $200 (A) to $1,200 (K) in steps of $100 and $1,350 (L), weekly contribution one tenth of it
($20 to $135); «Special» $100 for mobile sole traders. The category is taken as the highest listed weekly income
not above `selfEmployment` / 52 (at least category A), 52 contribution weeks; `adults[].knWeeklyIncomeCategory`
(100, 200 ... 1200, 1350) states the category selected instead. The Part Two minimum by profession ($400 class II,
$900 class III) is not applied. -/
def seCategory (weekly : Int) : Int :=
  if weekly ≥ 1350 then 1350 else max 200 (min 1200 (weekly / 100 * 100))

def seContribution (annual selected : Int) : Int :=
  let cat := if selected > 0 then (if selected ≥ 1350 then 1350 else max 100 (min 1200 (selected / 100 * 100))) else seCategory (pos annual / 52)
  divR .down (cat * 52 * 1000) BP

-- provenance: statute (SS self-employed regs Sch. 2 Part One: 80,000/52 = 1,538 -> L $135 x 52 = 7,020; 30,000/52 = 576 -> E $50 x 52 = 2,600; 5,000/52 = 96 -> A $20 x 52 = 1,040; selected $400 -> C $40 x 52 = 2,080)
#guard seContribution 80000 0 == 7020 ∧ seContribution 30000 0 == 2600 ∧ seContribution 5000 0 == 1040 ∧ seContribution 80000 400 == 2080

-- provenance: statute (SS self-employed regs Sch. 2 Part One: annual 70,200 / 52 = 1,350 -> L $135 x 52 = 7,020; 70,199 / 52 = 1,349.98 -> K $120 x 52 = 6,240; selected Special $100 -> $10 x 52 = 520; selected 1,349 -> K 6,240; selected 1,350 -> L 7,020)
#guard seContribution 70200 0 == 7020 && seContribution 70199 0 == 6240 && seContribution 0 100 == 520 && seContribution 0 1349 == 6240 && seContribution 0 1350 == 7020

def selfEmployedFamily26 : Family :=
  { name := "2300 Social Security (self-employed)", covers := [.sscSelf],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      let records := ((g.household.raw.getObjVal? TaxKernel.K.«adults».name).bind Lean.Json.getArr?).toOption.getD #[]
      g.household.adults.zipIdx.filterMap fun (a, i) =>
        if a.selfEmployment ≤ 0 || a.age ≤ 16 || a.age ≥ 62 then none else
        let sel := ((records[i]?.getD Lean.Json.null).getObjValAs? Int "knWeeklyIncomeCategory").toOption.getD 0
        some (charge .sscSelf "Social Security (self-employed)" a.selfEmployment pos (fun x => seContribution x sel)
          (event := s!"adult {i + 1}") (level := .social)
          (statute := "Social Security Act Cap. 22.10 s. 19 (5), self-employed persons regulations reg. 7 (3) (a) and Schedule 2 Part One: one tenth of the selected category of weekly income ($200 to $1,350), 52 weeks")) }

-- provenance: statute (SS Act s. 19(5): self-employed persons over sixteen and under sixty-two are insured: ages 16 and 62 nil, ages 17 and 61 at 80,000 -> L $135 x 52 = 7,020 each)
#guard ((selfEmployedFamily26.run [] { id := "h", household := { id := "h", adults := [{ age := 16, selfEmployment := 80000 }, { age := 17, selfEmployment := 80000 }, { age := 61, selfEmployment := 80000 }, { age := 62, selfEmployment := 80000 }] } } []).map (·.due)) == [7020, 7020]

/- Property tax on a residence (2 Dec 2026). Property Tax Act, 2006 (No. 13 of 2006; Inland Revenue Department,
sknird.com, read 2 Dec 2026): tax on the market value of land and of improvements, payable by the owner on the
valuation list; s. 7: «The sum of eighty thousand dollars shall be deducted in each year from the valuation of an
improvement that is a building ... [that] is a residential use property». Rates under s. 49 as the Department's
property tax page gives them: residential, St. Kitts building 0.002 and land 0.002; Nevis building 0.00156 and land
0.0075; its example: land 20,000 x 0.002 = 40, building (120,000 - 80,000) x 0.002 = 80. The land value is the
asset's `landValue`; the rest of the assessed (else market) value is the building. Without `landValue` the whole
value is taken as the building. An asset whose `region` is Nevis takes the Nevis rates; otherwise St. Kitts. The
stamp duty on a conveyance (Stamps Act Cap. 20.40, 10 %) is «to be paid by the vendor», so a buyer bears none. -/
/-- Property Tax Act, 2006 s. 7: deduction from a residential building's valuation (dollars). -/
def resBuildingDeduction : Int := 80000
/-- St. Kitts residential rate, land and building alike: 0.002 (per 1,000: 2). -/
def stKittsResPerMille : Int := 2
/-- Nevis residential land rate 0.0075 (per 100,000: 750). -/
def nevisResLandPer100k : Int := 750
/-- Nevis residential building rate 0.00156 (per 100,000: 156). -/
def nevisResBuildingPer100k : Int := 156

def knAssetJson (g : CanonGlobal) (i : Nat) : Lean.Json := (TaxKernel.K.«assets».arr g.raw).toList.getD i Lean.Json.null

def propertyTax26 : Family :=
  { name := "4100 Property tax (residential)", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      g.assets.zipIdx.filterMap fun (a, i) =>
        if a.kind != .home then none else
        let v := pos a.statutoryValue
        let land := min v (pos (TaxKernel.K.«landValue».int (knAssetJson g i)))
        let building := pos (v - land - resBuildingDeduction)
        let nevis := KnGlobal.KnPlace.ofText a.region == KnGlobal.KnPlace.nevis || KnGlobal.KnPlace.ofText a.region == KnGlobal.KnPlace.nevis
        let due := if nevis then divR .down (land * nevisResLandPer100k + building * nevisResBuildingPer100k) 100000 else divR .down ((land + building) * stKittsResPerMille) 1000
        if due ≤ 0 then none else
        some (flatCharge .propertyRecurrent "Property tax (residential land and building)" due (event := s!"asset {i + 1}") (base := v)
          (statute := "Property Tax Act, 2006 ss. 7, 49, 50: residential building above 80,000 dollars and land; St. Kitts 0.002 / 0.002, Nevis 0.00156 / 0.0075")) }

-- provenance: official-example (IRD property tax page: market value 140,000, land 20,000 x 0.002 = 40, building (120,000 - 80,000) x 0.002 = 80; total 120)
#guard ((propertyTax26.run [] { id := "h", household := { id := "h" }, raw := (Lean.Json.parse "{\"assets\":[{\"landValue\":20000}]}").toOption.getD Lean.Json.null, assets := [{ kind := .home, value := 140000 }] } []).map (·.due)) == [120]

-- provenance: statute (Property Tax Act 2006 s. 7 and IRD rates, Nevis residential: land 23,456 x 0.0075 = 175.92; building 187,654 - 23,456 - 80,000 = 84,198 x 0.00156 = 131.34888; total 307.26888 -> 307)
#guard ((propertyTax26.run [] { id := "h", household := { id := "h" }, raw := (Lean.Json.parse "{\"assets\":[{\"landValue\":23456}]}").toOption.getD Lean.Json.null, assets := [{ kind := .home, value := 187654, region := "Nevis" }] } []).map (·.due)) == [307]

/-- Stamp duty on a licence granted under the Aliens Land Holding Regulation Act. Stamps Act,
Cap. 20.40 (Revision Date 31 Dec 2020) ss. 97, 98(2) and Schedule (Substituted by Act 6 of 1980):
10 % of the value of the land or XCD 750 whichever is the greater, payable by the alien licensee
under Aliens Land Holding Regulation Act, Cap. 10.01 (Revision Date 31 Dec 2009) ss. 2, 4(1), 18.
Applies to real-estate purchases when `purchases[].knAlienLicenceRequired` is true (capturing alien
status and non-exemption under Cap. 10.01 s. 19 Schedules); absent/false leaves ordinary vendor-paid
stamp duty unchanged. -/
def knPurchaseJson (g : CanonGlobal) (i : Nat) : Lean.Json := (TaxKernel.K.«purchases».arr g.raw).toList.getD i Lean.Json.null

def knAlienLicenceDuty (v : Int) : Int :=
  if v ≤ 0 then 0 else max 750 (divR .down (10 * v) 100)

-- provenance: statute (Stamps Act Cap. 20.40 Schedule: 10 % of the value of the land or $750 whichever is the greater: 10 % x 500,000 = 50,000; 10 % x 5,000 = 500 < 750)
#guard knAlienLicenceDuty 500000 == 50000 ∧ knAlienLicenceDuty 5000 == 750 ∧ knAlienLicenceDuty 0 == 0

def alienLandLicence26 : Family :=
  { name := "4400 Alien landholding licence stamp duty", covers := [.transactions],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      g.purchases.zipIdx.filterMap fun (p, i) =>
        if !p.kind.isRealEstate then none else
        if !TaxKernel.K.«knAlienLicenceRequired».bool (knPurchaseJson g i) then none else
        let v := max (pos p.price) (pos p.assessed)
        let due := knAlienLicenceDuty v
        if due ≤ 0 then none else
        some (flatCharge .transactions "Alien landholding licence stamp duty" due
          (event := s!"purchase {i + 1}") (base := v)
          (statute := "Stamps Act Cap. 20.40 ss. 97, 98(2) and Schedule (Act 6 of 1980); Aliens Land Holding Regulation Act Cap. 10.01 ss. 2, 4(1), 18: 10 % of the value of the land or XCD 750 whichever is the greater")) }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((alienLandLicence26.run [] { id := "h", household := { id := "h" }, raw := (Lean.Json.parse "{\"purchases\":[{\"knAlienLicenceRequired\":true}]}").toOption.getD Lean.Json.null, purchases := [{ kind := .home, price := 500000 }] } []).map (·.due)) == [50000]

def model : GlobalModel :=
  { KnGlobal.model.forYear plan with
    families := (KnGlobal.model.forYear plan).families ++ [selfEmployedFamily26, propertyTax26, alienLandLicence26] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (KnGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

end KnGlobal.Y2026

namespace KnGlobal
open TaxKernel TaxKernel.Global

/-- KN with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem dated_base : dated.base = model := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard modelledYears dated.forYear == [2025, 2026]

end KnGlobal
