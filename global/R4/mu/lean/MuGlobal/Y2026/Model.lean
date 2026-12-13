import MuGlobal.Model
import MuGlobal.Y2026.Fsc
import MuGlobal.Y2026.PitLine
import MuGlobal.Y2026.Customs

/-!
# Mauritius: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/mu.json` (Finance (Miscellaneous Provisions) Act 2026); key 2026 = income year 2026-27. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/mu_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | changed: income year 2026-27 First Schedule 0/10/20/35 %, no individual FSC (copy MuTax26, build/b3/mu_patch26.py) | `Y2026.PitLine` |
| VAT, CSG employer | unchanged (B) |
| every other family | unknown |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).
-/

namespace MuGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def y26StaticRaw (j : Lean.Json) : Lean.Json :=
  match Lean.Json.parse ((j.compress.replace "\"year\":2026" "\"year\":2025").replace "\"date\":\"2026-" "\"date\":\"2025-") with
  | .ok r => r
  | .error _ => j

def y26StaticInput (g : CanonGlobal) : CanonGlobal :=
  { g with year := 2025, raw := y26StaticRaw g.raw, household := { g.household with year := 2025, raw := y26StaticRaw g.household.raw } }

def familyYear (n : String) : FamilyYear :=
  match n with
  | "5121 excise duty (Excise Act 1994, First Schedule)" =>
    .same "Excise Act First Schedule Part I rates unchanged for beer, spirits, cigarettes, gas oil and Mogas (Rs 9.87 since 14.12.2024); Finance Act 2026 (Act 14 of 2026) Fourth Schedule adds plastic bottles 3923.30.10 Rs 2 a unit from 1.10.2026, not modelled (container not an input), listed. (Reviewer R13, A; builder X3)"
  | "5111 Value Added Tax" =>
    .same "FA 2026 s. 25 amends the VAT Act (procedures, schedule items) with no rate amendment: 15 % (B; schedule items not compared)"
  | "2200 Contribution Sociale Généralisée (employer)" =>
    .same "FA 2026 s. 18 only inserts s. 30AA in the Social Contribution and Social Benefits Act 2021: CSG rates untouched (B)"
  | "5123 customs import duties" => .replace [MuGlobal.Y2026.customs26]
  | "2200 National Savings Fund, employer contribution" =>
    .replace [MuGlobal.nsfWithCap 29710 "2026-27 (1 July 2026 - 30 June 2027): MRA NPF/NSF Contributions and Monthly PAYE/CSG/NSF Return tables (R4/mu/law/mra_contributions.html, mra_monthly_paye_csg_nsf_return.html) 'as from 01 July 2026 ... Monthly 29,710' (annual cap 12 × Rs 29,710 = Rs 356,520)"]
  | "3000 Training levy (Human Resource Development Act, 1,5 % of the basic wage)" =>
    .same "MRA consolidated HRD Act 2003 (fetched 23.11.2026), last amended by Act 12 of 2023: s. 18 and First Schedule 1.5 % unchanged; FA 2025 and FA 2026 (arrangements of sections read) do not amend the HRD Act. (Reviewer R13; builder B12, B)"
  | "2200 Portable Retirement Gratuity Fund, employer contribution (4,5 % of monthly remuneration; workers above Rs 200 000 a month not covered)" =>
    .same "Workers Rights (PRGF) Regulations 2020 GN 39 of 2020 (MRA text, fetched 23.11.2026): employer contribution 4.5 % of monthly remuneration; MRA consolidated Workers Rights Act to Act 13 of 2026 and FA 2026 (does not amend the WRA): no change to ss. 87, 90, 94. (Reviewer R13; builder B12, B)"
  | "4400 Registration duty on the transfer of immovable property (5 %)" =>
    .same "Finance Act 2026 (Act 14 of 2026, read in full for these Acts) s. 16 amends the Registration Duty Act ss. 2B, 3(1G) (repealed), 27 (Rs 125,000 -> 150,000 and Rs 250,000 -> 300,000 thresholds, agricultural land excluded), First Schedule Part I para K repealed (non-citizen schemes, outside the 202 ... (Reviewer R13; builder B12, A)"
  | "4400 stamp duty on the transfer of property (Stamp Duty Act 1990)" => .same "MRA consolidated Stamp Duty Act 1990: Schedule last amended by Act 10 of 2017; the Finance Act 2026 (Act 14 of 2026) does not amend it (reviewer R13, B) (kernel maintainer K2b)"
  | "1200 income tax (companies)" =>
    .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ (if ch.tax.startsWith "Tax deduction at source" then "; 2026: Finance Act 2026 s. 7 (o), (p), (y) from 13.8.2026: two new TDS items (Sixth Schedule items 15 and 16: ICT services 1 %, social-media advertising 5 %), not payment kinds of the model and listed; the modelled items (interest, royalties, services) not amended (research mu 3, reviewer R13, A; builder B16)" else "; 2026: Finance Act 2026 (Act 14 of 2026, read in full) s. 7 (v) replaces only ITA First Schedule Part I (individuals); Part IV (companies, 15 %) not amended, as the ITA consolidation up to FA 2026 shows (research mu 2, reviewer R13, A); the CCR levy changes (s. 161A (76)) are not modelled in either year (builder B16)") } })
  | "1200 Fair share contribution on companies (5 % of chargeable income where supplies and chargeable income exceed Rs 24 million)" =>
    .replace MuGlobal.Y2026.Fsc.families
  | "4400 Land transfer tax on the transfer of immovable property (5 %, paid by the transferor)" => .rework (fun f =>
      { f with run := fun a g p => (f.run a (y26StaticInput g) p).map fun ch =>
          { ch with statute := ch.statute ++ "; carried forward, 2026 unverified; excluded2025 family retained with2025 calendar input" } })
  | _ => .unknown

/-- Plastic bottles (Excise Act s. 3AA, First Schedule 3923.30.10, FA 2026 Fourth Schedule): Rs 2 a unit from 1.10.2026; the container is not an input. -/
def bottleNote26 (g : CanonGlobal) : List String :=
  if g.consumption.any (fun c => c.good == .nonAlcoholic) then ["Excise Act s. 3AA and First Schedule 3923.30.10 (FA 2026): Rs 2 per plastic bottle containing goods from 1.10.2026 not computed (the container is not an input)"] else []

/-- 2026-11-30: Social Contribution and Social Benefits Act 2021 s. 3 (1) (every participant pays monthly), s. 2
("participant" includes "(viii) a self-employed"), s. 4 (1) (d): net income of a month "not exceeding the amount specified
in Part IV of the First Schedule" (10,000 rupees): "an amount of 150 rupees"; (e): above it up to Part II (50,000):
"1.5 per cent of 90 per cent of that net income" or 150 rupees, whichever is higher; (f): above 50,000: "3 per cent of
90 per cent of that net income"; (g): an employee who is also self-employed pays both; s. 4 (3) (b): the month's net
income. Finance Act 2026 s. 18 changes none of these. An adult's positive annual `selfEmployment` is taken as even over
twelve months (2300). -/
def csgSelfMonthly (m : Int) : Int :=
  if m ≤ 10000 then 150 else if m ≤ 50000 then max 150 (divR .down (135 * m) BP) else divR .down (270 * m) BP

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard csgSelfMonthly 1000 = 150 && csgSelfMonthly 10000 = 150 && csgSelfMonthly 20000 = 270 && csgSelfMonthly 100000 = 2700

def csgSelf26 : Family :=
  { name := "2300 Social contribution of the self-employed (SCSBA 2021 s. 4 (1) (d)-(f))", covers := [.sscSelf],
    run := fun _ g _ => if g.entity == .company then [] else
      -- s. 4 (1) (d): a month's net income « not exceeding » 10,000 rupees (a loss included) still owes 150 rupees
      (g.household.adults.zipIdx.filter fun (a, _) => a.selfEmployment != 0).map fun (a, i) =>
        flatCharge .sscSelf "Contribution Sociale Généralisée (self-employed)" (12 * csgSelfMonthly (divR .down a.selfEmployment 12))
          (event := s!"adult {i + 1}") (base := a.selfEmployment)
          (statute := "SCSBA 2021 ss. 2, 3 (1), 4 (1) (d)-(g), (3) (b), First Schedule Parts II (50,000) and IV (10,000): 150 rupees a month to 10,000; 1.5 % of 90 % (at least 150) to 50,000; 3 % of 90 % above; monthly net income = annual selfEmployment / 12") }

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => (MuGlobal.Y2026.k26.computeWith args c).toJson) MuGlobal.Y2026.evidence,
    families := familyYear,
    extra := [csgSelf26],
    absent := [],
    notes := ["Mauritius 2026: kernel 2.10.0 dated model; family statuses in MuGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => MuGlobal.RealProperty.notes g ++ MuGlobal.Y2026.customsUnsupported26 g ++ (MuGlobal.Y2026.Fsc.tdsNotes26 g) ++ MuGlobal.Y2026.bottleNote26 g ++ MuGlobal.consumptionNotes g }

/-- General rate on a home in a municipal rating area (2 Dec 2026). Local Government Act 2011 (Act 36 of 2011,
consolidated text, govmu.org, read 2 Dec 2026) s. 95 (1) (a): «an annual local rate may be levied on the owner of
any immovable property situate in the rating area of a Municipal City Council or Municipal Town Council»; s. 95 (3):
a percentage of the cadastral value prescribed by the Council; s. 95 (6): «where the cadastral value of an immovable
property is not determined, a general rate in respect of that immovable property shall, on the basis of its net
annual value ascertained by the Valuation Department, be levied»; s. 105D (1): the general rate based on the net
annual value of s. 105B is payable for the financial year 2016-2017 and each later year until the cadastral value
comes into force. The percentage is each municipal council's, by regulations: it is read from
`localRates.propertyTax` (percent of the net annual value; on the line, in the household or on the asset) and applied
to the asset's `annualValue`. No council's 2026 percentage was read on an official host, so there is no default:
without the rate, or without the annual value, nothing is booked and the line is listed. A home outside the
municipal rating areas (a district council area) bears no rate: give the rate 0. The Tenth Schedule exemptions are
not applied. -/
def generalRate : LocalTax :=
  { key := "propertyTax", name := "General rate (municipal council)", base := .annualValue [.home, .realEstate],
    unit := .percent,
    statute := "Local Government Act 2011 ss. 95 (1), 95 (6), 105B, 105D (general rate on the net annual value, percentage set by the municipal council)" }

def generalRate26 : Family := generalRate.family

def model : GlobalModel :=
  { MuGlobal.model.forYear plan with
    families := (MuGlobal.model.forYear plan).families ++ [generalRate26],
    unsupported := fun args g => (MuGlobal.model.forYear plan).unsupported args g ++ generalRate.unknown g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (MuGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["1200 income tax (companies)", "4400 Land transfer tax on the transfer of immovable property (5 %, paid by the transferor)"].all fun n => (MuGlobal.model.families.filter (·.name == n)).length == 1
end MuGlobal.Y2026

namespace MuGlobal
open TaxKernel TaxKernel.Global

/-- Mauritius with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end MuGlobal
