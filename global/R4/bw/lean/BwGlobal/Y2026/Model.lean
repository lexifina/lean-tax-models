import BwGlobal.Model
import BwGlobal.Y2026.Capital
import BwGlobal.Y2026.Corporate
import BwGlobal.Y2026.Ctt
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Botswana: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/bw.json` (Income Tax Act, 2026; Value Added Tax Act, 2026). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/bw_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | unchanged (ITA 2026 Sched. 1 paras 1-2) |
| 5111 VAT | unchanged (14 %) |
| 1100 dividend WHT | 10 % in both years, under Act 6/2021 s. 4(b) and Act 13/2026 Schedule 1 | `Y2026.Capital` |
| 1200 company tax | changed: 22 % kept for calendar-2026 accounts (ss. 45 (7), 144 (a)); non-resident dividend WHT 10 % from 2026-07-01 | `Y2026.Corporate` |
| transfer duty, customs | unknown |
| 4300 capital transfer tax | gifts received charged from 2026/27 (Cap. 53:02 ss. 3, 4, 7, First Schedule; | `Y2026.Ctt` |
-/

namespace BwGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 Value Added Tax" =>
    .same "Value Added Tax Act, 2026 (No. 15 of 2026, Extraordinary Gazette 1 July 2026) replaces the VAT Act and keeps the standard rate 14 %"
  | "1100 Withholding tax on dividends received by residents (10 %, final)" => .replace BwGlobal.Y2026.capitalFamilies26
  | "1200 Company tax" => .replace BwGlobal.Y2026.corporateFamilies26
  | "5123 customs import duties" =>
    .same "WTO IDB applied tariff notified for 2026 (HS 2022, member C072) read with research_m/idb5.py --year 2026 (cache customs/cache/idb/C072_2026, 112 requests) for the 22 HS6 of customs/packs/bw.json and compared row by row with the 2025 notification the model uses (research_r/cmp_all_r6.py C072): 89 ... (Reviewer R6; builder B7, B)"
  | "4400 Transfer duty on acquisitions of immovable property by citizens (5 % of the value above P1 500 000)" =>
    .same "PwC Botswana individual other taxes (Last reviewed 9.1.2026): transfer duty payable by the purchaser, Botswana citizens 5 % of the property value with the first BWP 1.5 million exempt (as modelled; Transfer Duty (Amendment) Act 2023). (Reviewer R13; builder B13, B)"
  | _ => .unknown

/-- Income Tax Act, 2026 (Act 13 of 2026, commencement 1.7.2026) Schedule 1 Part I para 1, "Non-resident
Individuals": "0 – 84,000 5 per cent of every Pula; 84,001 – 120,000 4, 200 + 12.5 per cent of excess over P84, 000;
120,001 – 156,000 8, 700 + 18.75 per cent of excess over P120, 000; 156,001 – 400,000 15, 450 + 25 per cent of excess
over P156, 000; 400,001 and above 76, 450 + 27.5 per cent of excess over P400, 000". The resident table starts with
"0 – 48,000 0 per cent". An adult with `resident = false` is taxed on the same taxable income at this table. -/
def schedNR : Schedule :=
  Schedule.ofList [(0, 500), (84000, 1250), (120000, 1875), (156000, 2500), (400000, 2750)]

-- provenance: property (well-formedness of the parameter record)
theorem schedNR_valid : TaxKernel.Schedule.wf schedNR = true := by decide

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard schedNR.tax Rule.unitDown 84000 = 4200 ∧ schedNR.tax Rule.unitDown 120000 = 8700
#guard schedNR.tax Rule.unitDown 156000 = 15450 ∧ schedNR.tax Rule.unitDown 400000 = 76450

def adultNonResident (j : Lean.Json) : Bool :=
  match j.getObjVal? TaxKernel.K.«resident».name with | .ok (.bool false) => true | _ => false

/-- The 1.x PIT (`BwTax.out`, unchanged for residents), with a non-resident adult's tax at `schedNR`. -/
def pit26 (c : HouseholdLine) : Out :=
  let o := BwTax.out c
  let js := TaxKernel.K.«adults».arr c.raw
  let nr (i : Nat) : Bool := match js[i]? with | some j => adultNonResident j | none => false
  if !((List.range c.adults.length).any nr) then o else
  let n : Int := c.adults.length
  let share (x : Int) (i : Nat) : Int := if n = 1 then x else if i = 0 then half1 x else half2 x
  let it := sumInts ((c.adults.zip (List.range c.adults.length)).map fun (a, i) =>
    let ti := BwTax.personTI (BwTax.ordinaryGross a.wages a.selfEmployment a.pension (share c.rentalIncome i))
      (share c.pensionContributions i)
    if nr i then schedNR.tax Rule.unitDown (pos ti) else BwTax.personTax ti)
  let d := o.detail.map (fun kv => if kv.1 == "taxBeforeCredits" then (kv.1, Lean.toJson it) else kv)
  let u := o.unsupported ++ ["non-resident individual: Income Tax Act 2026 Sched. 1 Part I para 1 non-resident table"]
  { o with incomeTax := it, detail := d, unsupported := u }

def rawNR : Lean.Json := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("resident", Lean.Json.bool false)]])]
def hNR : HouseholdLine := { id := "n", adults := [{ age := 40, wages := 120000 }], raw := rawNR }
def hR : HouseholdLine := { id := "r", adults := [{ age := 40, wages := 120000 }] }
-- 120 000: resident 1 800 + 12.5 % x 36 000 = 6 300; non-resident 8 700
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (pit26 hR).incomeTax = 6300 ∧ (pit26 hNR).incomeTax = 8700

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => (pit26 c).toJson) "Income Tax Act, 2026 Sched. 1 para 1 (resident individuals 0 to 48 000; 5 / 12.5 / 18.75 / 25 % ; 27.5 % above 400 000; non-resident individuals 5 % from the first pula to 84 000, then as residents plus 2 400) and para 2 equal the 1.x sched and gainSched",
    families := familyYear,
    extra := [ctt26],
    absent := [{ oecd := .sscEmployer, why := "PwC Botswana individual and corporate other taxes (Last reviewed 9.1.2026): there are no social security taxes or contributions in Botswana (not levied in 2026, as in 2025). (builder B13)" }],
    notes := ["Botswana 2026: kernel 2.10.0 dated model; family statuses in BwGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => cttNotes g }

/-- Council rates on a home (2 Dec 2026). Local Government (Valuation and Rating) Regulations, 2019 (S.I. No. 54 of
2019, made under ss. 39 and 92 of the Local Government Act, Cap. 40:01; read 2 Dec 2026 through OCR of the
published instrument): reg. 12 (1) «a Council may, not more than once in every financial year, assess, raise and
levy a rate upon all different categories of rateable property within the Council area»; reg. 2: the valuation roll
states for each property «the net annual value set by the assessor and the rateable value»; reg. 12 (4): the
Minister may direct a lower rate or none for a class of property. The rate is each Council's and the rate of the
Gaborone City Council in force was not found on an official host, so it is an input without a default:
`localRates.propertyTax` (percent of the rateable value; on the line, in the household or on the asset), applied to
the asset's assessed value (the valuation roll), else its market value. Without the rate nothing is booked and the
line is listed. The body of Part VIII of the Act (non-rateable property) was not read. -/
def councilRates : LocalTax :=
  { key := "propertyTax", name := "Council rates", base := .assets [.home, .realEstate, .land],
    unit := .percent,
    statute := "Local Government (Valuation and Rating) Regulations, 2019 (S.I. 54 of 2019) reg. 12 (1): rate levied by the Council on rateable property" }

def councilRates26 : Family := councilRates.family

def model : GlobalModel :=
  { BwGlobal.model.forYear plan with
    families := (BwGlobal.model.forYear plan).families ++ [councilRates26],
    unsupported := fun args g => (BwGlobal.model.forYear plan).unsupported args g ++ councilRates.unknown g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (BwGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (L057 reviewer D12: on the base and year models, picking a family by its typed id (`isFamily`) selects exactly the families its name did)
#guard BwGlobal.model.families.all fun f => (f.name == BwGlobal.vat.name) == f.isFamily BwGlobal.vat
#guard model.families.all fun f => (f.name == BwGlobal.vat.name) == f.isFamily BwGlobal.vat
#guard BwGlobal.vat.id.isSome
end BwGlobal.Y2026

namespace BwGlobal
open TaxKernel TaxKernel.Global

/-- Botswana with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end BwGlobal
