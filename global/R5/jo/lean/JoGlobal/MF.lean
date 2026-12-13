import JoGlobal.Model
import JoGlobal.Y2026.Model
import JoGlobal.HouseholdConcepts
import TaxKernel.Global2
import JoGlobal.InterestPayer
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# JO: statutory corrections to the household and company lines (cover/MF, cover/MF6), 2025 and the 2026 key

JO: domestic incomes[] interest/rent records are added to the household aggregates used by native PIT. Explicitly foreign records require a separate qualifying net-income class; they are uncomputed and listed in unsupported rather than assigned domestic aggregate treatment.

Jordan owner ownjo: domestic incomes[] pension records are assigned to each stated adult and passed through the year's existing pension exemption and PIT calculation. The additional 1100 charge is the native PIT plus national-contribution difference; the legacy pit JSON remains the aggregate-only calculation, as in the MF family convention. The monthly pension exemption is not multiplied per record: all records and an existing adult pension share one allowance. Foreign pension, non-resident recipients, invalid person indices and refund records are not extended by this rule. Annual inputs use the existing twelve-month aggregation convention; nonuniform or partial-year pension payments are not certified.
Income Tax Law34/2014 amended38/2018 arts3(a),3(a)(15),4(a)(14): "أول (2500) دينار من اجمالي الراتب التقاعدي الشهري بما فيه المعلولية". Both2025/2026 native PIT share this continuing provision; arts9/11 personal relief, annual marginal bands, dinar rounding and national contribution are applied by each year's own PIT. Held official Arabic page1 https://istd.gov.jo/AR/List/قانون_ضريبة_الدخل, captured2026-11-20, footer2026-11-16, SHA256087138529bea8edacb2d02ab109f2477a4d7129717be57c748d03e685f92eac4. Owner generator input: owners/JO/generator/MF6/work/cfg/jo.json; wrapper jobs/ownjo/generate_pension.py uses the unmodified shared MF6 generator in check-only mode.

Jordan owner ownjo foreign-record source policy, both2025/2026: IncomeTaxLaw34/2014 amended38/2018 arts3(c)(1)-(3),4(f),6(a). الدخل الصافي الذي يتحقق للشخص المقيم من أي مصدر خارج المملكة شريطة ان يكون قد نشأ عن اموال او ودائع من المملكة.
Officialsource https://istd.gov.jo/AR/List/قانون_ضريبة_الدخل;heldcapture2026-11-20/footer2026-11-16,SHA087138529bea8edacb2d02ab109f2477a4d7129717be57c748d03e685f92eac4. Source foreign=true is an existing fact,not an election. Origin/netbasis/branch/auditedstatement and treaty/NCrelief facts are not complete,so no foreign tax computed and no exemption asserted. Domesticrecords and aggregate-only inputs retain existingconventions; pension incrementalcalculation uses the same domesticinterest/rent subset. SharedMF6generator unchanged;owned source-policy generator reproduces thisinput.

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace JoGlobal.MF
open TaxKernel TaxKernel.Global Lean

def pct (bp x : Int) : Int := divR .down (bp * x) BP

/-- An adult's wages raised by `d` (the year's own PIT then taxes the amount at its scale). -/
def addWages (c : HouseholdLine) (i : Nat) (d : Int) : HouseholdLine :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with wages := a.wages + d } else a),
           raw := let as := TaxKernel.K.«adults».arr c.raw
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«wages».name (toJson (TaxKernel.K.«wages».int a + d)))) else c.raw }

/-- An adult's self-employment income raised by `d` (for models whose PIT taxes it at the scale). -/
def addSE (c : HouseholdLine) (i : Nat) (d : Int) : HouseholdLine :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with selfEmployment := a.selfEmployment + d } else a),
           raw := let as := TaxKernel.K.«adults».arr c.raw
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«selfEmployment».name (toJson (TaxKernel.K.«selfEmployment».int a + d)))) else c.raw }

/-- Income tax (the 1100 charges of the year's PIT line) with `prev ++ adds` added to the adults' wages, less with
`prev` alone: the amounts taxed at the scale on top of the income already there. -/
def stackedFrom (m : GlobalModel) (args : List String) (g : CanonGlobal) (fld : String) (prev adds : List (Nat × Int)) : Int :=
  if adds.all (·.2 == 0) then 0 else
  let add := fun (c : HouseholdLine) (p : Nat × Int) => if fld == "selfEmployment" then addSE c p.1 p.2 else addWages c p.1 p.2
  let c0 := prev.foldl add (m.route g)
  jsonIncomeTax (m.pit args (adds.foldl add c0)) - jsonIncomeTax (m.pit args c0)

/-- A household total split between the adults as the kernel splits investment income (half each for a couple). -/
def split (g : CanonGlobal) (x : Int) : List (Nat × Int) :=
  if 2 ≤ g.household.adults.length then [(0, half1 (pos x)), (1, half2 (pos x))] else [(0, pos x)]

/-- Each adult's self-employment income. -/
def seOf (g : CanonGlobal) : List (Nat × Int) := g.household.adults.zipIdx.map fun (a, i) => (i, pos a.selfEmployment)

/-- Who pays a household aggregate (`incomePayers.<k>.payer`: bank, company, government, fund, individual, other;
"" when not given). -/
def payerOf (g : CanonGlobal) (k : String) : String :=
  match g.raw.getObjVal? TaxKernel.K.«incomePayers».name with
  | .ok o => (match o.getObjVal? k with
      | .ok f => (match f.getObjVal? TaxKernel.K.«payer».name with | .ok (.str s) => s | _ => "")
      | _ => "")
  | _ => ""

/-- The aggregate is paid by someone other than a bank or the government (a company, an individual, a fund). -/
def otherPayer (g : CanonGlobal) (k : String) : Bool :=
  let p := payerOf g k
  p == "company" || p == "individual" || p == "fund" || p == "other"

/-- The year's own family of that name run on a household aggregate as one more `incomes` record of the kind: the
charges of that record (rates, bands and dates as the family applies them), booked under `event`. -/
def viaRecord (m : GlobalModel) (args : List String) (g : CanonGlobal) (name : String) (k : IncomeKind) (x : Int)
    (event : String) : List Charge :=
  if x ≤ 0 then [] else
  match m.families.find? (·.name == name) with
  | none => []
  | some f =>
    let n := g.incomes.length
    let g' : CanonGlobal := { g with incomes := g.incomes ++ [{ kind := k, amount := x }] }
    -- L057 (reviewer D10): the record's charges by the index the making rule tags (`Charge.record`), not by the event text
    ((f.run args g' []).filter (fun c => c.record == some n)).map fun c => { c with event := event, record := none }

set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let h := g.household
  (if (m.year == 2025 || m.year == 2026) then (let recs := g.incomes.filter fun r => r.kind == .pension && !r.foreign && r.amount > 0 && r.person < h.adults.length
    if recs.isEmpty || !((h.bool? "resident").getD true) then [] else
    let c0 := JoGlobal.InterestPayer.route g (m.route g)
    let c1 := { c0 with adults := c0.adults.zipIdx.map fun (a, i) =>
      { a with pension := a.pension + isum ((recs.filter (·.person == i)).map (·.amount)) } }
    let d := jsonIncomeTax (m.pit args c1) - jsonIncomeTax (m.pit args c0)
    if d == 0 then [] else
    [flatCharge .pit "ضريبة الدخل والمساهمة الوطنية على الدخل التقاعدي" d
      (event := "domestic pension income records")
      (statute := "Income Tax Law34/2014 amended38/2018 arts3(a),3(a)(15),4(a)(14),9(a),11(a),(e),(f): domestic pension records assigned to the stated adult; first JOD2500/month of gross pension including disability exempt; native year PIT and national contribution on remainder (2025/2026)") (base := isum (recs.map (·.amount)))]) else [])

set_option linter.unusedVariables false in
def coCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else []

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", covers := [],
     run := fun args g _ => charges m args g ++ coCharges m args g }

/-- MF4: `incomes[]` records of the kinds no family of this model reads (interest, rent) are the household's
aggregates for the income tax (the composer lands such income as aggregates for this model; a line given records directly
was taxed 0 on them). -/
def foldRecords (ks : List IncomeKind) (g : CanonGlobal) (c : HouseholdLine) : HouseholdLine :=
  let s (k : IncomeKind) : Int := if ks.contains k then isum ((g.incomes.filter (fun r => r.kind == k && !r.foreign)).map (·.amount)) else 0
  let i := s .interest
  let d := s .dividend
  let r := s .rent
  if i == 0 && d == 0 && r == 0 then c else
  { c with interest := c.interest + i, dividends := c.dividends + d, rentalIncome := c.rentalIncome + r,
           raw := ((c.raw.setObjVal! TaxKernel.K.«interest».name (toJson (c.interest + i))).setObjVal! TaxKernel.K.«dividends».name
             (toJson (c.dividends + d))).setObjVal! TaxKernel.K.«rentalIncome».name (toJson (c.rentalIncome + r)) }

def foreignRecordNotes (g : CanonGlobal) : List String :=
  if g.companyOnly || !(g.incomes.any fun r =>
      (r.kind == .interest || r.kind == .rent) && r.foreign && r.amount != 0) then [] else
  ["Foreign-source interest/rent income records: Income Tax Law34/2014 arts3(c)(1)-(3),4(f),6(a) requires qualifying origin and net-income facts; tax on these records not computed (2025/2026)."]

def withMF (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families ++ [family m],
    route := (fun g => JoGlobal.InterestPayer.route g (m.route g)),
    unsupported := (fun args g => m.unsupported args g ++ foreignRecordNotes g ++ JoGlobal.InterestPayer.notes g) }

-- base: JoGlobal.dated
def before : DatedModel := JoGlobal.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end JoGlobal.MF
