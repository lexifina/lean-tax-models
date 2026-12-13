import BaGlobal.Model
import BaGlobal.Y2026.Model
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# BA: statutory corrections to the household and company lines (cover/MF, cover/MF6), 2025 and the 2026 key

BA: `incomes[]` records of the kinds no family of this model reads (rent) are added to the household's aggregates the income tax sees (MF6; BS9 item 9, MF4's records scan): the composer lands such income as aggregates for this model, and the same amount given as a record was taxed 0. No other correction.

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace BaGlobal.MF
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

/-- Zakon o doprinosima FBiH član 8 (2): the base of an entrepreneur is the average wage of član 6a times a coefficient
(0,65 for a craft on business books), published each year: "1.376,00 KM - za samostalnu djelatnost obrta i srodne
djelatnosti" for 2025 (SN FBiH 1/25) and "1.602,00 KM" for 2026 (SN FBiH 100/25) a month, due whatever the result of the
year (član 9 (1): "Obaveza doprinosa vezana je uz period proveden u osiguranju"). Član 10b: 23 % + 16,5 % + 2 % until
30 June 2025, "19,50% ... 14,50% ... 2,00%" from 1 July 2025 (SN FBiH 33/25 čl. 5, 7). An adult with `selfEmployment`
(profit or loss), no pay and no pension is taken as insured on that activity all year, as a craft on books; free
professions (2 329 / 2 710 KM), traders and farmers (614 / 715 KM), lump-sum trades and a craft beside a job or a
pension have other bases or none and are not read. -/
def seContribs (m : GlobalModel) (g : CanonGlobal) : List Charge :=
  if !(m.year == 2025 || m.year == 2026) then [] else
  let due : Int := if m.year == 2026 then divR .halfUp (12 * 1602 * 3600) BP
    else divR .halfUp (6 * 1376 * 4150 + 6 * 1376 * 3600) BP
  g.household.adults.zipIdx.filterMap fun (a, i) =>
    if a.selfEmployment != 0 && a.wages == 0 && a.pension == 0 then
      some (flatCharge .sscSelf "Doprinosi poduzetnika (obrt, poslovne knjige; FBiH)" due (event := s!"adult {i + 1}") (level := .social)
        (statute := "Zakon o doprinosima FBiH čl. 8 (2), 9 (1), 10b (SN FBiH 33/25 from 1.7.2025); Osnovice za obračun doprinosa određenih obveznika: 1 376 KM (2025, SN 1/25), 1 602 KM (2026, SN 100/25) a month")
        (base := if m.year == 2026 then 12 * 1602 else 12 * 1376))
    else none

/- 2026: base 1.602,00 KM a month (Osnovice SN FBiH 100/25, « 1.602,00 KM - za samostalnu djelatnost obrta »), rates
   19,50 + 14,50 + 2,00 = 36 % (čl. 10b, SN 33/25): 12 x 1 602 x 36 % = 6 920,64 -> 6 921. -/
-- provenance: statute (Zakon o doprinosima FBiH čl. 10b « 19,50% ... 14,50% ... 2,00% »; Osnovice 2026 « 1.602,00 KM »)
#guard (seContribs BaGlobal.Y2026.model { id := "h", household := { id := "h", adults := [{ selfEmployment := 20000 }] } }).map (·.due) == [6921]

set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let h := g.household
  seContribs m g

set_option linter.unusedVariables false in
def coCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else []

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", covers := [.sscSelf],  -- L033 (reviewer D3): it books the FBiH entrepreneurs' contributions (2300)
     run := fun args g _ => charges m args g ++ coCharges m args g }

/-- MF4: `incomes[]` records of the kinds no family of this model reads (rent) are the household's
aggregates for the income tax (the composer lands such income as aggregates for this model; a line given records directly
was taxed 0 on them). -/
def foldRecords (ks : List IncomeKind) (g : CanonGlobal) (c : HouseholdLine) : HouseholdLine :=
  let s (k : IncomeKind) : Int := if ks.contains k then isum ((g.incomes.filter (·.kind == k)).map (·.amount)) else 0
  let i := s .interest
  let d := s .dividend
  let r := s .rent
  if i == 0 && d == 0 && r == 0 then c else
  { c with interest := c.interest + i, dividends := c.dividends + d, rentalIncome := c.rentalIncome + r,
           raw := ((c.raw.setObjVal! TaxKernel.K.«interest».name (toJson (c.interest + i))).setObjVal! TaxKernel.K.«dividends».name
             (toJson (c.dividends + d))).setObjVal! TaxKernel.K.«rentalIncome».name (toJson (c.rentalIncome + r)) }

def withMF (m : GlobalModel) : GlobalModel :=
  { m with families := m.families ++ [family m], route := fun g => foldRecords [.rent] g (m.route g) }

-- base: BaGlobal.dated
def before : DatedModel := BaGlobal.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end BaGlobal.MF
