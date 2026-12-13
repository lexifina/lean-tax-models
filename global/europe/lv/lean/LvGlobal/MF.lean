import LvGlobal.Model
import LvGlobal.CxxConcepts
import LvGlobal.Y2026.Model
import LvGlobal.HouseholdConcepts
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# LV: statutory corrections to the household and company lines (cover/MF, cover/MF6), 2025 and the 2026 key

LV: `incomes[]` records of the kinds no family of this model reads (interest, rent) are added to the household's aggregates the income tax sees (MF6; BS9 item 9, MF4's records scan): the composer lands such income as aggregates for this model, and the same amount given as a record was taxed 0. No other correction.

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace LvGlobal.MF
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

/-- Likums "Par iedzīvotāju ienākuma nodokli" 9. panta 1. daļas 35. punkta "b" apakšpunkts (likumi.lv, redakcija
1.7.2025; the same words for 2025 and 2026): gifts from natural persons other than the spouse and relatives to the third
degree are exempt only "līdz 1425 euro taksācijas gada laikā"; the part above is income at the rates of 15. panta 2. daļa.
The 2026 model reads it in its PIT line (`LvGlobal.Y2026.withGifts`); for the 2025 key, whose 1.x PIT line does not, the
tax is booked here: the PIT of the 1.x copy (`copyLine`, for 2025 the same figures as the 1.x line) with the taxable
gifts less without them. -/
def gifts2025 (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if m.year != 2025 || g.entity == .company || g.transfers.isEmpty then [] else
  let c := m.route g
  let c' := LvGlobal.Y2026.withGifts g c
  let due := jsonIncomeTax (LvGlobal.Y2026.copyLine args c'.raw) - jsonIncomeTax (LvGlobal.Y2026.copyLine args c.raw)
  if due == 0 then [] else
  [flatCharge .pit "Iedzīvotāju ienākuma nodoklis par dāvinājumiem no citām fiziskām personām (virs 1 425 euro gadā)" due
    (statute := "likums Par iedzīvotāju ienākuma nodokli 9. panta 1. daļas 35. punkta b apakšpunkts, 15. panta 2. daļa")]

/-- IIN likums 19. panta 2.1 daļa (redakcija 2026-07-01): "iemaksā vienotajā nodokļu kontā 50 euro". -/
def seMinimumEur : Int := 50

/-- Likums "Par iedzīvotāju ienākuma nodokli" 19. panta 2.1 daļa (redakcija 1.7.2025): "Maksātājs, kas ir reģistrēts kā
saimnieciskās darbības veicējs, ... iemaksā vienotajā nodokļu kontā 50 euro, ja taksācijas gadā nav gūts ar nodokli
apliekams ienākums no saimnieciskās darbības vai ja aprēķinātā nodokļa summa ... nepārsniedz 50 euro". An adult whose
`selfEmployment` is a loss has no taxable business income and, on a loss, no contributions of his own for the year
(2.2 daļa); the other exceptions (2.2: tax or contributions paid for employees; 2.3: the year of registration, the next
one and the year of closing; 2.4: child-care and sick-leave days) are not inputs and are not read. -/
def seMinimum (m : GlobalModel) (g : CanonGlobal) : List Charge :=
  if !(m.year == 2025 || m.year == 2026) || g.entity == .company then [] else
  g.household.adults.zipIdx.filterMap fun (a, i) =>
    if a.selfEmployment < 0 then
      some (flatCharge .pit "Iedzīvotāju ienākuma nodokļa minimālais maksājums saimnieciskās darbības veicējam (50 euro)" seMinimumEur
        (event := s!"adult {i + 1}")
        (statute := "likums Par iedzīvotāju ienākuma nodokli 19. panta 2.1 daļa (2.2-2.4 daļas izņēmumi nav ievaddati)"))
    else none

set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  Capital.p6cgSurtax g (m.route g) ++ gifts2025 m args g ++ seMinimum m g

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
  let s (k : IncomeKind) : Int := if ks.contains k then isum ((g.incomes.filter (·.kind == k)).map (·.amount)) else 0
  let i := s .interest
  let d := s .dividend
  let r := s .rent
  if i == 0 && d == 0 && r == 0 then c else
  { c with interest := c.interest + i, dividends := c.dividends + d, rentalIncome := c.rentalIncome + r,
           raw := ((c.raw.setObjVal! TaxKernel.K.«interest».name (toJson (c.interest + i))).setObjVal! TaxKernel.K.«dividends».name
             (toJson (c.dividends + d))).setObjVal! TaxKernel.K.«rentalIncome».name (toJson (c.rentalIncome + r)) }

def withMF (m : GlobalModel) : GlobalModel :=
  let routed := { m with route := fun g => foldRecords [.interest, .rent] g (m.route g) }
  { routed with families := routed.families ++ [family routed] }

-- base: LvGlobal.dated
def before : DatedModel := LvGlobal.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end LvGlobal.MF
