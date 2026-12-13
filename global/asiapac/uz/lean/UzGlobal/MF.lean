import UzGlobal.Model
import UzGlobal.Y2026.Model
import UzGlobal.HouseholdConcepts
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# UZ: statutory corrections to the household and company lines (cover/MF, cover/MF6, ownuz), 2025 and the 2026 key

1. `incomes[]` records of `.rent` are folded into the household's aggregates for the income tax (MF6).
2. Ordinary loan interest paid by a company (`incomePayers.interest.payer == "company"`, not a bank deposit or
   savings certificate under art. 378(13) or Uzbek state security under art. 378(12), and not already taxed via
   legacy `interestSource == "other"`) to a resident individual is taxed at 5 % under Tax Code arts. 368(1)(1),
   375(1), 378(12)-(13), 381(2) ("Доходы, в виде дивидендов и процентов облагаются налогом по налоговой ставке
   5 процентов"), 387(1)(3) and 393(1), in both 2025 and 2026.
-/

namespace UzGlobal.MF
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

def isResidentHh (g : CanonGlobal) : Bool :=
  let as := TaxKernel.K.«adults».arr g.household.raw
  as.isEmpty || as.any (fun a => TaxKernel.K.«taxResident».bool a true)

/-- Ordinary loan interest paid by a company to a resident individual: Tax Code arts. 368(1)(1), 375(1),
378(12)-(13), 381(2) (5 %), 387(1)(3), 393(1), in force in both 2025 and 2026. Bank deposits, savings
certificates and sovereign bonds remain exempt under art. 378(12)-(13). -/
def companyInterest (g : CanonGlobal) : List Charge :=
  let p := (g.raw.getObjValD TaxKernel.K.«incomePayers».name).getObjValD TaxKernel.K.«interest».name
  let instrument := TaxKernel.K.«instrument».str p
  let gross := pos g.household.interest
  if g.entity == .company || gross == 0 || !isResidentHh g ||
      TaxKernel.K.«interestSource».str g.household.raw == "other" ||
      TaxKernel.K.«payer».str p != "company" ||
      !(instrument == "" || instrument == "loan") ||
      TaxKernel.K.«deposit».bool p false || TaxKernel.K.«sovereignBond».bool p false then [] else
    [charge .pit "Налог на доходы с процентов по займу компании (5 %)" gross id
      (fun b => divR .halfUp (500 * b) BP) (event := "interest") (level := .central)
      (statute := if g.year == 2026 then
        "Налоговый кодекс ст. 368 ч. 1 п. 1, ст. 375 п. 1, ст. 378 п. 12-13, ст. 381 ч. 2 (5 %), ст. 387, ст. 393 (2026)"
       else
        "Налоговый кодекс ст. 368 ч. 1 п. 1, ст. 375 п. 1, ст. 378 п. 12-13, ст. 381 ч. 2 (5 %), ст. 387, ст. 393 (2025)")]

set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else companyInterest g

set_option linter.unusedVariables false in
def coCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else []

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", covers := [],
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

-- base: UzGlobal.dated
def before : DatedModel := UzGlobal.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

/- Interest paid by a company to a resident individual, Tax Code art. 381 part 2 (text in force 2026,
law/uz_taxcode_lex_4674902_ru_20261211.txt line 13319): «Дивидендлар ва фоизлар тарзидаги даромадларга 5 фоизлик
солиқ ставкаси бўйича солиқ солинади.» Interest 1 234 567: 5 % = 61 728.35, rounded half up 61 728. -/
-- provenance: statute (Tax Code art. 381 part 2, 5 % on interest)
#guard ((companyInterest { id := "h", household := { id := "h", interest := 1234567 }, raw := (Lean.Json.parse "{\"incomePayers\":{\"interest\":{\"payer\":\"company\"}}}").toOption.getD Lean.Json.null }).map (·.due)) == [61728]

end UzGlobal.MF
