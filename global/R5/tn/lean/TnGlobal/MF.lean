import TnGlobal.Model
import TnGlobal.CxxConcepts
import TnGlobal.Y2026.Model
import TnGlobal.HouseholdConcepts
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# TN: statutory corrections to the household and company lines (cover/MF), 2025 and the 2026 key

Tunisia, Code de l'IRPP et de l'IS (DGELF July 2025; unchanged by LF 2026 Loi 2025-17):
- household `dividends`: retenue à la source libératoire of 10 % (art. 29 II (a)/(c), II bis; art. 52-I-c bis; art. 52-II-1), deductible/refundable (0 net tax) for natural persons whose annual distributed income does not exceed 10,000 TND (art. 52-II-1 para. 7; DGI Note commune n° 14/2018);
- household `interest` (`revenus de capitaux mobiliers`, arts. 34, 35): folded into `TnTax/Basic.lean` global taxable income (art. 39 I, art. 44 I progressive barème + 0.5 % CSS), since the 20 % art. 52-I-c WHT is final only for non-residents (art. 52-II-1) and creditable/refundable for residents (art. 54 I).

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace TnGlobal.MF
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

/-- Code IRPP-IS art. 52-I-c bis & art. 52-II-1 para. 7 (DGI NC 14/2018): 10 % final tax per natural person
whose annual distributed income exceeds 10,000 TND; deductible/refundable (0 net tax) at or below 10,000 TND. -/
def dividendTax (g : CanonGlobal) (x : Int) : Int :=
  isum ((split g x).map fun (_, y) => if y > 10000 then pct 1000 y else 0)

set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let h := g.household
  let x := h.dividends + isum ((g.incomes.filter (·.kind == .dividend)).map (·.amount))
  let t := dividendTax g x
  if 0 < t then
    [charge .pit "Retenue à la source libératoire sur les dividendes (10 %)" x pos (fun _ => t)
      (event := "household dividends")
      (statute := "Code de l'IRPP et de l'IS art. 29 II (a)/(c), II bis, art. 52-I-c bis (10 %), art. 52-II-1 (libératoire; imputable/restituable si ≤ 10 000 TND/an par personne; DGI NC 14/2018)")]
  else []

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
  let rOf (p : Nat) : Int := if ks.contains .rent then isum ((g.incomes.filter fun x => x.kind == .rent && (if p == 0 then x.person == 0 else x.person != 0)).map (·.amount)) else 0
  if i == 0 && d == 0 && r == 0 then c else
  { c with interest := c.interest + i, dividends := c.dividends + d, rentalIncome := c.rentalIncome + r,
           raw := ((((c.raw.setObjVal! TaxKernel.K.«interest».name (toJson (c.interest + i))).setObjVal! TaxKernel.K.«dividends».name
             (toJson (c.dividends + d))).setObjVal! TaxKernel.K.«rentalIncome».name (toJson (c.rentalIncome + r))).setObjVal! TaxKernel.K.«tnRentOfPerson0».name
             (toJson (rOf 0))).setObjVal! TaxKernel.K.«tnRentOfPerson1».name (toJson (rOf 1)) }

/-- Code IRPP-IS art. 36: "Les autres revenus sont constitués des revenus de source étrangère n'ayant pas été soumis
au paiement de l'impôt dans le pays d'origine", part of the global income on the art. 44 barème. incomes[] records of
kind other with foreign true and no foreignTaxPaid (nor taxedAbroad true) go to the named person's income. -/
def foreignOtherRoute (g : CanonGlobal) (c : HouseholdLine) : HouseholdLine :=
  let recs := (match g.raw.getObjValD TaxKernel.K.«incomes».name with | .arr a => a.toList | _ => []).filter fun j =>
    TaxKernel.K.«kind».str j == "other" && TaxKernel.K.«foreign».bool j && TaxKernel.K.«foreignTaxPaid».int j <= 0 && !TaxKernel.K.«taxedAbroad».bool j
  let of (p : Nat) : Int := isum ((recs.filter fun j => (if p == 0 then TaxKernel.K.«person».int j == 0 else TaxKernel.K.«person».int j != 0)).map fun j => pos (TaxKernel.K.«amount».int j))
  match c.raw with
  | .obj _ => if of 0 == 0 && of 1 == 0 then c else
      { c with raw := (c.raw.setObjVal! TaxKernel.K.«tnForeignOtherOfPerson0».name (toJson (of 0))).setObjVal! TaxKernel.K.«tnForeignOtherOfPerson1».name (toJson (of 1)) }
  | _ => c

def withMF (m : GlobalModel) : GlobalModel := { m with route := fun g => foreignOtherRoute g (foldRecords [.rent, .interest] g (m.route g)), families := m.families ++ [family m] }

-- base: TnGlobal.dated
def before : DatedModel := TnGlobal.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end TnGlobal.MF
