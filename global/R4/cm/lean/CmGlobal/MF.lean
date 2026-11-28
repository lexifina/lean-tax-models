import CmGlobal.Model
import CmGlobal.Y2026.Model
import TaxKernel.Global2

/-!
# CM: statutory corrections to the household and company lines (cover/MF, cover/MF2), 2025 and the 2026 key

* Business and rental income of individuals (MF2): Cameroon, Code général des impôts (éditions 2024 et 2026, `cgi2026.txt`). Industrial, commercial and craft profits, non-commercial profits and rental income (revenus fonciers) of individuals are taxed by applying the rate of article 17 (art. 69 (2)): 30 % (art. 17 (1); the 25 % of art. 17 bis is the corporate tax rate of companies with a turnover of at most XAF 3 billion), increased by 10 % of communal additional centimes (art. 71): 33 % of the profit. Rental income under ordinary assessment: gross rent less the 30 % property allowance (arts. 46, 48 (2)), taxed at 33 %. Exception, art. 89 in both years: the declared private individual tenant outside art. 87 withholding gives final tax of 10 % of gross rent plus communal centimes equal to 10 % of that tax. The household payer declaration applies to the aggregate rentalIncome only; separate income records retain ordinary assessment. The minimum of 2 % of turnover (art. 69 (2)) needs the turnover (no input) and the flat impôt libératoire of the smallest businesses is an alternative regime; neither is applied. Same rules in the 2025 model and the 2026 key.

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace CmGlobal.MF
open TaxKernel TaxKernel.Global Lean

def pct (bp x : Int) : Int := divR .down (bp * x) BP

/-- An adult's wages raised by `d` (the year's own PIT then taxes the amount at its scale). -/
def addWages (c : Canon) (i : Nat) (d : Int) : Canon :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with wages := a.wages + d } else a),
           raw := let as := arrField c.raw "adults"
                  if i < as.size then c.raw.setObjVal! "adults" (Json.arr (as.modify i fun a => a.setObjVal! "wages" (toJson (intField a "wages" + d)))) else c.raw }

/-- An adult's self-employment income raised by `d` (for models whose PIT taxes it at the scale). -/
def addSE (c : Canon) (i : Nat) (d : Int) : Canon :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with selfEmployment := a.selfEmployment + d } else a),
           raw := let as := arrField c.raw "adults"
                  if i < as.size then c.raw.setObjVal! "adults" (Json.arr (as.modify i fun a => a.setObjVal! "selfEmployment" (toJson (intField a "selfEmployment" + d)))) else c.raw }

/-- Income tax (the 1100 charges of the year's PIT line) with `prev ++ adds` added to the adults' wages, less with
`prev` alone: the amounts taxed at the scale on top of the income already there. -/
def stackedFrom (m : GlobalModel) (args : List String) (g : CanonGlobal) (fld : String) (prev adds : List (Nat × Int)) : Int :=
  if adds.all (·.2 == 0) then 0 else
  let add := fun (c : Canon) (p : Nat × Int) => if fld == "selfEmployment" then addSE c p.1 p.2 else addWages c p.1 p.2
  let c0 := prev.foldl add (m.route g)
  jsonIncomeTax (m.pit args (adds.foldl add c0)) - jsonIncomeTax (m.pit args c0)

/-- A household total split between the adults as the kernel splits investment income (half each for a couple). -/
def split (g : CanonGlobal) (x : Int) : List (Nat × Int) :=
  if 2 ≤ g.household.adults.length then [(0, half1 (pos x)), (1, half2 (pos x))] else [(0, pos x)]

/-- Each adult's self-employment income. -/
def seOf (g : CanonGlobal) : List (Nat × Int) := g.household.adults.zipIdx.map fun (a, i) => (i, pos a.selfEmployment)

/-- Who pays a household aggregate (`incomePayers.<k>.payer`: bank, company, government, fund, individual, privateIndividual, other;
"" when not given). -/
def payerOf (g : CanonGlobal) (k : String) : String :=
  match g.raw.getObjVal? "incomePayers" with
  | .ok o => (match o.getObjVal? k with
      | .ok f => (match f.getObjVal? "payer" with | .ok (.str s) => s | _ => "")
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
    let ev := s!"income {n + 1}"
    ((f.run args g' []).filter (fun c => c.event == ev || c.event.startsWith (ev ++ " "))).map fun c => { c with event := event }

/-- CGI arts. 46, 87, 89 (2025 and 2026): the privateIndividual payer declaration means a
nonprofessional tenant outside the art. 87 withholding class. An individual
operating an enterprise can belong to art. 87; individual alone does not qualify. Art. 89 provides
"au taux libératoire de 10%, majoré de 10 % au titre des centimes additionnels
communaux": 11 % of gross rent. Independent business receipts or expenses do
not reclassify this private rental income. Rental income records keep their
separate treatment because this payer declaration covers the aggregate only. -/
def rentalCharges (g : CanonGlobal) : List Charge :=
  let rent := g.household.rentalIncome
  let recordedRent := isum ((g.incomes.filter (·.kind == .rent)).map (·.amount))
  let ordinary := fun (x : Int) =>
    if 0 < x then
      [charge .pit "IRPP sur les revenus fonciers (30 % et CAC 10 %)" x
        (fun y => pct 7000 (pos y)) (fun y => pct 3300 y)
        (event := "household rent")
        (statute := "CGI arts. 46, 48 (2), 69 (2), 17 (1), 71: net rental income subject to ordinary assessment")]
    else []
  if payerOf g "rentalIncome" == "privateIndividual" then
    (if 0 < rent then
      [charge .pit "IRPP sur les loyers hors retenue a la source (CAC compris)" rent
        pos (fun y => pct 1100 y) -- art. 89: 10 % principal plus 10 % of the principal.
        (event := "household rent")
        (statute := "CGI arts. 46, 87, 89: private tenant outside withholding; final 10 % of gross rent plus CAC 10 % of principal")]
      else []) ++ ordinary recordedRent
  else ordinary (rent + recordedRent)

set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let h := g.household
  rentalCharges g
  ++ (if true then (let x := sumInts (h.adults.map (fun a => pos a.selfEmployment)); if 0 < x then [charge .pit "IRPP sur les bénéfices industriels, commerciaux et non commerciaux (30 % et CAC 10 %)" x (fun y => pct 10000 (pos y)) (fun y => pct 3300 y) (event := "business income") (statute := "CGI art. 50, 56, 69 (2), 17 (1) (30 %), 71 (CAC 10 %)")] else []) else [])

set_option linter.unusedVariables false in
def coCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else []

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", covers := [],
     run := fun args g _ => charges m args g ++ coCharges m args g }

def withMF (m : GlobalModel) : GlobalModel := { m with families := m.families ++ [family m] }

-- base: CmGlobal.dated
def before : DatedModel := CmGlobal.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end CmGlobal.MF
