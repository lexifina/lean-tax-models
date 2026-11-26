import ItGlobal.Model
import ItGlobal.CxxConcepts
import ItGlobal.Y2026.Model
import ItGlobal.HouseholdConcepts
import ItGlobal.CxeConcepts
import TaxKernel.Global2

/-!
# IT: statutory corrections to the household and company lines (cover/MF, cover/MF2), 2025 and the 2026 key

* Self-employed contributions (MF2): a business owner enrolled in the INPS Gestione commercianti (the largest self-employed scheme; artigiani pay 0.48 points less) pays IVS contributions of 24.48 % on the business income, at least on the minimale and at most on the massimale, with one point more above the prima fascia, plus EUR 0.62 a month for maternity (L. 233/1990 art. 1; L. 335/1995 art. 2 c. 18; DL 384/1992 art. 3-ter). 2025: minimale EUR 18,555, prima fascia 55,448, massimale 120,607 (INPS circ. 38/2025; circ. 26/2025); 2026: 18,808, 56,224, 122,295 (INPS circ. 14/2026). The massimale is the one for those first insured from 1996 (no input for earlier enrolment); the IRPEF deduction of the contributions (TUIR art. 10 c. 1 e) and the 50 % reduction for pensioners over 65 (on request, L. 449/1997 art. 59 c. 15) are not applied here. Professionals in the Gestione separata or a professional fund pay at their own rates (no input).
* Income tax deduction of these contributions (MF2): the contributions are deducted from the IRPEF total income (TUIR art. 10 c. 1 lett. e); computed with the year's own income tax on the self-employment income less the deductible amount.

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace ItGlobal.MF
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

/-- Who pays a household aggregate (`incomePayers.<k>.payer`: bank, company, government, fund, individual, other;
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

set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let h := g.household
  (if true then (h.adults.zipIdx.filterMap fun (a, i) => if 0 < a.selfEmployment then (let mn : Int := (if m.year == "2026" then 18808 else 18555); let fa : Int := (if m.year == "2026" then 56224 else 55448); let mx : Int := (if m.year == "2026" then 122295 else 120607); let x := min mx (max mn (pos a.selfEmployment)); some (flatCharge .sscSelf "Contributi IVS Gestione commercianti" (pct 2448 x + pct 100 (pos (x - fa)) + 7) (event := s!"adult {i + 1}") (level := .social) (statute := "L. 233/1990 art. 1 c. 3-4 (minimale, massimale); 24,48 % (25,48 % oltre la prima fascia, DL 384/1992 art. 3-ter); maternità EUR 0,62 al mese; INPS circ. 38/2025, 14/2026") (base := x))) else none) else [])
  ++ (if true then (h.adults.zipIdx.filterMap fun (a, i) => if 0 < a.selfEmployment then (let mn : Int := (if m.year == "2026" then 18808 else 18555); let fa : Int := (if m.year == "2026" then 56224 else 55448); let mx : Int := (if m.year == "2026" then 122295 else 120607); let x := min mx (max mn (pos a.selfEmployment)); let c := pct 2448 x + pct 100 (pos (x - fa)) + 7; let d := stackedFrom m args g "selfEmployment" [] [(i, -(min c (pos a.selfEmployment)))]; if d != 0 then some (flatCharge .pit "IRPEF: deduzione dei contributi previdenziali obbligatori" d (event := s!"adult {i + 1}") (statute := "TUIR art. 10 c. 1 lett. e (contributi previdenziali e assistenziali obbligatori)") (base := c)) else none) else none) else [])

set_option linter.unusedVariables false in
def coCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else []

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", covers := [.sscSelf],
     run := fun args g _ => charges m args g ++ coCharges m args g }


/-- MF4: `incomes[]` records of the kinds no family of this model reads (dividend, interest, rent) are the household's
aggregates for the income tax (the composer lands such income as aggregates for this model; a line given records directly
was taxed 0 on them). -/
def foldRecords (ks : List IncomeKind) (g : CanonGlobal) (c : Canon) : Canon :=
  let s (k : IncomeKind) : Int := if ks.contains k then isum ((g.incomes.filter (·.kind == k)).map (·.amount)) else 0
  let i := s .interest
  let d := s .dividend
  let r := s .rent
  if i == 0 && d == 0 && r == 0 then c else
  { c with interest := c.interest + i, dividends := c.dividends + d, rentalIncome := c.rentalIncome + r,
           raw := ((c.raw.setObjVal! "interest" (toJson (c.interest + i))).setObjVal! "dividends"
             (toJson (c.dividends + d))).setObjVal! "rentalIncome" (toJson (c.rentalIncome + r)) }

def withMF (m : GlobalModel) : GlobalModel :=
  { m with families := m.families ++ [family m], route := fun g => foldRecords [.dividend, .interest, .rent] g (m.route g) }

-- base: ItGlobal.dated
def before : DatedModel := ItGlobal.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end ItGlobal.MF
