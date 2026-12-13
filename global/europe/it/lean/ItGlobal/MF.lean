import ItGlobal.Model
import ItGlobal.CxxConcepts
import ItGlobal.Y2026.Model
import ItGlobal.HouseholdConcepts
import ItGlobal.CxeConcepts
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# IT: statutory corrections to the household and company lines (cover/MF, cover/MF2), 2025 and the 2026 key

* Self-employed contributions (MF2): a business owner enrolled in the INPS Gestione commercianti (the largest self-employed scheme; artigiani pay 0.48 points less) pays IVS contributions of 24.48 % on the business income, at least on the minimale and at most on the massimale, with one point more above the prima fascia, plus EUR 0.62 a month for maternity (L. 233/1990 art. 1; L. 335/1995 art. 2 c. 18; DL 384/1992 art. 3-ter). 2025: minimale EUR 18,555, prima fascia 55,448, massimale 120,607 (INPS circ. 38/2025; circ. 26/2025); 2026: 18,808, 56,224, 122,295 (INPS circ. 14/2026). The massimale is the one for those first insured from 1996 (no input for earlier enrolment); the 50 % reduction for pensioners over 65 (on request, L. 449/1997 art. 59 c. 15) is not applied here. Professionals in the Gestione separata or a professional fund pay at their own rates (no input).
* National IRPEF deduction (TUIR arts. 10, 11, 13): compulsory contributions paid reduce aggregate taxable income without reducing the income used to calculate tax credits.

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace ItGlobal.MF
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

def traderAssessment (year : String) (income : Int) : Int × Int :=
  if income ≤ 0 then (0, 0) else
  let minimum := if year == "2026" then 18808 else 18555
  let threshold := if year == "2026" then 56224 else 55448
  let maximum := if year == "2026" then 122295 else 120607
  let base := min maximum (max minimum income)
  (base, pct 2448 base + pct 100 (pos (base - threshold)) + 7)

/-- TUIR art. 10(1)(e): contributions actually paid and not already deducted from category income.
Absent a declaration, the existing trader profile assumes its assessed contribution is paid in-year. -/
def compulsoryPaid (adult : Json) (assessed : Int) : Int :=
  match (adult.getObjVal? TaxKernel.K.«itCompulsorySelfContributionsPaid».name).bind Json.getInt? with
  | .ok paid => pos paid
  | .error _ => assessed

/-- TUIR arts. 10(1)(e), 11(1),(3), 13(3),(5),(6-bis): lower taxable income but not the
reddito complessivo used for credits. All arguments and the result are cents. -/
def compulsorySaving (scale : Int → Int) (taxable netTax paid : Int) : Int :=
  min (pos netTax) (pos (scale taxable - scale (pos (taxable - pos paid))))

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard compulsorySaving (ITTax.lorda · 2025) 1554800 250000 454900 == 104627
#guard compulsorySaving (ITTax26.lorda · 2026) 1710300 250000 454900 == 104627

def contributionDeductions (model : GlobalModel) (args : List String) (household : HouseholdLine) (active : Bool) : List Charge :=
  let rawAdults := (TaxKernel.K.«adults».arr household.raw).toList
  let payments := household.adults.zipIdx.filterMap fun (adult, index) =>
    let raw := rawAdults.getD index Json.null
    let professional := ItGlobal.HouseholdConcepts.recognizedProfessional active raw adult.selfEmployment
    let trader := (traderAssessment (toString model.year) (adult.selfEmployment - professional)).2
    let assessed := trader + (if professional > 0 then ItGlobal.HouseholdConcepts.professionalDue (toString model.year) raw (100 * professional) else 0)
    let paid := compulsoryPaid raw assessed
    if paid > 0 then some (index, paid) else none
  if payments.isEmpty then [] else
  let assessment : (Int → Int) × List (Int × Int) :=
    if model.year == 2026 then
      (fun base => ITTax26.lorda base 2026, (ITTax26.computeBest args household).people.map fun person =>
        (person.2.1.imponibile, person.2.1.netta))
    else
      (fun base => ITTax.lorda base 2025, (ITTax.computeBest args household).people.map fun person =>
        (person.2.1.imponibile, person.2.1.netta))
  payments.filterMap fun (index, paid) => do
    let (taxable, netTax) ← assessment.2[index]?
    let saving := divR .halfUp (compulsorySaving assessment.1 taxable netTax (ITTax.eur paid)) 100
    if saving == 0 then none else
      some (flatCharge .pit "IRPEF: deduzione dei contributi previdenziali obbligatori" (-saving)
        (event := s!"adult {index + 1}") (statute := "TUIR artt. 10 c. 1 lett. e, 11 cc. 1 e 3, 13 cc. 3, 5 e 6-bis") (base := paid))

def charges (model : GlobalModel) (args : List String) (entity : CanonGlobal) : List Charge :=
  if entity.companyOnly then [] else
  let rawAdults := (TaxKernel.K.«adults».arr entity.household.raw).toList
  let active := entity.year == 2025 || entity.year == 2026
  let social := entity.household.adults.zipIdx.flatMap fun (adult, index) =>
    let person := rawAdults.getD index Json.null
    let direct := ItGlobal.HouseholdConcepts.directProfessionalNet active person adult.selfEmployment
    let professional := ItGlobal.HouseholdConcepts.recognizedProfessional active person adult.selfEmployment
    let (base, due) := traderAssessment (toString model.year) (adult.selfEmployment - professional) -- L. 335/1995 art. 2(26),(29): separate from L. 233/1990 trading income.
    let trade := if due == 0 then [] else
      [flatCharge .sscSelf "Contributi IVS Gestione commercianti" due (event := s!"adult {index + 1}")
        (level := .social) (statute := "L. 233/1990 art. 1 c. 3-4 (minimale, massimale); 24,48 % (25,48 % oltre la prima fascia, DL 384/1992 art. 3-ter); maternità EUR 0,62 al mese; INPS circ. 38/2025, 14/2026") (base := base)]
    trade ++ (if direct > 0 then ItGlobal.HouseholdConcepts.professionalCharges (toString model.year) person (index + 1) direct (100 * direct) else [])
  social ++ contributionDeductions model args (model.route entity) active

set_option linter.unusedVariables false in
def coCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else []

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", covers := [.sscSelf],
     run := fun args g _ => charges m args g ++ coCharges m args g }


/-- MF4: `incomes[]` records of the kinds no family of this model reads (dividend, interest, rent) are the household's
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
  let routed := { m with route := fun g => foldRecords [.dividend, .interest, .rent] g (m.route g) }
  { routed with families := m.families ++ [family routed] }

-- base: ItGlobal.dated
def before : DatedModel := ItGlobal.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end ItGlobal.MF
