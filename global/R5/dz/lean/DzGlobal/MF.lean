import DzGlobal.Model
import DzGlobal.CxxConcepts
import DzGlobal.Y2026.Model
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# DZ: statutory corrections to the household and company lines (cover/MF, cover/MF2), 2025 and the 2026 key

Algeria, Code des impôts directs et taxes assimilées (CIDTA, DGI 2023 French & 2025 Arabic editions; LF 2025 Loi n° 24-08 art. 8; LF 2026 Loi n° 25-17 art. 11): household `dividends` (arts. 45-48, 104-II-4-a): retenue à la source libératoire of 15 % in 2025 and 10 % in 2026 (non-residents: 15 % in both years, art. 104-III); household `interest` (arts. 55, 58, 60, 85, 87-4, 104-I, 104-II-4-b, 106, 107): ordinary `créances, dépôts et cautionnements` bear 10 % domestic withholding credited once against the annual progressive IRG assessment; confirmed qualifying household savings accounts (`savingsAccountInterest` / `savingsAccount`) bear 1 % libératoire up to 50,000 DA and 10 % creditable withholding plus annual IRG assessment above 50,000 DA.

* Self-employed contributions (MF2): a non-salaried worker insured with the CASNOS pays 15 % of the annual contribution base, his declared annual taxable income, which may not be below the annual national guaranteed minimum wage (SNMG) nor above twenty times it (Décret exécutif n° 15-289; CASNOS, déclaration de l'assiette de cotisation annuelle). SNMG: DZD 20,000 a month in 2025, 24,000 from January 2026 (Décret présidentiel n° 26-01 du 7 janvier 2026): base between DZD 240,000 and 4,800,000 (2025), 288,000 and 5,760,000 (2026).

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace DzGlobal.MF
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
  (if true then (DzGlobal.dzDividendCharges (toString m.year) g) else [])
  ++ (if true then (DzGlobal.dzInterestCharges (toString m.year) g) else [])
  ++ (if g.entity != .household || DzGlobal.dzNonResidentHousehold g then [] else h.adults.zipIdx.filterMap fun (_, person) =>
    (DzTax.standardIFU h person).map fun assessment =>
      flatCharge .other "Impôt forfaitaire unique" assessment.due (base := assessment.turnover) (event := s!"adult {person + 1}")
        (statute := "CIDTA arts. 282 bis, 282 ter, 282 sexies, 365 bis; LF 2025 arts. 22, 29: IFU ordinaire, minimum 30 000 DA"))
  ++ (if (m.year == 2025) then (h.adults.zipIdx.filterMap fun (a, i) => if 0 < a.selfEmployment then some (charge .sscSelf "Cotisation de sécurité sociale des non-salariés (CASNOS, 15 %)" (pos a.selfEmployment) (fun y => min 4800000 (max 240000 (pct 10000 (pos y)))) (fun y => pct 1500 y) (event := s!"adult {i + 1}") (level := .social) (statute := "Décret exécutif n° 15-289 (15 % du revenu annuel imposable, entre 1 et 20 fois le SNMG annuel); SNMG 20 000 DA (2025)")) else none) else [])
  ++ (if (m.year == 2026) then (h.adults.zipIdx.filterMap fun (a, i) => if 0 < a.selfEmployment then some (charge .sscSelf "Cotisation de sécurité sociale des non-salariés (CASNOS, 15 %)" (pos a.selfEmployment) (fun y => min 5760000 (max 288000 (pct 10000 (pos y)))) (fun y => pct 1500 y) (event := s!"adult {i + 1}") (level := .social) (statute := "Décret exécutif n° 15-289 (15 % du revenu annuel imposable, entre 1 et 20 fois le SNMG annuel); SNMG 24 000 DA (Décret présidentiel n° 26-01)")) else none) else [])

set_option linter.unusedVariables false in
def coCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else []

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", covers := [.sscSelf, .other],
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

private def routedHousehold (m : GlobalModel) (g : CanonGlobal) : HouseholdLine :=
  let household := foldRecords [.rent] g (m.route g)
  if g.entity == .company || DzGlobal.dzNonResidentHousehold g then
    let data := match household.raw with
      | .obj _ => household.raw.setObjVal! TaxKernel.K.«resident».name (Lean.toJson false)
      | _ => Lean.Json.mkObj [("resident", Lean.toJson false)]
    { household with capitalGains := 0, raw := data }
  else household

def withMF (m : GlobalModel) : GlobalModel :=
  { m with route := routedHousehold m, families := m.families ++ [family m] }

-- base: DzGlobal.dated
def before : DatedModel := DzGlobal.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end DzGlobal.MF
