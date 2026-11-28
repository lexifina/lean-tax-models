import RwGlobal.Model
import RwGlobal.Y2026.Model
import TaxKernel.Global2

/-!
# RW: statutory corrections to the household and company lines (cover/MF), 2025 and the 2026 key

Rwanda, Law n° 027/2022 of 20/10/2022 on income tax (`law027_2022.txt`; not amended on these points by Laws 051/2023 and 014/2025).

* Household `interest`, `dividends`: general withholding tax of 15 % (art. 60); declared listed dividends paid by a Rwanda-resident payer to a Rwanda-resident beneficiary use 5 % (art. 60 reduced-rate paragraph 1°). Other aggregates use the model's own `incomes` families.
* Adults' `selfEmployment`: business profit of an individual taxed at the annual personal income tax rates of art. 12 (0 % to RWF 720,000, 10 % to 1,200,000, 20 % to 2,400,000, 30 % above), per person.

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace RwGlobal.MF
open TaxKernel TaxKernel.Global Lean

def pct (bp x : Int) : Int := divR .down (bp * x) BP

/-- An adult's wages raised by `d` (the year's own PIT then taxes the amount at its scale). -/
def addWages (c : Canon) (i : Nat) (d : Int) : Canon :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with wages := a.wages + d } else a),
           raw := let as := arrField c.raw "adults"
                  if i < as.size then c.raw.setObjVal! "adults" (Json.arr (as.modify i fun a => a.setObjVal! "wages" (toJson (intField a "wages" + d)))) else c.raw }

/-- Income tax (the 1100 charges of the year's PIT line) with `prev ++ adds` added to the adults' wages, less with
`prev` alone: the amounts taxed at the scale on top of the income already there. -/
def stackedFrom (m : GlobalModel) (args : List String) (g : CanonGlobal) (prev adds : List (Nat × Int)) : Int :=
  if adds.all (·.2 == 0) then 0 else
  let c := m.route g
  let c0 := prev.foldl (fun c (i, d) => addWages c i d) c
  jsonIncomeTax (m.pit args (adds.foldl (fun c (i, d) => addWages c i d) c0)) - jsonIncomeTax (m.pit args c0)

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

/-- Declared facts apply to the entire dividend scalar. A mixed aggregate cannot select
this profile. The resident payer, capital-market listing and Rwanda-resident beneficiary
are separate input conditions; absent, false or malformed facts leave the general rate.
Law 027/2022 art. 60, OG Special 28/10/2022 p. 83;
SHA256 e125a5a89e70601ea4d633f1512fdb1660d29d968b1a63c7007e22ba27005848.
Official record https://apis.amategeko.gov.rw/v1/site/documents-files/4482 .
2025 RRA Tax Handbook p. 262 confirms the same 5% listed-dividend rule; both year keys
use this branch. EAC-resident beneficiaries outside Rwanda are not added by this profile. -/
def listedDividendProfile (g : CanonGlobal) : Bool :=
  match g.raw.getObjVal? "incomePayers" with
  | .ok payers =>
    match payers.getObjVal? "dividends" with
    | .ok facts =>
      ["payerResidentRwanda", "listedOnCapitalMarket", "beneficiaryResidentRwanda"].all fun key =>
        match facts.getObjVal? key with
        | .ok (.bool true) => true
        | _ => false
    | _ => false
  | _ => false

set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let h := g.household
  (if (m.year == "2025" || m.year == "2026") && (true) then viaRecord m args g "1100 Withholding tax on interest (15 %)" .interest (h.interest) "household interest" else [])
  ++ (if m.year == "2025" || m.year == "2026" then
        if h.dividends ≤ 0 then [] else
        if listedDividendProfile g then
          -- Law 027/2022 art. 60: « cinq pourcent (5%) » for listed securities
          -- when « le bénéficiaire est un contribuable résident au Rwanda ».
          [charge .pit "Withholding tax on listed dividends (5 %)" h.dividends.toNat id
            (fun y => y * 5 / 100) (event := "household dividends")
            (statute := "Law 027/2022 art. 60, reduced-rate paragraph 1° (Official Gazette Special 28/10/2022 p. 83)")]
        else viaRecord m args g "1100 Withholding tax on dividends (15 %)" .dividend (h.dividends) "household dividends"
      else [])
  ++ (if (m.year == "2025" || m.year == "2026") then (((seOf g).filterMap fun (i, x) => if 0 < x then some (charge .pit "Personal income tax on business profit" x id (fun y => (Schedule.ofList [(0, 0), (720000, 1000), (1200000, 2000), (2400000, 3000)]).tax Rule.unitDown y) (event := s!"adult {i + 1}") (statute := "Law 027/2022 art. 12: 0 % to RWF 720,000, 10 % to 1,200,000, 20 % to 2,400,000, 30 % above")) else none)) else [])

set_option linter.unusedVariables false in
def coCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else []

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", covers := [],
     run := fun args g _ => charges m args g ++ coCharges m args g }

def withMF (m : GlobalModel) : GlobalModel := { m with families := m.families ++ [family m] }

def dated : DatedModel := { RwGlobal.dated with base := withMF RwGlobal.dated.base, years := RwGlobal.dated.years.map withMF }

end RwGlobal.MF
