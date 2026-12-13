import RwGlobal.Model
import RwGlobal.Y2026.Model
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import RwGlobal.FamilyIds
import RwGlobal.ChargeIds

/-!
# RW: statutory corrections to the household and company lines (cover/MF), 2025 and the 2026 key

Rwanda, Law n° 027/2022 of 20/10/2022 on income tax (`law027_2022.txt`; not amended on these points by Laws 051/2023 and 014/2025).

* Household `interest`, `dividends`: general withholding tax of 15 % (art. 60); declared eligible listed dividends paid by a Rwanda-resident payer to a Rwanda/EAC-resident beneficiary use 5 % (art. 60 reduced-rate paragraph 1°). Other aggregates use the model's own `incomes` families.
* Adults' `selfEmployment`: business profit of an individual taxed at the annual personal income tax rates of art. 12 (0 % to RWF 720,000, 10 % to 1,200,000, 20 % to 2,400,000, 30 % above), per person.

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace RwGlobal.MF
open TaxKernel TaxKernel.Global Lean

def pct (bp x : Int) : Int := divR .down (bp * x) BP

/-- An adult's wages raised by `d` (the year's own PIT then taxes the amount at its scale). -/
def addWages (c : HouseholdLine) (i : Nat) (d : Int) : HouseholdLine :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with wages := a.wages + d } else a),
           raw := let as := TaxKernel.K.«adults».arr c.raw
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«wages».name (toJson (TaxKernel.K.«wages».int a + d)))) else c.raw }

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
  match g.raw.getObjVal? TaxKernel.K.«incomePayers».name with
  | .ok o => (match o.getObjVal? k with
      | .ok f => (match f.getObjVal? TaxKernel.K.«payer».name with | .ok (.str s) => s | _ => "")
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
    -- L057 (reviewer D10): the record's charges by the index the making rule tags (`Charge.record`), not by the event text
    ((f.run args g' []).filter (fun c => c.record == some n)).map fun c => { c with event := event, record := none }

/-- The ordinary dividend scalar represents the existing resident-payer withholding
profile under art. 60, not an assertion about an individual's registration history.
Listing and residence declarations refine its rate without a new confirmation flag.
An explicitly declared registration/return profile overrides that ordinary scope;
unsupported or incomplete declared profiles are not priced.
Law 027/2022 art. 60, OG Special 28/10/2022 pp. 80-83; official record
https://apis.amategeko.gov.rw/v1/site/documents-files/4482 ; held exchange/law/RW/law027_2022.pdf,
SHA256 e125a5a89e70601ea4d633f1512fdb1660d29d968b1a63c7007e22ba27005848.
« quinze pour cent (15%) »: resident payer and unregistered beneficiary or no recent return.
« cinq pourcent (5%) »: listed securities, beneficiary resident in Rwanda or EAC.
The declarations apply to the entire scalar. Nonresident payer/PE cases are not assessed
by this scalar profile. Both year keys carry these fixed rates; fresh 2026 recertification is open. -/
private def lookupDividendPayer (container : Json) : Option (Option Nat) :=
  match container.getObjVal? TaxKernel.K.«incomePayers».name with
  | .error _ => none
  | .ok (.obj payerFields) =>
    let payers := Json.obj payerFields
    match payers.getObjVal? TaxKernel.K.«dividends».name with
    | .error _ => none
    | .ok (.obj fields) => some (RwGlobal.dividendFactsRate (Json.obj fields))
    | .ok _ => some none
  | .ok _ => some none

def scalarDividendRate (g : CanonGlobal) : Option Nat :=
  match lookupDividendPayer g.raw with
  | some r => r
  | none =>
    match g.raw.getObjVal? TaxKernel.K.«household».name with
    | .ok h => (lookupDividendPayer h).getD (some 1500)
    | .error _ => some 1500

private def sampleListedDivPayer : Json :=
  Json.mkObj [("dividends", Json.mkObj [
    ("payerResidentRwanda", toJson true),
    ("listedOnCapitalMarket", toJson true),
    ("beneficiaryResidentRwanda", toJson true)
  ])]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard scalarDividendRate { id := "h", household := { id := "h", dividends := 1200000 } } == some 1500
#guard scalarDividendRate { id := "h", household := { id := "h", dividends := 1200000 }, raw := Json.mkObj [("incomePayers", sampleListedDivPayer)] } == some 500
#guard scalarDividendRate { id := "h", household := { id := "h", dividends := 1200000 }, raw := Json.mkObj [("household", Json.mkObj [("incomePayers", sampleListedDivPayer)])] } == some 500

def scalarDividendNotes (g : CanonGlobal) : List String :=
  if g.companyOnly || (scalarDividendRate g).isSome then [] else
  if g.household.dividends ≤ 0 then [] else
  ["Scalar dividend withholding not assessed: the declared payer, registration/return or listed-beneficiary profile is incomplete or outside article 60's ordinary resident-payer withholding scope. Listed securities require known Rwanda/EAC residence for the 5% rate. No withholding amount or exemption is inferred."]

set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let h := g.household
  (if (m.year == 2025 || m.year == 2026) && (true) then viaRecord m args g "1100 Withholding tax on interest (15 %)" .interest (h.interest) "household interest" else [])
  ++ (if m.year == 2025 || m.year == 2026 then
        if h.dividends ≤ 0 then [] else
        match scalarDividendRate g with
        | none => []
        | some bp =>
          if bp == 1500 then
            viaRecord m args g "1100 Withholding tax on dividends (15 %)" .dividend (h.dividends) "household dividends"
          else
            -- Art. 60: « cinq pourcent (5%) », listed securities and Rwanda/EAC resident.
            [charge .pit "Withholding tax on listed dividends (5 %)" (chargeId := some RwGlobal.ChargeIds.WithholdingTaxOnListedDividends5) h.dividends.toNat id
              (fun y => y * 5 / 100) (event := "household dividends")
              (statute := if m.year == 2026 then
                "Law 027/2022 art. 60, reduced-rate paragraph 1° (Official Gazette Special 28/10/2022 p. 83); 2026: Law 027/2022 art. 60 reduced-rate para. 1° (listed dividends 5 %) not amended: Official Gazette titles Feb-Nov 2026 and Jun-Dec 2025 scanned, tax instruments read"
              else
                "Law 027/2022 art. 60, reduced-rate paragraph 1° (Official Gazette Special 28/10/2022 p. 83)")]
      else [])
  ++ (if (m.year == 2025 || m.year == 2026) then (((seOf g).filterMap fun (i, x) => if 0 < x then some (charge .pit "Personal income tax on business profit" x id (fun y => (Schedule.ofList [(0, 0), (720000, 1000), (1200000, 2000), (2400000, 3000)]).tax Rule.unitDown y) (event := s!"adult {i + 1}") (statute := "Law 027/2022 art. 12: 0 % to RWF 720,000, 10 % to 1,200,000, 20 % to 2,400,000, 30 % above")) else none)) else [])

set_option linter.unusedVariables false in
def coCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else []

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", id := some RwGlobal.FamilyIds.statutoryCorrectionsHouseholdHeads, covers := [],
     run := fun args g _ => charges m args g ++ coCharges m args g }

def withMF (m : GlobalModel) : GlobalModel := { m with families := m.families ++ [family m], unsupported := fun args g => m.unsupported args g ++ scalarDividendNotes g }

def dated : DatedModel := { RwGlobal.dated with base := withMF RwGlobal.dated.base, years := RwGlobal.dated.years.map withMF }

end RwGlobal.MF
