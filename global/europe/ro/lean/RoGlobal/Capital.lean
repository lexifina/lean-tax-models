import RoGlobal.Pit
import TaxKernel.Global2.Vehicle
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# RO 2025: Capital family not reached (grade C)

* 1100 Gains of individuals on shares and property (disposals) (Codul fiscal art. 94-97 (câștiguri din transferul titlurilor de valoare), art. 111): tried the gains provisions were not read in the P3 pass (the 1.x model may tax the household's own `capitalGains`; the extra disposals are not routed); would unlock: the act's gains articles as in force 2025 (holding periods, main-home exemption, rate or routing into the 1.x model)


## 1100 Impozit pe câștigul din transferul titlurilor de valoare (pass 6)
Source: PwC Worldwide Tax Summaries, Romania, Individual - Income determination, accessed 2025-05-31 (an archived copy; `law/pwc_indincome_wb2025.txt`).
* shares: net gain (price - acquisition price - broker fees) 10 %
-/

namespace RoGlobal.Capital
open TaxKernel TaxKernel.Global

/-- Codul fiscal art. 94-96 (10 % for 2025) -/
def p6cgSecSel (d : Disposal) : Bool := (d.kind.isShares || d.kind == .bonds)
def p6cgSecBase (ds : List Disposal) : Int := divR .down (10000 * pos (isum ((ds.filter p6cgSecSel).map (·.gain)))) BP
/-- Fiscal Code art. 123 (1^2): "cotei de 10%" for 2025; "cotei de 16%" for 2026.
Law 239/2025 XII(16), XIII(2)(b): "începând cu veniturile aferente anului 2026".
Official held versions 2025-11-25 / 2026-11-22: legislatie.just.ro/Public/DetaliiDocument/171282.
Hashes, operative text and annual-regime conditions: global/owners/RO/FIXES.md. -/
def p6cgSecTax (b : Int) (year : Nat := 2025) : Int :=
  if year == 2025 || year == 2026 then RoTax.pctIncomeYear year (if year == 2026 then 1600 else 1000) b
  else (Schedule.flat 1000).tax {} b
/-- Fiscal Code art. 58, both 2025 and 2026: "persoanele fizice rezidente"
(and the listed nonresident natural persons) are the taxpayers under Title IV.
Companies are outside this personal-income family; their supplied profit is handled
under Title II (art. 13 and 19). Official text: legislatie.just.ro/Public/DetaliiDocument/171282;
held law/cf_wb20251125.html and y2026/research/src/ro/codfiscal_171282_20261122.html.
Source versions, hashes and conditions: global/owners/RO/FIXES.md, entity scope. -/
def p6cgCharges (g : CanonGlobal) (year : Nat := 2025) : List Charge :=
  if g.entity == .company || g.disposals.isEmpty then [] else
  [charge .pit "Impozit pe câștigul din transferul titlurilor de valoare (securities)" (isum ((g.disposals.filter p6cgSecSel).map (·.gain))) (fun _ => p6cgSecBase g.disposals) (fun _ => p6cgSecTax (p6cgSecBase g.disposals) year) (event := "disposals " ++ toString year) (onDisposal := true) (statute := if year == 2026 then "Codul fiscal art. 96, 119, 123 (1^2): 16% annual assessment for 2026; Legea 239/2025 XII(16), XIII(2)(b)" else "Codul fiscal art. 94-96 (10 % for 2025)")]


/- Codul fiscal art.111, official held versions2025-11-25 and2026-11-22:
(1)(a) "3% ... deținute o perioadă de până la 3 ani inclusiv";
(1)(b) "1% ... deținute o perioadă mai mare de 3 ani";
(4^1)(a) "valoarea minimă stabilită prin studiul de piață".
Full operative quotes, URL, SHA256, years and conditions: global/owners/RO/IMMOVABLE_REVIEW.md.
This ordinary personal ownership-sale route requires the notarial minimum as a case fact;
it introduces no annual valuation figure or inferred minimum. Rounding: art.66 below. -/
def immovableNat? (j : Lean.Json) (k : String) : Option Int :=
  match j.getObjVal? k with
  | .ok (.num n) => if n.exponent == 0 && decide (numToInt n ≥ 0) then some (numToInt n) else none
  | _ => none

def immovableInput (g : CanonGlobal) (i : Nat) : Lean.Json :=
  ((TaxKernel.K.«disposals».arr g.raw).toList[i]?).getD Lean.Json.null

/-- A stated exact duration of36months is the three-year boundary; calendar-day derivation is outside this route. -/
def immovableRate (months : Int) : Int := if months ≤ 36 then 3 else 1

/- Code66, both2025/2026: "neglijarea fracțiunilor de până la 50 de bani inclusiv";
"majorarea la leu a fracțiunilor ce depășesc 50 de bani".
Official version dates, URL, hashes and scope: global/owners/RO/ROUNDING_REVIEW.md.
The numerator is nonnegative tax in bani, and rounding occurs once per stated transfer. -/
def immovableRoundedTax (numerator : Int) : Int := (numerator + 49) / 100

def immovableAmount (j : Lean.Json) : Except String (Int × Int) :=
  let country := (TaxKernel.K.«country».str j).toUpper
  let right := TaxKernel.K.«roRight».str j
  if (country != "" && country != "RO") || TaxKernel.K.«foreign».bool j then
    .error "foreign situs: Romanian domestic sale rule not applied"
  else if TaxKernel.K.«roBusinessProperty».bool j then .error "business property: personal-sale rule not applied"
  else if TaxKernel.K.«roSpecialTransfer».bool j then .error "special transfer/exemption/procedure: ordinary sale not priced"
  else if right != "" && right != "ownership" then .error "partial property right: valuation and timing not modelled"
  else
    match immovableNat? j "proceeds", immovableNat? j "heldMonths", immovableNat? j "roMinimumValue" with
    | some proceeds, some months, some minimum =>
      let base := max proceeds minimum
      let numerator := base * immovableRate months
      .ok (base, immovableRoundedTax numerator)
    | _, _, _ => .error "proceeds, exact heldMonths and applicable roMinimumValue must be stated nonnegative integers"

def immovableCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  g.disposals.zipIdx.filterMap fun (d, i) =>
    if !d.kind.isRealEstate then none else
    match immovableAmount (immovableInput g i) with
    | .error _ => none
    | .ok (base, due) => some (charge .pit "Impozit pe transferul proprietăților imobiliare" base id (fun _ => due)
        (event := s!"disposal {i + 1}, {g.year}") (onDisposal := true)
        (statute := "Codul fiscal art.111(1)(a)/(b),(4),(4^1)(a): personal ownership sale;3%through three years,1%over;higher of declared value and supplied notarial minimum;both2025/2026;art.66 rounds fractions through50bani down and larger fractions up"))

def immovableNotes (g : CanonGlobal) : List String :=
  if g.entity == .company || !g.disposals.any (·.kind.isRealEstate) then [] else
  ["1100 immovable sales: ordinary personal ownership in Romania assumed unless foreign/business/special facts are stated. heldMonths supplies the exact legal duration in months; acquisition-date/day-boundary determination is not modelled. roMinimumValue must be the applicable official-study value for the same transferred ownership/share and year. Exemptions, partial rights, court/enforcement bases, gifts/inheritances, suspensive conditions, collection and apportionment are not inferred; tax is rounded under art.66; split distinct interests/durations into separate records."]
  ++ g.disposals.zipIdx.filterMap (fun (d, i) =>
    if !d.kind.isRealEstate then none else
    match immovableAmount (immovableInput g i) with
    | .ok _ => none
    | .error why => some s!"1100 immovable disposal {i + 1}: {why} (not computed)")


/- Codul fiscal111(3): "finalizată în termen de 2 ani"; otherwise "un impozit de 1%".
Law170/2026III: "până la data de 30 septembrie 2026 inclusiv" when the two-year deadline
"se împlinește în perioada 14 iulie-30 septembrie 2026".
Norm33(3)(g), ANAFedition throughHG602/2025: "numai activul net imobiliar declarat de succesibili".
Sources, exact quotations, hashes and conditions, both years:
global/owners/RO/SUCCESSION_2025_REVIEW.md andSUCCESSION_REVIEW.md. No taxable base is derived from gross transfer.value. -/
def successionCandidate (j : Lean.Json) : Bool :=
  TaxKernel.K.«kind».str j == "inheritance" && (AssetKind.ofString (TaxKernel.K.«assetKind».str j)).isRealEstate

def successionDate? (j : Lean.Json) (k : String) : Option Nat :=
  match isoYmd? (strField j k) with
  | some (y, m, d) => some (dayOrd y m d)
  | none => none

def successionAmount (g : CanonGlobal) (j : Lean.Json) : Except String (Int × Int) :=
  let country := (TaxKernel.K.«country».str j).toUpper
  let right := TaxKernel.K.«roRight».str j
  if g.year != 2025 && g.year != 2026 then .error "inheritance rule year not supported"
  else if (country != "" && country != "RO") || TaxKernel.K.«foreign».bool j then .error "foreign immovable estate: domestic rule not applied"
  else if TaxKernel.K.«roBusinessProperty».bool j then .error "business property: ordinary personal estate rule not applied"
  else if TaxKernel.K.«roSpecialTransfer».bool j then .error "special succession, partition or supplemental certificate not modelled"
  else if right != "" && right != "ownership" then .error "partial rights in estate: statutory valuation not modelled"
  else
    match successionDate? j "roSuccessionFinalised", successionDate? j "roSuccessionDeadline" with
    | some finalised, some deadline =>
      if finalised / 10000 != g.year then .error "finalisation date outside the model year"
      else if finalised ≤ deadline || (g.year == 2026 && deadline ≥ 20260714 && deadline ≤ 20260930 && finalised ≤ 20260930) then .ok (0, 0)
      else
        match immovableNat? j "roTaxableImmovableEstate" with
        | none => .error "statutory net immovable-estate base must be supplied as roTaxableImmovableEstate"
        | some base => .ok (base, immovableRoundedTax base)
    | _, _ => .error "valid roSuccessionFinalised and independently established roSuccessionDeadline dates required"

def successionCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (TaxKernel.K.«transfers».arr g.raw).toList.zipIdx.filterMap fun (j, i) =>
    if !successionCandidate j then none else
    match successionAmount g j with
    | .error _ => none
    | .ok (base, due) => some (charge .pit "Impozit pe transferul proprietăților imobiliare prin moștenire" base id (fun _ => due)
        (event := s!"inheritance {i + 1}, {g.year}")
        (statute := if g.year == 2025 then "Codul fiscal111(3),(4),(4^1);norm33(3),edition throughHG602/2025:2025ordinary immovable succession,supplied statutory net base,1%after two-year deadline;art.66 rounds fractions through50bani down and larger fractions up" else "Codul fiscal111(3),(4),(4^1);norm33(3):2026ordinary immovable succession, supplied statutory net base,1%after two-year deadline;Law170/2026III temporary extension through30September for deadlines14July-30September;art.66 rounds fractions through50bani down and larger fractions up"))

def successionNotes (g : CanonGlobal) : List String :=
  if g.entity == .company || !(TaxKernel.K.«transfers».arr g.raw).toList.any successionCandidate then [] else
  ["1100 immovable succession: ordinary individual inheritance of Romanian ownership assumed unless foreign/special/right facts are stated. roSuccessionDeadline is the independently established legal two-year deadline; roSuccessionFinalised is legal completion. roTaxableImmovableEstate supplies the correctly valued net immovable base for the relevant interest, including statutory valuations and estate-debt allocation. Calendar derivation, estate valuation, mixed-estate allocation, multiple heirs, vacant succession/partition, supplements, partial rights, court-specific bases, collection are not inferred. Tax is rounded under art.66. The two-year rule applies in2025and2026;Law170/2026III temporary deadline extension applies onlyin2026."]
  ++ (TaxKernel.K.«transfers».arr g.raw).toList.zipIdx.filterMap (fun (j, i) =>
    if !successionCandidate j then none else
    match successionAmount g j with
    | .ok _ => none
    | .error why => some s!"1100 immovable inheritance {i + 1}: {why} (not computed)")

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1100 Impozit pe câștigul din transferul titlurilor de valoare", covers := [],
     run := fun args g prev =>
       p6cgCharges g },
   { name := "1100 Impozit pe transferul proprietăților imobiliare", covers := [],
     run := fun _ g _ => immovableCharges g },
   { name := "1100 Impozit pe transferul proprietăților imobiliare prin moștenire", covers := [],
     run := fun _ g _ => successionCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["RO 1100 Impozit pe câștigul din transferul titlurilor de valoare: PwC WWTS Individual - Income determination, 2025-05-31 (an archived copy) (grade B)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  immovableNotes g ++ successionNotes g
  ++ (if g.disposals.any (fun d => !(d.kind.isShares || d.kind == .bonds || d.kind.isRealEstate)) then ["1100 gains on other assets (business, vehicles, other) not modelled"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard p6cgSecTax (p6cgSecBase [{ kind := .listedShares, proceeds := 150000, cost := 50000, heldMonths := 12 }]) == 10000
#guard p6cgSecBase [{ kind := .listedShares, proceeds := 50000, cost := 150000 }] == 0

end RoGlobal.Capital

-- B6 statute tests: begin (lei; expected values by arithmetic from the anchored rates (RoGlobal/Anchors.lean) and the quoted Codul fiscal articles; not the model's output)
/- Codul fiscal art. 111 (1) (OG 16/2022, unchanged in 2026): 3 % for property held up to 3 years, 1 % above; (4): on the
   higher of the declared value and the notarial minimum; art. 66: fractions of up to 50 bani dropped, larger ones rounded up.
   proceeds 500 000, held 36 months, minimum 400 000: 3 % = 15 000; held 37 months: 1 % = 5 000;
   proceeds 300 000 below the minimum 350 000, held 120 months: 1 % x 350 000 = 3 500;
   proceeds 123 456, held 12 months, minimum 0: 3 % = 3 703,68 -> 3 704. -/
-- provenance: statute (Codul fiscal art. 111 (1), (4), art. 66, via anchor anchor_RoGlobal_Capital_immovableRate)
#guard (RoGlobal.Capital.immovableAmount (Lean.Json.mkObj [("proceeds", 500000), ("heldMonths", 36), ("roMinimumValue", 400000)])).toOption == some (500000, 15000)
#guard (RoGlobal.Capital.immovableAmount (Lean.Json.mkObj [("proceeds", 500000), ("heldMonths", 37), ("roMinimumValue", 400000)])).toOption == some (500000, 5000)
#guard (RoGlobal.Capital.immovableAmount (Lean.Json.mkObj [("proceeds", 300000), ("heldMonths", 120), ("roMinimumValue", 350000)])).toOption == some (350000, 3500)
#guard (RoGlobal.Capital.immovableAmount (Lean.Json.mkObj [("proceeds", 123456), ("heldMonths", 12), ("roMinimumValue", 0)])).toOption == some (123456, 3704)
-- B6 statute tests: end
