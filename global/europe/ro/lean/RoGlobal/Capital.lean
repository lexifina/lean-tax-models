import RoGlobal.Pit

/-!
# RO 2025: Capital family not reached (incomplete)

* 1100 Gains of individuals on shares and property (disposals) (Codul fiscal art. 94-97 (câștiguri din transferul titlurilor de valoare), art. 111): tried the gains provisions were not read (the 1.x model may tax the household's own `capitalGains`; the extra disposals are not routed); would unlock: the act's gains articles as in force 2025 (holding periods, main-home exemption, rate or routing into the 1.x model)


## 1100 Impozit pe câștigul din transferul titlurilor de valoare
Source: PwC Worldwide Tax Summaries, Romania, Individual - Income determination, accessed 2025-05-31 (archived copy).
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
Hashes, operative text and annual-regime conditions-/
def p6cgSecTax (b : Int) (year : Nat := 2025) : Int :=
  (Schedule.flat (if year == 2026 then 1600 else 1000)).tax {} b
/-- Fiscal Code art. 58, both 2025 and 2026: "persoanele fizice rezidente"
(and the listed nonresident natural persons) are the taxpayers under Title IV.
Companies are outside this personal-income family; their supplied profit is handled
under Title II (art. 13 and 19). Official text: legislatie.just.ro/Public/DetaliiDocument/171282;

Source versions, hashes and conditions:, entity scope. -/
def p6cgCharges (g : CanonGlobal) (year : Nat := 2025) : List Charge :=
  if g.entity == .company || g.disposals.isEmpty then [] else
  [charge .pit "Impozit pe câștigul din transferul titlurilor de valoare (securities)" (isum ((g.disposals.filter p6cgSecSel).map (·.gain))) (fun _ => p6cgSecBase g.disposals) (fun _ => p6cgSecTax (p6cgSecBase g.disposals) year) (event := "disposals " ++ toString year) (statute := if year == 2026 then "Codul fiscal art. 96, 119, 123 (1^2): 16% annual assessment for 2026; Legea 239/2025 XII(16), XIII(2)(b)" else "Codul fiscal art. 94-96 (10 % for 2025)")]


/- Codul fiscal art.111, official held versions2025-11-25 and2026-11-22:
(1)(a) "3% ... deținute o perioadă de până la 3 ani inclusiv";
(1)(b) "1% ... deținute o perioadă mai mare de 3 ani";
(4^1)(a) "valoarea minimă stabilită prin studiul de piață".
Full operative quotes, URL, SHA256, years and conditions
This ordinary personal ownership-sale route requires the notarial minimum as a case fact;
it introduces no annual valuation figure, inferred minimum or rounding rule. -/
def immovableNat? (j : Lean.Json) (k : String) : Option Int :=
  match j.getObjVal? k with
  | .ok (.num n) => if n.exponent == 0 && decide (numToInt n ≥ 0) then some (numToInt n) else none
  | _ => none

def immovableInput (g : CanonGlobal) (i : Nat) : Lean.Json :=
  ((arrField g.raw "disposals").toList[i]?).getD Lean.Json.null

/-- A stated exact duration of36months is the three-year boundary; calendar-day derivation is outside this route. -/
def immovableRate (months : Int) : Int := if months ≤ 36 then 3 else 1

def immovableAmount (j : Lean.Json) : Except String (Int × Int) :=
  let country := (strField j "country").toUpper
  let right := strField j "roRight"
  if (country != "" && country != "RO") || boolField j "foreign" then
    .error "foreign situs: Romanian domestic sale rule not applied"
  else if boolField j "roBusinessProperty" then .error "business property: personal-sale rule not applied"
  else if boolField j "roSpecialTransfer" then .error "special transfer/exemption/procedure: ordinary sale not priced"
  else if right != "" && right != "ownership" then .error "partial property right: valuation and timing not modelled"
  else
    match immovableNat? j "proceeds", immovableNat? j "heldMonths", immovableNat? j "roMinimumValue" with
    | some proceeds, some months, some minimum =>
      let base := max proceeds minimum
      let numerator := base * immovableRate months
      if numerator % 100 != 0 then .error "whole-RON rounding rule unread: fractional result not priced"
      else .ok (base, numerator / 100)
    | _, _, _ => .error "proceeds, exact heldMonths and applicable roMinimumValue must be stated nonnegative integers"

def immovableCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  g.disposals.zipIdx.filterMap fun (d, i) =>
    if !d.kind.isRealEstate then none else
    match immovableAmount (immovableInput g i) with
    | .error _ => none
    | .ok (base, due) => some (charge .pit "Impozit pe transferul proprietăților imobiliare" base id (fun _ => due)
        (event := s!"disposal {i + 1}, {g.year}")
        (statute := "Codul fiscal art.111(1)(a)/(b),(4),(4^1)(a): personal ownership sale;3%through three years,1%over;higher of declared value and supplied notarial minimum;both2025/2026"))

def immovableNotes (g : CanonGlobal) : List String :=
  if g.entity == .company || !g.disposals.any (·.kind.isRealEstate) then [] else
  ["1100 immovable sales: ordinary personal ownership in Romania assumed unless foreign/business/special facts are stated. heldMonths supplies the exact legal duration in months; acquisition-date/day-boundary determination is not modelled. roMinimumValue must be the applicable official-study value for the same transferred ownership/share and year. Exemptions, partial rights, court/enforcement bases, gifts/inheritances, suspensive conditions, collection, apportionment and rounding are not inferred; split distinct interests/durations into separate records."]
  ++ g.disposals.zipIdx.filterMap (fun (d, i) =>
    if !d.kind.isRealEstate then none else
    match immovableAmount (immovableInput g i) with
    | .ok _ => none
    | .error why => some s!"1100 immovable disposal {i + 1}: {why} (not computed)")

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1100 Impozit pe câștigul din transferul titlurilor de valoare", covers := [],
     run := fun args g prev =>
       p6cgCharges g },
   { name := "1100 Impozit pe transferul proprietăților imobiliare", covers := [],
     run := fun _ g _ => immovableCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["RO 1100 Impozit pe câștigul din transferul titlurilor de valoare: PwC WWTS Individual - Income determination, 2025-05-31 (archived copy)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  immovableNotes g
  ++ (if g.disposals.any (fun d => !(d.kind.isShares || d.kind == .bonds || d.kind.isRealEstate)) then ["1100 gains on other assets (business, vehicles, other) not modelled"] else [])

#guard p6cgSecTax (p6cgSecBase [{ kind := .listedShares, proceeds := 150000, cost := 50000, heldMonths := 12 }]) == 10000
#guard p6cgSecBase [{ kind := .listedShares, proceeds := 50000, cost := 150000 }] == 0

end RoGlobal.Capital
