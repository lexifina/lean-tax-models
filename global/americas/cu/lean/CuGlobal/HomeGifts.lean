import CuGlobal.Pit
import TaxKernel.Global2.TransferX

/-!
Cuba: gifts of a whole registered dwelling received by a natural person.
Ley113 arts196,199(b),203,205(a); 2025 Ley174art90.1; 2026 Ley181art74.1.
Art205(a): "con el cuatro por ciento (4 %) sobre el valor ... que se adquiera".
Art203: gift base "valor referencial mínimo", except blood relatives through
"cuarto grado de consanguinidad": "valor actualizado de estos bienes".
Transfer.assessed supplies that STATUTORY value, selected according to the legal
relationship rule; market value is not substituted and valuation is not estimated.
Sources, year evidence and conditions: CU-04, SOURCES.json.
-/
namespace CuGlobal.HomeGifts
open TaxKernel TaxKernel.Global AmerCommon Lean

def name : String := "Impuesto sobre Transmisión de Bienes (donación de vivienda)"

def rawTransfer (g : CanonGlobal) (i : Nat) : Json :=
  (arrField g.raw "transfers").toList.getD i Json.null

def issue (g : CanonGlobal) (t : Transfer) (x : TransferX) (j : Json) : Option String :=
  if x.assetKind != some .home then
    some "asset class outside a whole dwelling gift; not modelled"
  else if g.entity != .household || t.relation == .charity then
    some "recipient class outside a natural-person dwelling gift; not modelled"
  else if !(["", "spouse", "child", "grandchild", "parent", "sibling", "nieceNephew", "otherRelative", "unrelated"].contains (strField j "relation")) then
    some "unrecognised relationship; statutory valuation class not established"
  else if boolField j "foreign" || (!(strField j "sourceCountry").isEmpty && (strField j "sourceCountry").toUpper != "CU") || intField j "foreignTaxPaid" != 0 then
    some "foreign property or foreign tax credit; not modelled"
  else if t.assessed < 0 then
    some "statutory dwelling value (assessed) absent; reference minimum or authority-updated value required by Ley113 art203"
  else if x.realPropertyValue >= 0 && x.realPropertyValue != t.assessed then
    some "partial/mixed property value conflicts with the whole dwelling classification; not modelled"
  else none

def statute (g : CanonGlobal) : String :=
  "Ley113 arts196,199(b),203,205(a): 4% of supplied statutory gift value; " ++
  (if g.year == 2026 then "Ley181 (2026) art74.1" else "Ley174 (2025) art90.1")

def charges (g : CanonGlobal) : List Charge :=
  (transfersX g).zipIdx.flatMap fun ((t, x), i) =>
    if t.kind != .gift || (issue g t x (rawTransfer g i)).isSome then []
    else [charge .estate name t.value (fun _ => t.assessed)
      (fun b => divR .down (400 * pos b) BP) (event := s!"gift {i + 1}") (statute := statute g)]

def unsupported (g : CanonGlobal) : List String :=
  if g.entity == .company then
    (arrField g.raw "transfers").toList.zipIdx.flatMap fun (j, i) =>
      if strField j "kind" != "gift" || strField j "assetKind" == "vehicle" then []
      else [s!"4300 gift {i + 1}: recipient class outside a natural-person dwelling gift; not computed"]
  else (transfersX g).zipIdx.flatMap fun ((t, x), i) =>
    if t.kind != .gift || x.assetKind == some .vehicle then []
    else match issue g t x (rawTransfer g i) with
      | none => []
      | some why => [s!"4300 gift {i + 1}: {why}; not computed"]

end CuGlobal.HomeGifts
