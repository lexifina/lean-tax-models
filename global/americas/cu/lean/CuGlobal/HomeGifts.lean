import CuGlobal.Pit
import TaxKernel.Global2.TransferX
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
Cuba: gifts of a whole registered dwelling received by a natural person.
Ley113 arts196,199(b),203,205(a); 2025 Ley174art90.1; 2026 Ley181art74.1.
Art205(a): "con el cuatro por ciento (4 %) sobre el valor ... que se adquiera".
Art203: gift base "valor referencial mínimo", except blood relatives through
"cuarto grado de consanguinidad": "valor actualizado de estos bienes".
Transfer.assessed supplies that STATUTORY value, selected according to the legal
relationship rule; market value is not substituted and valuation is not estimated.
Sources, year evidence and conditions: owners/CU/FIXES.md CU-04, SOURCES.json.
-/
namespace CuGlobal.HomeGifts
open TaxKernel TaxKernel.Global AmerCommon Lean

def name : String := "Impuesto sobre Transmisión de Bienes (donación de vivienda)"

def rawTransfer (g : CanonGlobal) (i : Nat) : Json :=
  (TaxKernel.K.«transfers».arr g.raw).toList.getD i Json.null

/-- model review, 2 Dec 2026 (key request CU transfers[].byNotarialDeed; X-39193102, X-1c0717e3). Ley 113 art. 196, 197 a),
199 b), 205 a): a gift of movables or rights (deposits, participations) is a taxed transmisión when it is «sujeto a
registro público, escritura notarial» or disposed by resolution: 4 % of the value acquired. The line states it with
`byNotarialDeed` or `registered` true on the transfer; without it such a gift stays outside the tax. -/
def deedGift (x : TransferX) (j : Json) : Bool :=
  x.assetKind != some .home && x.assetKind != some .vehicle && (TaxKernel.K.«byNotarialDeed».bool j || TaxKernel.K.«registered».bool j)

def issue (g : CanonGlobal) (t : Transfer) (x : TransferX) (j : Json) : Option String :=
  if x.assetKind != some .home && !deedGift x j then
    some "asset class outside a whole dwelling gift; not modelled"
  else if g.entity != .household || t.relation == .charity then
    some "recipient class outside a natural-person dwelling gift; not modelled"
  else if !(["", "spouse", "child", "grandchild", "parent", "sibling", "nieceNephew", "otherRelative", "unrelated"].contains (TaxKernel.K.«relation».str j)) then
    some "unrecognised relationship; statutory valuation class not established"
  else if TaxKernel.K.«foreign».bool j || (!(TaxKernel.K.«sourceCountry».str j).isEmpty && (TaxKernel.K.«sourceCountry».str j).toUpper != "CU") || TaxKernel.K.«foreignTaxPaid».int j != 0 then
    some "foreign property or foreign tax credit; not modelled"
  else if deedGift x j then none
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
    else if deedGift x (rawTransfer g i) then
      [charge .estate "Impuesto sobre Transmisión de Bienes (donación por escritura notarial o sujeta a registro)" t.value id
        (fun b => divR .down (400 * pos b) BP) (event := s!"gift {i + 1}")
        (statute := "Ley 113 arts. 196, 197 a), 199 b), 205 a): 4 % of the value of the property or right acquired")]
    else [charge .estate name t.value (fun _ => t.assessed)
      (fun b => divR .down (400 * pos b) BP) (event := s!"gift {i + 1}") (statute := statute g)]

def unsupported (g : CanonGlobal) : List String :=
  if g.entity == .company then
    (TaxKernel.K.«transfers».arr g.raw).toList.zipIdx.flatMap fun (j, i) =>
      if TaxKernel.K.«kind».str j != "gift" || TaxKernel.K.«assetKind».str j == "vehicle" then []
      else [s!"4300 gift {i + 1}: recipient class outside a natural-person dwelling gift; not computed"]
  else (transfersX g).zipIdx.flatMap fun ((t, x), i) =>
    if t.kind != .gift || x.assetKind == some .vehicle then []
    else match issue g t x (rawTransfer g i) with
      | none => []
      | some why => [s!"4300 gift {i + 1}: {why}; not computed"]

end CuGlobal.HomeGifts
