import TaxKernel.Global2

/- Official held Acts2024/1837 arts1/4a/7/9/14/15/17 and2024/295
arts2(4)a/6/7/7a/9(17); Regulation2023/1226 section2; Ordynacja
2025/111 art63(1). Read2026-11-26. URLs:
https://api.sejm.gov.pl/eli/acts/DU/2024/1837/text.pdf
https://api.sejm.gov.pl/eli/acts/DU/2023/1226/text.pdf
https://api.sejm.gov.pl/eli/acts/DU/2024/295/text.pdf
https://api.sejm.gov.pl/eli/acts/DU/2025/111/text.pdf
Only supplied complete2025July1 cash/group/exemption facts or one
Polish dwelling transaction with VAT/first-dwelling/sixth-dwelling
classification and confirmed qualifications. Eligibility, valuation,
earlier acquisitions and later amendment history are not inferred.
Existing default and income-only envelopes are retained.
-/
namespace PlGlobal.OtherTaxes2025
open Lean TaxKernel TaxKernel.Global

def common (g : CanonGlobal) : Bool :=
  g.year == 2025 && g.entity == .household && strField g.raw "date" == "2025-07-01" &&
    boolField g.raw "plOtherTaxCompleteFacts" && boolField g.raw "plOtherTaxRules2025Confirmed" &&
    g.assets.isEmpty && g.disposals.isEmpty

def group (g : CanonGlobal) : Int := intField g.raw "plTaxGroupConfirmed" (-1)

def estateEnabled (g : CanonGlobal) : Bool :=
  common g && g.purchases.isEmpty && g.transfers.length == 1 &&
    boolField g.raw "plCashTransferOnlyConfirmed" && boolField g.raw "plTransferPolishScopeConfirmed" &&
    boolField g.raw "plTransferCleanValueConfirmed" && boolField g.raw "plTransferNoEarlierAcquisitionsConfirmed" &&
    boolField g.raw "plTransferNoOtherReliefsConfirmed" && boolField g.raw "plTransferNoArticle15DisclosureRateConfirmed" &&
    boolField g.raw "plStatutoryRelationshipClassVerified" && boolField g.raw "plArticle4aExemptionStatusConfirmed" &&
    decide (0 <= group g && group g <= 2) &&
    g.transfers.all (fun t => t.prior.isEmpty && t.homeValue == 0 && t.businessValue == 0 &&
      (t.assessed < 0 || t.assessed == t.value) &&
      (([.spouse, .child, .grandchild, .parent, .sibling] : List Relation).contains t.relation &&
        group g == 0 && !boolField g.raw "plArticle4aFullConditionsConfirmed" ||
       t.relation == .otherRelative && group g != 1 && !boolField g.raw "plArticle4aFullConditionsConfirmed"))

def allowance (g : CanonGlobal) : Int :=
  if group g == 0 then 36120 else if group g == 1 then 27090 else 5733

def taxable (g : CanonGlobal) : Int :=
  match g.transfers.head? with | none => 0 | some t => pos (t.statutoryValue - allowance g)

def cents (cls : Int) (b : Int) : Int :=
  if cls == 0 then
    if b <= 11833 then b * 3 else if b <= 23665 then 35500 + (b - 11833) * 5
    else 94660 + (b - 23665) * 7
  else if cls == 1 then
    if b <= 11833 then b * 7 else if b <= 23665 then 82840 + (b - 11833) * 9
    else 189330 + (b - 23665) * 12
  else
    if b <= 11833 then b * 12 else if b <= 23665 then 142000 + (b - 11833) * 16
    else 331320 + (b - 23665) * 20

def estateAmount (g : CanonGlobal) : Int := (cents (group g) (taxable g) + 50) / 100

def pccEnabled (g : CanonGlobal) : Bool :=
  let cl := strField g.raw "plPccClassConfirmed"
  common g && g.transfers.isEmpty && g.purchases.length == 1 &&
    boolField g.raw "plPccOneDwellingCompleteFacts" && boolField g.raw "plPccFullInterestConfirmed" &&
    boolField g.raw "plPccMarketValueConfirmed" && boolField g.raw "plPccPolishLocationConfirmed" &&
    boolField g.raw "plPccNoOtherReliefsConfirmed" && g.purchases.all (fun p => p.kind == .home) &&
    ((cl == "vat_taxed" && boolField g.raw "plPccVatTaxedConfirmed" &&
      !boolField g.raw "plPccArticle7aSameLandSixthOrLaterConfirmed") ||
     (cl == "article7a_sixth" && boolField g.raw "plPccVatTaxedConfirmed" &&
      boolField g.raw "plPccArticle7aSameLandSixthOrLaterConfirmed") ||
     (cl == "first_dwelling" && !boolField g.raw "plPccVatTaxedConfirmed" &&
      boolField g.raw "plPccArticle9Point17AllBuyersQualifiedConfirmed"))

def pccAmount (g : CanonGlobal) : Int :=
  match g.purchases.head? with
  | none => 0
  | some p => if strField g.raw "plPccClassConfirmed" == "article7a_sixth" then
      (pos p.price * 6 + 50) / 100 else 0

def family (f : Family) : Family :=
  { f with run := fun args g prev => (f.run args g prev).map fun c =>
      if c.oecd == .estate && estateEnabled g then
        { c with
          relieved := taxable g, gross := estateAmount g, credit := 0, due := estateAmount g,
          statute := "Act2024/1837arts4a(3)/9/14/15/17;Reg2023/1226section2;Ordynacja63(1);confirmed2025July1cash/class/art4a-status; https://api.sejm.gov.pl/eli/acts/DU/2024/1837/text.pdf" }
      else if c.oecd == .transactions && pccEnabled g then
        { c with
          relieved := if strField g.raw "plPccClassConfirmed" == "article7a_sixth" then c.base else 0,
          gross := pccAmount g, credit := 0, due := pccAmount g,
          statute := "PCCAct2024/295arts2(4)a/6/7/7a/9(17);Ordynacja63(1);confirmed2025July1dwelling/VAT/sixth/first-dwelling; https://api.sejm.gov.pl/eli/acts/DU/2024/295/text.pdf" }
      else c }

def note (g : CanonGlobal) (s : String) : String :=
  if estateEnabled g && s.startsWith "4300 art. 4a exemption assumes" then
    "4300: clean value, statutory group and art4a status supplied; earlier acquisitions and other reliefs not evaluated"
  else if pccEnabled g && s.startsWith "sales subject to VAT" then
    "4400: transaction value, class and qualification supplied; other transactions and reliefs not evaluated"
  else s

def select (dm : DatedModel) (lawDate : Option String) (line : String) : DatedModel :=
  match Json.parse line >>= parseGlobal with
  | .error _ => dm
  | .ok g =>
    let w := lineWhen lawDate g
    if w.year == 2025 && w.eventYear == 2025 && (estateEnabled g || pccEnabled g) then
      let m : GlobalModel := { dm.base with
        families := dm.base.families.map family,
        unsupported := fun args g => (dm.base.unsupported args g).map (note g) }
      { dm with base := m }
    else dm
end PlGlobal.OtherTaxes2025
