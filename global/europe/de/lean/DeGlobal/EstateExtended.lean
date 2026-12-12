import DeGlobal.AssessedEstate
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
Optional initial ordinary assessments from stated acquisition asset values.
ErbStG §§10(1),(5) Nr.3,(6) (2020),13(1) Nr.4c,13a(9),16(1) Nr.2,
19,21(1),(2),28a(1),(2),(8); current and historical2020 official texts read:
https://www.gesetze-im-internet.de/erbstg_1974/__10.html
https://www.gesetze-im-internet.de/erbstg_1974/__13.html
https://www.gesetze-im-internet.de/erbstg_1974/__13a.html
https://www.gesetze-im-internet.de/erbstg_1974/__21.html
https://www.gesetze-im-internet.de/erbstg_1974/__28a.html
https://erbsth.bundesfinanzministerium.de/erbsth/2020/home.html
Business eligibility and the restriction discount are assessed valuation
inputs. The initial §28a assessment supplies no §13c relief; remission requests,
proof, later holding/payroll conditions and later acquisitions are separate.
The foreign stage computes German tax before credit, without inferring payment,
claim or treaty facts. A supplied family-home assessment is conditional on the
statutory requirements; valuation and continued ten-year occupancy are separate.
-/
namespace DeGlobal.EstateExtended
open TaxKernel TaxKernel.Global Lean

def large (r : Json) : Bool := TaxKernel.K.«acquisitionScope».str r == "beforeRemission28a"

def supported (r : Json) : Bool :=
  TaxKernel.K.«kind».str r == "inheritance" && TaxKernel.K.«relation».str r == "child" &&
  if large r then
    TaxKernel.K.«eligibleBusinessValue».int r (-1) > 26000000 &&
    TaxKernel.K.«noneligibleBusinessValue».int r (-1) >= 0 &&
    TaxKernel.K.«cash».int r (-1) >= 0 && TaxKernel.K.«associatedBusinessDebt».int r (-1) >= 0 &&
    TaxKernel.K.«associatedBusinessDebt».int r 0 <= TaxKernel.K.«eligibleBusinessValue».int r 0 + TaxKernel.K.«noneligibleBusinessValue».int r 0 &&
    TaxKernel.K.«assessedPreDiscountPercent».int r (-1) >= 0 && TaxKernel.K.«assessedPreDiscountPercent».int r 0 <= 30 &&
    divR .down (TaxKernel.K.«eligibleBusinessValue».int r 0 * (100 - TaxKernel.K.«assessedPreDiscountPercent».int r 0)) 100 > 26000000
  else
    TaxKernel.K.«acquisitionScope».str r == "beforeForeignCredit21" &&
    TaxKernel.K.«domesticPropertyValue».int r 0 >= 0 && TaxKernel.K.«foreignPropertyValue».int r 0 >= 0 &&
    TaxKernel.K.«foreignFamilyHomeValue».int r 0 >= 0 && TaxKernel.K.«cash».int r 0 >= 0 &&
    TaxKernel.K.«claimedCompulsoryShare».int r 0 >= 0 &&
    (TaxKernel.K.«foreignFamilyHomeValue».int r 0 == 0 || TaxKernel.K.«qualifiedChildFamilyHomeAssessment».bool r false)

def eligibleValue (r : Json) : Int :=
  divR .down (pos (TaxKernel.K.«eligibleBusinessValue».int r) * (100 - TaxKernel.K.«assessedPreDiscountPercent».int r 0)) 100

def companyValue (r : Json) : Int :=
  pos (TaxKernel.K.«eligibleBusinessValue».int r) + pos (TaxKernel.K.«noneligibleBusinessValue».int r)

def companyDebtDeduction (r : Json) : Int :=
  let total := companyValue r
  if total == 0 then 0 else divR .down
    (pos (TaxKernel.K.«associatedBusinessDebt».int r) * (eligibleValue r + pos (TaxKernel.K.«noneligibleBusinessValue».int r))) total

def eligibleDebtDeduction (r : Json) : Int :=
  let total := companyValue r
  if total == 0 then 0 else divR .down
    (pos (TaxKernel.K.«associatedBusinessDebt».int r) * eligibleValue r) total

def foreignTaxableAssets (r : Json) : Int := pos (TaxKernel.K.«foreignPropertyValue».int r)

def totalTaxableAssets (r : Json) : Int :=
  pos (TaxKernel.K.«domesticPropertyValue».int r) + foreignTaxableAssets r + pos (TaxKernel.K.«cash».int r)

def costs (raw r : Json) : Int :=
  max (if TaxKernel.K.«deEstateLawYear».int raw 2025 == 2020 then 10300 else 15000)
    (pos (TaxKernel.K.«acquisitionExpenses».int r))

def netAcquisition (r : Json) : Int :=
  if large r then pos (eligibleValue r + pos (TaxKernel.K.«noneligibleBusinessValue».int r) + pos (TaxKernel.K.«cash».int r) - companyDebtDeduction r)
  else pos (totalTaxableAssets r - pos (TaxKernel.K.«claimedCompulsoryShare».int r))

def taxable (raw r : Json) : Int :=
  toMultiple .down 100 (pos (netAcquisition r - costs raw r - 400000))

def tax (raw r : Json) : Int := AssessedEstate.tax 1 (taxable raw r)

def eligibleNet (r : Json) : Int := pos (eligibleValue r - eligibleDebtDeduction r)

def eligibleTax (raw r : Json) : Int :=
  let total := netAcquisition r
  if total == 0 then 0 else divR .down (tax raw r * eligibleNet r) total

def availableAssets (raw r : Json) : Int :=
  let total := companyValue r
  let otherDebt := if total == 0 then 0 else divR .down
    (pos (TaxKernel.K.«associatedBusinessDebt».int r) * pos (TaxKernel.K.«noneligibleBusinessValue».int r)) total
  divR .down
    (pos (TaxKernel.K.«noneligibleBusinessValue».int r + TaxKernel.K.«cash».int r - otherDebt - costs raw r) + pos (TaxKernel.K.«ownNoneligibleValue».int r)) 2

def component (raw r : Json) : Option Int :=
  let rr := match r with
    | .obj fields => Json.mkObj ((fields.toList.filter (fun p => p.1 != "kind")) ++ [("kind",toJson "inheritance")])
    | _ => r
  if !supported rr then none else
    match TaxKernel.K.«kind».str r with
    | "largeEstateNet10" => if large rr then some (netAcquisition rr) else none
    | "largeEstateEligibleNet28a" => if large rr then some (eligibleNet rr) else none
    | "largeEstateEligibleTax28a" => if large rr then some (eligibleTax raw rr) else none
    | "largeEstateAvailable28a" | "largeEstateRemission28a" =>
      if !large rr || TaxKernel.K.«ownNoneligibleValue».int rr (-1) < 0 then none else
        if TaxKernel.K.«kind».str r == "largeEstateAvailable28a" then some (availableAssets raw rr)
        else some (pos (eligibleTax raw rr - availableAssets raw rr))
    | "foreignCreditLimit21" =>
      let total := totalTaxableAssets rr
      if large rr || total == 0 then none else some (divR .down (tax raw rr * foreignTaxableAssets rr) total)
    | "foreignTaxAfterFullCreditLimit21" =>
      let total := totalTaxableAssets rr
      if large rr || total == 0 then none else some (divR .down (tax raw rr * (total - foreignTaxableAssets rr)) total)
    | _ => none

def enabled (g : CanonGlobal) : Bool :=
  g.year == 2025 && TaxKernel.K.«deEstateExtendedFacts».bool g.raw false &&
  (TaxKernel.K.«deEstateLawYear».int g.raw 2025 == 2020 || TaxKernel.K.«deEstateLawYear».int g.raw 2025 == 2025) &&
  !g.transfers.isEmpty && g.transfers.all (fun t => t.kind == .inheritance && t.prior.isEmpty) &&
  (TaxKernel.K.«transfers».arr g.raw).all supported

def charges (g : CanonGlobal) : List Charge :=
  g.transfers.zipIdx.map fun (t,k) =>
    let r := (TaxKernel.K.«transfers».arr g.raw).getD k Json.null
    charge .estate "Erbschaftsteuer" t.value (fun _ => taxable g.raw r) (AssessedEstate.tax 1)
      (event := s!"inheritance {k+1}")
      (statute := if large r then
        s!"ErbStG §§10(1),(5) Nr.3,(6) (2020),13a(9),16(1) Nr.2,19,28a(1),(8); legal year {TaxKernel.K.«deEstateLawYear».int g.raw 2025}; assessed business eligibility/restriction discount; initial ordinary assessment before remission and §17 support"
        else s!"ErbStG §§10(1),(5) Nr.2/Nr.3,13(1) Nr.4c,16(1) Nr.2,19,21; legal year {TaxKernel.K.«deEstateLawYear».int g.raw 2025}; stated property/cash/compulsory-share facts; conditional family-home assessment; ordinary assessment before foreign credit and §17 support")

end DeGlobal.EstateExtended
