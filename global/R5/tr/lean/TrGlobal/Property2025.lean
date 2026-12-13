import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TrGlobal.FamilyIds

/- Emlak Vergisi Kanunu 1319 articles7/8,17/18 and29(4), actual held
official Mevzuat PDF read; 2025 tax year and supplied assessment facts.
https://www.mevzuat.gov.tr/mevzuatmetin/1.4.1319.pdf
Residential buildings and arazi: 1 per mille; other buildings: 2;
arsa: 3. Metropolitan municipal areas double these rates.
Article29 ignores fractions below TRY1000 in the assessed value and
below TRY1 in the tax. Only one full-year/full-interest household object
with confirmed classification, value, no other exemptions/reductions,
article16 municipal-land aggregate and no new-building minimum is represented.
Valuation, eligibility, municipality and later amendments need review.
For 2026 land/plots only, Law 1319 arts. 17–18 and 29(4) as held in the
Mevzuat Bilgi Sistemi consolidation created 2/1/2026 apply to a stated,
confirmed 2026 tax value after provisional art. 23 (Law 7566 art. 10).
The input explicitly confirms the post-transition value; no valuation is
calculated here. The Turkish location, responsible taxpayer and location within municipal
boundaries are explicit facts. The local metropolitan status is also explicit.
Residential values are below the 2025 valuable-dwelling threshold; that
existing separate computation and all other families are preserved.
-/
namespace TrGlobal.Property2025
open Lean TaxKernel TaxKernel.Global

def propertyClass (g : CanonGlobal) : String := TaxKernel.K.«trPropertyClassConfirmed».str g.raw

/- Art. 16: "arazisinin (arsalar hariç) toplam vergi değerinin 10.000 Türk
Lirası Arazi Vergisinden müstesnadır"; "mükellef ile eş ve velayet altındaki
çocuklara ait arazi değerleri toplu olarak nazara alınır". The input
confirms this household's complete aggregate in one municipality and the
statutory TRY 10,000 amount for the tax year. -/
def article16Ready (g : CanonGlobal) : Bool :=
  g.household.adults.length == 1 && !g.household.married &&
    g.household.children.isEmpty &&
    TaxKernel.K.«trPropertyWithinMunicipalityConfirmed».bool g.raw &&
    TaxKernel.K.«trPropertyArticle16MunicipalAggregateConfirmed».bool g.raw &&
    TaxKernel.K.«trPropertyArticle16Threshold10000Confirmed».bool g.raw

/- Q16 (2026-11-27): art. 16 exempts TRY 10,000 of the TOTAL tax value of a taxpayer's arazi in one municipality
(with the spouse's and the children's), so it is given once, not per parcel. An input that states
`trLandNoArticle16ReliefConfirmed` (the amount is not available to this parcel) and does not claim the aggregate is
taxed on the whole value at the art. 18 rate; it needs none of the art. 16 confirmations. -/
def noArticle16Relief (g : CanonGlobal) : Bool :=
  TaxKernel.K.«trLandNoArticle16ReliefConfirmed».bool g.raw &&
    !TaxKernel.K.«trPropertyArticle16MunicipalAggregateConfirmed».bool g.raw

def enabled (g : CanonGlobal) : Bool :=
  let d := TaxKernel.K.«date».str g.raw
  let v := TaxKernel.K.«trPropertyValueBeforeRoundingConfirmed».int g.raw (-1)
  let cl := propertyClass g
  let kind := if cl == "residential" then AssetKind.home else if cl == "other_building" then .realEstate else .land
  g.year == 2025 && g.entity == .household && g.assets.length == 1 &&
    g.purchases.isEmpty && g.transfers.isEmpty && g.disposals.isEmpty &&
    (dateKey? d).isSome && decide ("2025-01-01" <= d && d <= "2025-12-31") &&
    -- EVK art.42 and Series86 art.5: the value threshold concerns dwellings.
    -- Ordinary nonresidential tax under arts.8,17,18 continues above it.
    0 <= v && (cl != "residential" || v < 15709000) &&
    (cl == "residential" || cl == "other_building" || cl == "arazi" || cl == "arsa") &&
    g.assets.all (fun a => a.kind == kind && a.assessed == v && a.person == 0) &&
    (g.raw.getObjValAs? Bool "metropolitan").isOk &&
    TaxKernel.K.«trOtherTaxCompleteFacts».bool g.raw && TaxKernel.K.«trOtherTaxRules2025Confirmed».bool g.raw &&
    TaxKernel.K.«trPropertyNoOtherReliefsConfirmed».bool g.raw &&
    TaxKernel.K.«trPropertyFullYearFullInterestConfirmed».bool g.raw &&
    TaxKernel.K.«trPropertyNoNewBuildingMinimumConfirmed».bool g.raw &&
    (cl != "arazi" || article16Ready g || noArticle16Relief g)

/- 2026, municipal land tax. Art. 18: "Arazi vergisinin oranı binde bir,
arsalarda ise binde üçtür" and "büyük şehir belediye sınırları ve mücavir
alanlar içinde % 100 artırımlı". Art. 29(4): "Vergi değerinin hesabında bin
liraya, verginin hesaplanmasında ise bir liraya kadar olan kesirler dikkate
alınmaz." Provisional art. 23 (Law 7566 art. 10) caps the 2026 tax value
against the 2025 value; this input must already reflect that cap.
Art. 12: "Türkiye sınırları içinde bulunan arazi ve arsalar"; art. 13:
"arazinin maliki, varsa intifa hakkı sahibi"; art. 14(g) exempts
"Belediye ve mücavir alan sınırları dışında bulunan arazi" subject to its
stated exceptions. This narrow branch requires an in-municipality parcel. -/
def enabled26 (g : CanonGlobal) : Bool :=
  let d := TaxKernel.K.«date».str g.raw
  let v := TaxKernel.K.«trPropertyValueBeforeRoundingConfirmed».int g.raw (-1)
  let cl := propertyClass g
  g.year == 2026 && g.entity == .household && g.assets.length == 1 &&
    g.purchases.isEmpty && g.transfers.isEmpty && g.disposals.isEmpty &&
    (dateKey? d).isSome && decide ("2026-01-01" <= d && d <= "2026-12-31") &&
    0 <= v && (cl == "arazi" || cl == "arsa") &&
    g.assets.all (fun a => a.kind == .land && a.assessed == v && a.person == 0) &&
    (g.raw.getObjValAs? Bool "metropolitan").isOk &&
    TaxKernel.K.«trOtherTaxCompleteFacts».bool g.raw && TaxKernel.K.«trOtherTaxRules2026Confirmed».bool g.raw &&
    TaxKernel.K.«trProperty2026ValueAfterTransitionConfirmed».bool g.raw &&
    TaxKernel.K.«trPropertyLocatedInTurkeyConfirmed».bool g.raw &&
    TaxKernel.K.«trPropertyWithinMunicipalityConfirmed».bool g.raw &&
    TaxKernel.K.«trProperty2026TaxpayerConfirmed».bool g.raw &&
    TaxKernel.K.«trPropertyNoOtherReliefsConfirmed».bool g.raw &&
    TaxKernel.K.«trPropertyFullYearFullInterestConfirmed».bool g.raw &&
    (cl != "arazi" || article16Ready g || noArticle16Relief g)

def base (g : CanonGlobal) : Int :=
  (pos (TaxKernel.K.«trPropertyValueBeforeRoundingConfirmed».int g.raw) / 1000) * 1000

/- Art. 16: "arazisinin (arsalar hariç) toplam vergi değerinin 10.000 Türk
Lirası Arazi Vergisinden müstesnadır"; the confirmed one-parcel amount is
TRY 10,000 in 2025 and 2026. -/
def taxableBase (g : CanonGlobal) : Int :=
  if propertyClass g == "arazi" && !noArticle16Relief g then max 0 (base g - 10000) else base g

def amount (g : CanonGlobal) : Int :=
  let cl := propertyClass g
  let bp := if cl == "arsa" then 30 else if cl == "other_building" then 20 else 10
  divR .down (taxableBase g * bp * (if TaxKernel.K.«metropolitan».bool g.raw then 2 else 1)) BP

def statute : String := "EVK1319articles7/8,17/18,29(4); confirmed2025classification/metropolitan/wholeinterest/nootherreliefs;1000TRYassessment/1TRYtaxfractionsignored; https://www.mevzuat.gov.tr/mevzuatmetin/1.4.1319.pdf"

def statute26 : String := "EVK 1319 arts. 12-18, 29(4), provisional art. 23 (Law 7566 art. 10); confirmed 2026 Turkish in-municipality parcel, liable taxpayer, post-transition tax value, full interest/year and municipal status; https://www.mevzuat.gov.tr/mevzuatmetin/1.4.1319.pdf"

def familyWith (citation : String) (f : Family) : Family :=
  { f with run := fun args g prev =>
      let cs := f.run args g prev
      let landCitation := if propertyClass g == "arazi" && !noArticle16Relief g then
        citation ++ "; EVK1319 art.16 confirmed municipal aggregate/TRY10000 exemption" else citation
      if propertyClass g == "arazi" || propertyClass g == "arsa" then
        cs ++ [charge .propertyRecurrent "Emlak vergisi (arazi/arsa)"
          (TaxKernel.K.«trPropertyValueBeforeRoundingConfirmed».int g.raw) (fun _ => taxableBase g)
          (fun _ => amount g) (level := .local) (event := "asset 1") (statute := landCitation)]
      else cs.map fun c => if c.oecd == .propertyRecurrent then
        { c with base := base g, relieved := base g, gross := amount g, credit := 0, due := amount g, statute := citation }
        else c }

def family (f : Family) : Family := familyWith statute f

def select26Model (m : GlobalModel) : GlobalModel :=
  let selected : GlobalModel := { m with families := m.families.map fun f =>
      if (f.id == some TrGlobal.FamilyIds.fam4400TapuHarc4100EmlakVergisi) then familyWith statute26 f else f }
  { selected with unsupported := fun args g =>
      (selected.unsupported args g).filter fun s =>
        s != "emlak vergisi on land (arsa binde 3, arazi binde 1: art. 18) not read; not computed" }

def select (dm : DatedModel) (lawDate : Option String) (line : String) : DatedModel :=
  match Json.parse line >>= parseGlobal with
  | .error _ => dm
  | .ok g =>
    let w := lineWhen lawDate g
    if w.year == 2025 && w.eventYear == 2025 && enabled { g with year := 2025 } then
      let selected : GlobalModel := { dm.base with families := dm.base.families.map fun f =>
          if (f.id == some TrGlobal.FamilyIds.fam4400TapuHarc4100EmlakVergisi) then family f else f }
      { dm with base := { selected with unsupported := fun args g =>
          (selected.unsupported args g).filter fun s => s != "emlak vergisi on land (arsa binde 3, arazi binde 1: art. 18) not read; not computed" } }
    else if w.year == 2026 && w.eventYear == 2026 && enabled26 { g with year := 2026 } then
      { dm with years := dm.years.map fun m =>
          if (toString m.year) == "2026" then select26Model m else m }
    else dm
end TrGlobal.Property2025
