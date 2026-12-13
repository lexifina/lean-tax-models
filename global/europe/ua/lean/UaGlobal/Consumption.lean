import UaGlobal.Sub
import UaGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# UA 2025: Податок на додану вартість (5111); excises not modelled in this pass

Source: Податковий кодекс України (2755-VI), zakon.rada.gov.ua (official) as captured by the Internet Archive on 2025-06-20 (`ua/law/ptk_wb20250620.txt`, copied from the 1.x model's law folder); sha256 in `law/SHA256SUMS`.
* 193.1: "а) 20 відсотків; б) 0 відсотків; в) 7 відсотків по операціях з: постачання ... лікарських засобів ...; постачання послуг із тимчасового розміщування (проживання), що надаються готелями"
* 181.1: registration when supplies "перевищує 1000000 гривень (без урахування податку на додану вартість)"
-/

namespace UaGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { name := "Податок на додану вартість", standard := 2000, superReduced := 700, threshold := 1000000,
    classOf := fun gd => match gd with
      | .medicines | .hotels => .superReduced
      | .health | .education | .financial | .insurance => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "Податковий кодекс ст. 193.1 (20 %, 0 %, 7 %, 14 %); ст. 196-197 (звільнення); ст. 181.1 (1000000 гривень)"

/-! 2025 fix (builder 5, research c2025/ua.json entry 2): the excise rates set in hryvnias, ПКУ ст. 215.3.1 (пиво із
солоду: 59,82 грн за 1 літр 100-відсоткового спирту) and ст. 215.3.9 (електроенергія 3,2 %; the statutory base is the
producer's sale value: the household price net of VAT is taken, an upper bound, B). The rates set in euro (tobacco,
п. 17; fuel, п. 48 of розд. XX підрозд. 5) need the euro rate of ПКУ ст. 215.4, not read: grade C. -/
def beer25 : ExciseRule :=
  { good := .beer, name := "Акцизний податок (пиво)", onPureAlcohol := true, perUnitNum := 5982, perUnitDen := 100,
    statute := "ПКУ ст. 215.3.1 (2203 00): 59,82 грн за 1 літр 100-відсоткового спирту" }
def elec25 : ExciseRule :=
  { good := .electricity, name := "Акцизний податок (електроенергія)", adValoremBp := 320, valueBase := .netOfVat, vatBp := 2000,
    statute := "ПКУ ст. 215.3.9 (2716 00 00 00): 3,2 % (base: the producer's sale value; the household price net of VAT taken, upper bound)" }
/-- TaxCode215.3.1 ordinaryCN2208spirit133.31UAH/Lpure and whollyfermentedstillwine1.2-15percent0.01UAH/Lproduct; officialRadaheld20June2025consolidation, sourcevintage later2025amendmentsunreviewed; https://zakon.rada.gov.ua/laws/show/2755-17/ed20250615 -/
def alcoholHeadline2025 : List ExciseRule :=
  [{ good := .spirits, name := "Акцизний податок (спиртні напої)",
     onPureAlcohol := true, perUnitNum := 13331, perUnitDen := 100,
     statute := "ПКУ215.3.1 CN2208:133.31UAH/Lpure; https://zakon.rada.gov.ua/laws/show/2755-17/ed20250615" },
   { good := .wine, sub := UaGlobal.UaSub.«still».text, name := "Акцизний податок (неігристе вино)",
     perUnitNum := 1, perUnitDen := 100, minAbvBp := 120, maxAbvBp := 1500,
     statute := "ПКУ215.3.1 whollyfermentedstillwine1.2-15percent:0.01UAH/L; https://zakon.rada.gov.ua/laws/show/2755-17/ed20250615" }]

def excF (rules : List ExciseRule) : Family :=
  { name := "5121 Акцизний податок (пиво, електроенергія)", covers := [.excise], run := fun _ g _ => exciseRuleCharges rules g
      ++ (if g.year == 2025 then exciseRuleCharges alcoholHeadline2025 g else []) }
def excNotes (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => s.good == .petrol || s.good == .diesel || s.good == .cigarettes || s.good == .tobaccoOther) then ["excise on tobacco and fuel (ПКУ розд. XX підрозд. 5 п. 17, п. 48: rates in euro; the euro rate of ст. 215.4 not read): not charged (grade C)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .wine || s.good == .spirits) then ["2025 centralexcise underПКУ215.3.1: ordinaryCN2208spirits; wine requires sub=still, whollyfermented origin and1.2-15percent strength. Sparkling/intermediate products, reliefs andseparate retaillevies unpriced; later2025amendments beyond20June source not reviewed"] else [])
  ++ (if g.consumption.any (fun s => s.good == .beer) then ["excise on beer: a line without its strength (abvBp) pays nothing"] else [])
  ++ (if g.consumption.any (fun s => s.good == .electricity) then ["excise on electricity (3,2 %): charged on the household price net of VAT, an upper bound of the producer's sale value (B)"] else [])

/-- OfficialRadaTaxCode193.1,181/182/184,held20June2025.
Scoped dates1January-20June2025; lateramendmentsunreviewed. Six agricultural
UKTZEDcodes14%,listedmedicines/class55.10hotels/museumadmission/nationalor
internationalsporttickets7%,ordinary20%. Eachqualificationexcludesspecial
procurement,temporaryexemption,singletaxgroups1-3,nonresident/territorialrules,
imports/exports andinputcredits. Registeredstatuspersistsuntil184cancellation;
unregisteredordinarycorporationneedscomplete12calendar-monthtaxableturnover
<=1m,nopriorliability/noelection. Legacyroute unchangedwithoutUAfacts. -/
def uaDate (date : String) : Bool :=
  match date.splitOn "-" with
  | [ys, ms, ds] =>
    let month := ms.toNat?.getD 0
    let day := ds.toNat?.getD 0
    let days : List Nat := [31,28,31,30,31,30,31,31,30,31,30,31]
    ys == "2025" && ms.length == 2 && ds.length == 2 && month >= 1 && month <= 12
    && day >= 1 && day <= (days[month-1]?).getD 0
    && (month < 6 || (month == 6 && day <= 20))
  | _ => false

def uaLineDate (raw : Lean.Json) (g : CanonGlobal) : String :=
  let date := TaxKernel.K.«date».str raw
  if date == "" then TaxKernel.K.«date».str g.raw else date

def uaRate (good : Good) (sub : String) : Option Int :=
  match good, sub with
  | .other, "uaOrdinaryDomestic" | .food, "uaOrdinaryNonExemptFood"
  | .hotels, "uaAccommodationOutsideClass5510" => some 2000
  | .food, "uaAgricultural1001" | .food, "uaAgricultural1003" | .food, "uaAgricultural1005"
  | .food, "uaAgricultural1201" | .food, "uaAgricultural1205" | .food, "uaAgricultural120600" => some 1400
  | .medicines, "uaRegisteredMedicineOrdinarySale" | .hotels, "uaAccommodationClass5510"
  | .recreation, "uaMuseumAdmissionOrdinaryTaxable" | .recreation, "uaNationalInternationalSportTicket" => some 700
  | _, _ => none

def uaDue (good : Good) (raw : Lean.Json) (date : String) (value : Int) (inclusive : Bool) : Option Int :=
  if !uaDate date || value < 0 then none else
  do
    let bp ← uaRate good (TaxKernel.K.«sub».str raw)
    some (divR .down (value*bp) (if inclusive then BP+bp else BP))

def uaScopedStatute : String := "UkraineTaxCode181/182/184/193.1;20/7/14%;heldofficialRada20June2025;qualifieddomesticsupplies; https://zakon.rada.gov.ua/laws/show/2755-17/ed20250615"

def uaBasketActive (g : CanonGlobal) : Bool :=
  (consumptionX g).any fun (_,x) => UaGlobal.UaScope.ofText x.sub == .scoped

def uaBasketAmounts (g : CanonGlobal) : List (Option Int) :=
  let raw := TaxKernel.K.«consumption».arr g.raw
  g.consumption.zipIdx.map fun (s,i) =>
    let line := (raw[i]?).getD Lean.Json.null
    uaDue s.good line (uaLineDate line g) s.amount true

def uaBasketReady (g : CanonGlobal) : Bool :=
  g.year == 2025 && uaDate (TaxKernel.K.«date».str g.raw)
  && (consumptionX g).all (fun (s,x) => s.amount >= 0 && !x.imported)
  && (uaBasketAmounts g).all (·.isSome)

def uaBasket (g : CanonGlobal) : List Charge :=
  if g.consumption.isEmpty then [] else
  if !uaBasketActive g then
    [vat.basketCharge g.consumption vatStatute]
  else if !uaBasketReady g then [] else
    [charge .vat vat.name (isum (g.consumption.map (·.amount))) id
      (fun _ => isum ((uaBasketAmounts g).map (·.getD 0)))
      (eventTag := some .basket) (bearer := .consumer) (statute := uaScopedStatute)]

def uaRegime (g : CanonGlobal) : String := TaxKernel.K.«vatRegime».str (g.raw.getObjValD TaxKernel.K.«company».name)
def uaBusinessActive (g : CanonGlobal) : Bool := (uaRegime g).startsWith "ua"

def uaBusinessAmounts (g : CanonGlobal) : List (Option Int) :=
  let raw := TaxKernel.K.«sales».arr (g.raw.getObjValD TaxKernel.K.«company».name)
  g.company.sales.zipIdx.map fun (s,i) =>
    let line := (raw[i]?).getD Lean.Json.null
    uaDue s.good line (uaLineDate line g) s.net false

def uaSmallReady (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  let net := isum (g.company.sales.map (·.net))
  let total := TaxKernel.K.«vatPrevious12MonthTaxableSupplies».int co (-1)
  uaRegime g == "uaUnregistered2025" && total >= net && total >= 0 && total <= 1000000
  && TaxKernel.K.«vatOrdinaryCorporation».bool co false
  && TaxKernel.K.«vatNoPriorRegistrationLiability».bool co false
  && TaxKernel.K.«vatNoVoluntaryRegistration».bool co false
  && (TaxKernel.K.«sales».arr co).all (fun line => TaxKernel.K.«good».str line == "other" && TaxKernel.K.«sub».str line == "uaOrdinaryDomestic")

def uaBusinessReady (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  g.year == 2025 && uaDate (TaxKernel.K.«date».str g.raw)
  && (uaRegime g == "uaRegistered2025" || uaSmallReady g)
  && TaxKernel.K.«vatDomesticResident».bool co false
  && g.company.inputs.isEmpty && TaxKernel.K.«inputVat».int co 0 == 0
  && g.company.sales.all (fun s => s.net >= 0 && !s.exported)
  && (uaBusinessAmounts g).all (·.isSome)

/-- National VAT, held official Rada edition17September2026, articles180-188,
193-194. The date of this edition is the only new supported event date.
193.1: "а) 20 відсотків"; "в) 7 відсотків" for medicines allowed for
manufacture/use and on the State Register; "г) 14 відсотків" for the six
listed agricultural codes. 181.1: "сукупно перевищує 1000000 гривень
(без урахування податку на додану вартість)" over the last12calendar months,
excluding single-tax groups1-3. 184.1: registration continues until cancellation.
The explicit assessment flag certifies final188base/floors,186domestic goods,
187event timing, actual registry/classification and absence of special relief.
No credit/import/export/service/rounding or full-year amendment determination.
Full original words, source hash and conditions: Y26D/sources/ua_2026_vat_scope_read.json.
https://zakon.rada.gov.ua/laws/show/2755-17/print -/
def uaVatRate26 (good : Good) (sub : String) : Option Int :=
  match good, sub with
  | .other, "uaOrdinaryDomestic" | .food, "uaOrdinaryNonExemptFood" => some 2000
  | .food, "uaAgricultural1001" | .food, "uaAgricultural1003" | .food, "uaAgricultural1005"
  | .food, "uaAgricultural1201" | .food, "uaAgricultural1205" | .food, "uaAgricultural120600" => some 1400
  | .medicines, "uaRegisteredMedicineOrdinarySale" => some 700
  | _, _ => none

def uaVatAmounts26 (g : CanonGlobal) : List (Option Int) :=
  let raw := TaxKernel.K.«sales».arr (g.raw.getObjValD TaxKernel.K.«company».name)
  g.company.sales.zipIdx.map fun (s,i) =>
    let line := (raw[i]?).getD Lean.Json.null
    if uaLineDate line g != "2026-09-17" || s.net < 0 || s.exported ||
        TaxKernel.K.«imported».bool line false then none else
    do
      let bp ← uaVatRate26 s.good (TaxKernel.K.«sub».str line)
      if uaRegime g == "uaUnregistered2026" then some 0 else
      if (s.net * bp) % BP != 0 then none else some ((s.net * bp) / BP)

def uaVatSmall26 (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  let net := isum (g.company.sales.map (·.net))
  let total := TaxKernel.K.«vatPrevious12MonthTaxableSupplies».int co (-1)
  uaRegime g == "uaUnregistered2026" && total >= net && total >= 0 && total <= 1000000
  && TaxKernel.K.«vatNoPriorRegistrationLiability».bool co false
  && TaxKernel.K.«vatNoVoluntaryRegistration».bool co false
  && (TaxKernel.K.«sales».arr co).all (fun line => TaxKernel.K.«good».str line == "other" && TaxKernel.K.«sub».str line == "uaOrdinaryDomestic")

def uaVatReady26 (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  g.year == 2026 && TaxKernel.K.«date».str g.raw == "2026-09-17"
  && TaxKernel.K.«uaVatAssessment2026Confirmed».bool co false
  && TaxKernel.K.«vatDomesticResident».bool co false
  && TaxKernel.K.«vatOrdinaryCorporation».bool co false
  && (uaRegime g == "uaRegistered2026" || uaVatSmall26 g)
  && g.company.inputs.isEmpty && TaxKernel.K.«inputVat».int co 0 == 0
  && (uaVatAmounts26 g).all (·.isSome)

def uaVatStatute26 : String :=
  "Ukraine TaxCode180-188,193.1(a,v,g),194; official Rada edition17September2026, capture12October2026. Certified domestic goods and final VAT-exclusive statutory base at2026-09-17 only; registered20/14/7percent, qualified unregistered total not exceedingUAH1000000; exact whole-UAH amounts only. https://zakon.rada.gov.ua/laws/show/2755-17/print"

def uaVatBusiness26 (g : CanonGlobal) : List Charge :=
  if !uaVatReady26 g then [] else
    [charge .vat vat.name (isum (g.company.sales.map (·.net))) id
      (fun _ => if uaVatSmall26 g then 0 else isum ((uaVatAmounts26 g).map (·.getD 0)))
      (eventTag := some .supplies) (bearer := .consumer) (statute := uaVatStatute26)]

def uaVatNotes26 (g : CanonGlobal) : List String :=
  if g.year == 2026 &&
      ((uaBasketActive g && !g.consumption.isEmpty) ||
       (g.entity == .company && uaBusinessActive g && !g.company.sales.isEmpty && !uaVatReady26 g)) then
    ["5111 grade C: explicit Ukraine2026 VAT requires a certified final domestic-goods assessment, established registration or complete qualifying unregistered facts, and statutory event2026-09-17. Other dates, consumer baskets, unresolved classification/base/timing, registration crossing, credits, imports/exports, services and fractional-UAH settlement are not priced. An unpriced component does not establish exemption."]
  else []


def uaBusiness (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.sales.isEmpty then [] else
  if !uaBusinessActive g then [vat.businessCharge g.company vatStatute] else
  if g.year == 2026 then uaVatBusiness26 g else
  if !uaBusinessReady g then [] else
  [charge .vat vat.name (isum (g.company.sales.map (·.net))) id
    (fun _ => if uaSmallReady g then 0 else isum ((uaBusinessAmounts g).map (·.getD 0)))
    (eventTag := some .supplies) (bearer := .consumer) (statute := uaScopedStatute)]

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5111 Податок на додану вартість", covers := [.vat],
     run := fun args g prev =>
       uaBasket g
       ++ uaBusiness g }, excF [beer25, elec25]]

def absent : List Absent :=
  []

def notes : List String := ["UA 5111: zakon.rada.gov.ua via Internet Archive 2025-06-20"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if (uaBasketActive g && !uaBasketReady g) || (uaBusinessActive g && g.entity == .company && !g.company.sales.isEmpty && !uaBusinessReady g) then
    ["5111 grade C: qualifiedresident supplies and establishedstatus within1January-20June2025primaryarchive required; laterdates,inputcredits,exports,specialregimes andcrossingallocation requireadditionalfacts"] else []) ++
  excNotes g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 12000 } == 2000
#guard vat.embedded { good := .medicines, amount := 10700 } == 700
#guard vat.net { turnover := 1000000, sales := [{ good := .other, net := 1000000 }] } == 0

-- 2025 fix guards (builder 5): 1 000 l of beer at 5 % = 50 l of pure alcohol x 59,82 = 2 991; electricity 12 000 with
-- VAT = 10 000 net x 3,2 % = 320
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard beer25.dutyOn { good := .beer, amount := 50000, quantity := 1000000, abvBp := 500 } {} == 2991
#guard elec25.dutyOn { good := .electricity, amount := 12000 } {} == 320
#guard beer25.dutyOn { good := .beer, amount := 50000, quantity := 1000000 } {} == 0


-- provenance: statute (law/ptk_wb20261012.txt 193.1 "20 відсотків", "14 відсотків" (agricultural goods of headings 1001-1206), "7 відсотків" (registered medicines))
#guard uaVatRate26 .food "uaAgricultural1201" == some 1400 && uaVatRate26 .medicines "uaRegisteredMedicineOrdinarySale" == some 700 && uaVatRate26 .other "uaOrdinaryDomestic" == some 2000
-- provenance: statute (law/ptk_wb20261012.txt 193.1, same rates in the 2025 key)
#guard uaRate .food "uaAgricultural1201" == some 1400 && uaRate .medicines "uaRegisteredMedicineOrdinarySale" == some 700 && uaRate .other "uaOrdinaryDomestic" == some 2000
-- provenance: statute (law/ptk_wb20261012.txt 181.1 registration "1000000 гривень"; 193.1 standard 20 %, reduced 7 %)
#guard vat.threshold == 1000000 && vat.standard == 2000 && vat.superReduced == 700
-- provenance: statute (law/ptk_wb20261012.txt 215.3.1 CN 2208 "133,31" гривень за 1 літр 100-відсоткового спирту: 1,000 l at 40 % = 400 l pure x 133.31 = 53,324)
#guard (match alcoholHeadline2025 with | a :: _ => a.perUnit { good := .spirits, amount := 0, quantity := 1000000, abvBp := 4000 } == 53324 | [] => false)
-- provenance: statute (law/ptk_wb20261012.txt 215.3.1 still wine 1.2-15 % "0,01" гривень за 1 літр: 1,000 l x 0.01 = 10)
#guard (match alcoholHeadline2025 with | _ :: w :: _ => w.perUnit { good := .wine, amount := 0, quantity := 1000000, abvBp := 1200 } == 10 && w.minAbvBp == 120 && w.maxAbvBp == 1500 | _ => false)

end UaGlobal.Consumption

-- B4 excise statute tests: begin (expected values: the specific rate printed in the saved official text x a round quantity, arithmetic only; not the model's output)
-- provenance: statute (law/ptk_wb20250620.txt: "ру (продукції) згідно з УКТ ЗЕД | Одиниця виміру | Ставки податку | 2203 00 | Пиво із солоду (солодове) | гривень за 1 літр 100-відсоткового спирту | 59,82 | 2204 (крім 2204 10, 2204 21 06 00, 22", quoted; 59.82 гривень за 1 літр 100-відсоткового спирту, пиво): 1,000 l at 5 % vol = 50 l of pure alcohol x 59.82 = 2,991.00
#guard UaGlobal.Consumption.beer25.perUnit { good := .beer, amount := 0, quantity := 1000000, abvBp := 500 } == 2991
-- B4 excise statute tests: end
