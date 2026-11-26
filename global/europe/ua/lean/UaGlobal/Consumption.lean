import UaGlobal.Pit
import TaxKernel.Global2

/-!
# UA 2025: Податок на додану вартість (5111); excises not modelled

Source: Податковий кодекс України (2755-VI), zakon.rada.gov.ua (official) as captured by copy of 2025-06-20 (copied from the 1.x model's law folder).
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

def vatStatute : String := "Податковий кодекс ст. 193.1 (20 %, 0 %, 7 %, 14 %); ст. 196-197 (звільнення); ст. 181.1 (1000000 гривень)"

/-! 2025 fix (research entry 2): the excise rates set in hryvnias, ПКУ ст. 215.3.1 (пиво із
солоду: 59,82 грн за 1 літр 100-відсоткового спирту) and ст. 215.3.9 (електроенергія 3,2 %; the statutory base is the
producer's sale value: the household price net of VAT is taken, an upper bound). The rates set in euro (tobacco,
п. 17; fuel, п. 48 of розд. XX підрозд. 5) need the euro rate of ПКУ ст. 215.4, not read: incomplete. -/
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
   { good := .wine, sub := "still", name := "Акцизний податок (неігристе вино)",
     perUnitNum := 1, perUnitDen := 100, minAbvBp := 120, maxAbvBp := 1500,
     statute := "ПКУ215.3.1 whollyfermentedstillwine1.2-15percent:0.01UAH/L; https://zakon.rada.gov.ua/laws/show/2755-17/ed20250615" }]

def excF (rules : List ExciseRule) : Family :=
  { name := "5121 Акцизний податок (пиво, електроенергія)", covers := [.excise], run := fun _ g _ => exciseRuleCharges rules g
      ++ (if g.year == 2025 then exciseRuleCharges alcoholHeadline2025 g else []) }
def excNotes (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => s.good == .petrol || s.good == .diesel || s.good == .cigarettes || s.good == .tobaccoOther) then ["excise on tobacco and fuel (ПКУ розд. XX підрозд. 5 п. 17, п. 48: rates in euro; the euro rate of ст. 215.4 not read): not charged (incomplete)"] else [])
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
  let date := strField raw "date"
  if date == "" then strField g.raw "date" else date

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
    let bp ← uaRate good (strField raw "sub")
    some (divR .down (value*bp) (if inclusive then BP+bp else BP))

def uaScopedStatute : String := "UkraineTaxCode181/182/184/193.1;20/7/14%;heldofficialRada20June2025;qualifieddomesticsupplies; https://zakon.rada.gov.ua/laws/show/2755-17/ed20250615"

def uaBasketActive (g : CanonGlobal) : Bool :=
  (consumptionX g).any fun (_,x) => x.sub.startsWith "ua"

def uaBasketAmounts (g : CanonGlobal) : List (Option Int) :=
  let raw := arrField g.raw "consumption"
  g.consumption.zipIdx.map fun (s,i) =>
    let line := (raw[i]?).getD Lean.Json.null
    uaDue s.good line (uaLineDate line g) s.amount true

def uaBasketReady (g : CanonGlobal) : Bool :=
  g.year == 2025 && uaDate (strField g.raw "date")
  && (consumptionX g).all (fun (s,x) => s.amount >= 0 && !x.imported)
  && (uaBasketAmounts g).all (·.isSome)

def uaBasket (g : CanonGlobal) : List Charge :=
  if g.consumption.isEmpty then [] else
  if !uaBasketActive g then
    [vat.basketCharge g.consumption vatStatute]
  else if !uaBasketReady g then [] else
    [charge .vat vat.name (isum (g.consumption.map (·.amount))) id
      (fun _ => isum ((uaBasketAmounts g).map (·.getD 0)))
      (event := "basket") (bearer := .consumer) (statute := uaScopedStatute)]

def uaRegime (g : CanonGlobal) : String := strField (g.raw.getObjValD "company") "vatRegime"
def uaBusinessActive (g : CanonGlobal) : Bool := (uaRegime g).startsWith "ua"

def uaBusinessAmounts (g : CanonGlobal) : List (Option Int) :=
  let raw := arrField (g.raw.getObjValD "company") "sales"
  g.company.sales.zipIdx.map fun (s,i) =>
    let line := (raw[i]?).getD Lean.Json.null
    uaDue s.good line (uaLineDate line g) s.net false

def uaSmallReady (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD "company"
  let net := isum (g.company.sales.map (·.net))
  let total := intField co "vatPrevious12MonthTaxableSupplies" (-1)
  uaRegime g == "uaUnregistered2025" && total >= net && total >= 0 && total <= 1000000
  && boolField co "vatOrdinaryCorporation" false
  && boolField co "vatNoPriorRegistrationLiability" false
  && boolField co "vatNoVoluntaryRegistration" false
  && (arrField co "sales").all (fun line => strField line "good" == "other" && strField line "sub" == "uaOrdinaryDomestic")

def uaBusinessReady (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD "company"
  g.year == 2025 && uaDate (strField g.raw "date")
  && (uaRegime g == "uaRegistered2025" || uaSmallReady g)
  && boolField co "vatDomesticResident" false
  && g.company.inputs.isEmpty && intField co "inputVat" 0 == 0
  && g.company.sales.all (fun s => s.net >= 0 && !s.exported)
  && (uaBusinessAmounts g).all (·.isSome)

def uaBusiness (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.sales.isEmpty then [] else
  if !uaBusinessActive g then [vat.businessCharge g.company vatStatute] else
  if !uaBusinessReady g then [] else
  [charge .vat vat.name (isum (g.company.sales.map (·.net))) id
    (fun _ => if uaSmallReady g then 0 else isum ((uaBusinessAmounts g).map (·.getD 0)))
    (event := "supplies") (bearer := .consumer) (statute := uaScopedStatute)]

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5111 Податок на додану вартість", covers := [.vat],
     run := fun args g prev =>
       uaBasket g
       ++ uaBusiness g }, excF [beer25, elec25]]

def absent : List Absent :=
  []

def notes : List String := ["UA 5111: zakon.rada.gov.ua via copy of 2025-06-20"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if (uaBasketActive g && !uaBasketReady g) || (uaBusinessActive g && g.entity == .company && !g.company.sales.isEmpty && !uaBusinessReady g) then
    ["5111 incomplete: qualifiedresident supplies and establishedstatus within1January-20June2025primaryarchive required; laterdates,inputcredits,exports,specialregimes andcrossingallocation requireadditionalfacts"] else []) ++
  excNotes g

#guard vat.embedded { good := .clothing, amount := 12000 } == 2000
#guard vat.embedded { good := .medicines, amount := 10700 } == 700
#guard vat.net { turnover := 1000000, sales := [{ good := .other, net := 1000000 }] } == 0

-- 2025 fix guards: 1 000 l of beer at 5 % = 50 l of pure alcohol x 59,82 = 2 991; electricity 12 000 with
-- VAT = 10 000 net x 3,2 % = 320
#guard beer25.dutyOn { good := .beer, amount := 50000, quantity := 1000000, abvBp := 500 } {} == 2991
#guard elec25.dutyOn { good := .electricity, amount := 12000 } {} == 320
#guard beer25.dutyOn { good := .beer, amount := 50000, quantity := 1000000 } {} == 0

end UaGlobal.Consumption
