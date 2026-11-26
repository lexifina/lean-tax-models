import TaxKernel.Global2
import R5Common

/-!
# Iraq 2025: sales tax on hotel and restaurant services (5126, booked under 5120)

* RCC (dissolved) decision No. 36 of 4/5/1997 (in force 1/6/1997), text reproduced by the General Commission for Taxes
  (`tax.mof.gov.iq/قرار-رقم36-لسنة-1997-ضريبة-المبيعات/`, copy of 2023-09-25), item First:
  "تفرض ضريبة تسمى ضريبة المبيعات بنسبة (10%) ... على اقيام جميع الخدمات التي تقدمها فنادق ومطاعم الدرجتين الممتازة
  والأولى"; item Second: the management of the establishment collects it (on the bill: Instructions 7/1997 art. 3).
* Federal General Budget Law No. 13 of 2023 for 2023-2025 (Al-Waqai Al-Iraqiya 4726, page image p. 40), art. 20 First:
  the sales tax of decision 36/1997 applies to the services of restaurants and hotels **up to the second class** in
  addition to the excellent and first classes.
Model: household spending on restaurants and hotels carries 10 % (tax-inclusive amounts: 10/110 embedded); the
class of the establishment is not an input (third-class and popular establishments are outside: not distinguished).
Not a general sales tax or VAT (5111): the decision taxes these services only. Other sales taxes set by budget laws
(mobile and internet services, travel tickets, cars, tobacco and alcohol) not read. (decision text from the
tax authority; budget article read on the gazette page image).
-/

namespace IqGlobal
open TaxKernel TaxKernel.Global R5Common

def salesTax : Vat :=
  { name := "ضريبة المبيعات (الفنادق والمطاعم)", standard := 1000,
    classOf := fun g => match g with
      | .restaurants | .hotels => .standard
      | _ => .exempt }

/-- Decision36/1997First/Second andBudgetLaw13/2023for2023-2025art20First:
10% allhotel/restaurantservices throughsecondclass. Classificationisasupplied
legalfact; belowsecondclasszeroonlyforthisspecificlevy. IQDdomesticinvoices,
noinputcreditregime. Legacygenericbasketpreservedwithoutqualifiedfacts. -/
def iqDate (date : String) : Bool :=
  match date.splitOn "-" with
  | [ys, ms, ds] =>
    let month := ms.toNat?.getD 0
    let day := ds.toNat?.getD 0
    let days : List Nat := [31,28,31,30,31,30,31,31,30,31,30,31]
    ys == "2025" && ms.length == 2 && ds.length == 2 && month >= 1 && month <= 12
    && day >= 1 && day <= (days[month-1]?).getD 0
  | _ => false

def iqLineDate (raw : Lean.Json) (g : CanonGlobal) : String :=
  let date := strField raw "date"
  if date == "" then strField g.raw "date" else date

def iqRate (good : Good) (sub : String) : Option Int :=
  if good != .restaurants && good != .hotels then none else
  match sub with
  | "iqExcellentClass" | "iqFirstClass" | "iqSecondClass" => some 1000
  | "iqThirdClass" | "iqPopularEstablishment" => some 0
  | _ => none

def iqDue (good : Good) (raw : Lean.Json) (date : String) (value : Int) (inclusive : Bool) : Option Int :=
  if !iqDate date || value < 0 then none else
  do
    let bp ← iqRate good (strField raw "sub")
    some (divR .down (value*bp) (if inclusive then BP+bp else BP))

def iqScopedStatute : String := "RCCDecision36/1997First/Second10%;Instructions7/1997art3;BudgetLaw13/2023for2023-2025art20Firstclassifiedhotel/restaurantservices throughsecondclass; https://www.moj.gov.iq/upload/pdf/4726_72.pdf p40; https://tax.mof.gov.iq/"

def iqBasketActive (g : CanonGlobal) : Bool :=
  (consumptionX g).any fun (_,x) => x.sub.startsWith "iq"

def iqBasketAmounts (g : CanonGlobal) : List (Option Int) :=
  let raw := arrField g.raw "consumption"
  g.consumption.zipIdx.map fun (s,i) =>
    let line := (raw[i]?).getD Lean.Json.null
    iqDue s.good line (iqLineDate line g) s.amount true

def iqBasketReady (g : CanonGlobal) : Bool :=
  g.year == 2025 && iqDate (strField g.raw "date")
  && (consumptionX g).all (fun (s,x) => s.amount >= 0 && !x.imported)
  && (iqBasketAmounts g).all (·.isSome)

def iqBasket (g : CanonGlobal) : List Charge :=
  if g.consumption.isEmpty then [] else
  if !iqBasketActive g then
    let xs := g.consumption.filter fun s => s.good == .restaurants || s.good == .hotels
    if xs.isEmpty then [] else
      [charge .goodsOther salesTax.name (isum (xs.map (·.amount))) id (fun _ => salesTax.basket xs)
        (event := "basket") (bearer := .consumer)
        (statute := "RCC decision 36/1997 item First (10 % on hotel and restaurant services); Budget Law 13/2023 art. 20 First (to the second class)")]
  else if !iqBasketReady g then [] else
    [charge .goodsOther salesTax.name (isum (g.consumption.map (·.amount))) id
      (fun _ => isum ((iqBasketAmounts g).map (·.getD 0)))
      (event := "basket") (bearer := .consumer) (statute := iqScopedStatute)]

def iqRegime (g : CanonGlobal) : String := strField (g.raw.getObjValD "company") "vatRegime"
def iqBusinessActive (g : CanonGlobal) : Bool := (iqRegime g).startsWith "iq"
def iqBusinessAmounts (g : CanonGlobal) : List (Option Int) :=
  let raw := arrField (g.raw.getObjValD "company") "sales"
  g.company.sales.zipIdx.map fun (s,i) =>
    let line := (raw[i]?).getD Lean.Json.null
    iqDue s.good line (iqLineDate line g) s.net false
def iqBusinessReady (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD "company"
  g.year == 2025 && iqDate (strField g.raw "date")
  && iqRegime g == "iqHotelRestaurant2025"
  && g.company.inputs.isEmpty && intField co "inputVat" 0 == 0
  && g.company.sales.all (fun s => s.net >= 0 && !s.exported)
  && (iqBusinessAmounts g).all (·.isSome)
def iqBusiness (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.sales.isEmpty || !iqBusinessActive g || !iqBusinessReady g then [] else
  [charge .goodsOther salesTax.name (isum (g.company.sales.map (·.net))) id
    (fun _ => isum ((iqBusinessAmounts g).map (·.getD 0)))
    (event := "supplies") (bearer := .consumer) (statute := iqScopedStatute)]

def consumption : Family :=
  { name := "5126 ضريبة المبيعات", covers := [.goodsOther],
    run := fun _ g _ => iqBasket g ++ iqBusiness g }

def consumptionUnsupported (g : CanonGlobal) : List String :=
  (if (iqBasketActive g && !iqBasketReady g) || (iqBusinessActive g && g.entity == .company && !g.company.sales.isEmpty && !iqBusinessReady g) then
    ["5120 incomplete: explicit2025hotel/restaurantclassification anddomesticIQDinvoice required; imports,exports,inputVATcredits,unknownclasses anddates unpriced"] else []) ++
  (if !iqBasketActive g && g.consumption.any (fun s => s.good == .restaurants || s.good == .hotels) then
    ["sales tax: establishment class not an input (below the second class untaxed): all restaurant and hotel spending taxed"] else [])
  ++ (if g.consumption.any (fun s => s.good == .communication || s.good == .cigarettes || s.good == .spirits || s.good == .beer || s.good == .wine) then
    ["sales taxes of Finance Ministry Instructions 5/2015 (Federal Budget Law 2015 art. 33: mobile and internet 20 %, air tickets 15 %, imported or local cigarettes and alcohol 300 % of the customs value; car imports 15 %, collection stopped by GCT circular of 13/4/2016): in force in 2025 not established (annual budget-law basis; no continuation found in Budget Law 13/2023): not computed (incomplete)"] else [])

#guard salesTax.basket [{ good := .restaurants, amount := 110000 }] == 10000

end IqGlobal
