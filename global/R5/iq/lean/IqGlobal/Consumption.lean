import TaxKernel.Global2
import R5Common

/-!
# Iraq 2025 & 2026: sales tax on hotel and restaurant services (5126, booked under 5120)

Primary official sources:
* RCC (dissolved) Decision No. 36 of 4/5/1997 (in force 1/6/1997) and Ministry of Finance Instructions No. 7 of 1997
  (amended by Instructions No. 4 of 2005), text reproduced by the General Commission for Taxes
  (`https://tax.mof.gov.iq/قرار-رقم36-لسنة-1997-ضريبة-المبيعات/`, archived 2023-09-25;
  SHA-256 `9a939e2e0261db232964ae7e341287ba0d3fa8761e4494ed44302795e2989d87`), item First:
  «تفرض ضريبة تسمى ضريبة المبيعات بنسبة (10%) عشر من المئة على اقيام جميع الخدمات التي تقدمها فنادق ومطاعم الدرجتين الممتازة
  والأولى»; item Second & Instructions 7/1997 art. 3: collected by the establishment on the invoice.
* Federal General Budget Law No. 13 of 2023 for Fiscal Years 2023–2025 (*Al-Waqai' Al-Iraqiyya* Issue No. 4726 of
  26/06/2023; official Ministry of Justice PDF `https://www.moj.gov.iq/upload/pdf/4726_72.pdf`, p. 40; held
  SHA-256 `35ba2d02937a07809dad98b95dc9d5b1d06afa0819f8a0f9de6e369c912d2a1a`),
  art. 20 First:
  «تجري أحكام ضريبة المبيعات المنصوص عليها بقرار مجلس قيادة الثورة المنحل رقم (36) لسنة 1997 على الخدمة المقدمة في المطاعم
  والفنادق لغاية الدرجة الثانية بالإضافة الى الخدمات التي تقدمها فنادق ومطاعم الدرجتين الممتازة والأولى» (extends the 10 %
  sales tax through the second class for 2023–2025; 2026 second-class extension unverified).
Model: 10 % on proven qualifying domestic IQD hotel/restaurant services (`iqExcellentClass`, `iqFirstClass` in 2025–2026;
`iqSecondClass` in 2025; `0` on proven out-of-scope `iqThirdClass` / `iqPopularEstablishment`). When establishment class
is absent or unknown (or `iqSecondClass` in 2026), no levy is computed and a `5120 incomplete` note is emitted.
-/

namespace IqGlobal
open TaxKernel TaxKernel.Global R5Common

def salesTax : Vat :=
  { name := "ضريبة المبيعات (الفنادق والمطاعم)", standard := 1000,
    classOf := fun g => match g with
      | .restaurants | .hotels => .standard
      | _ => .exempt }

def iqDate (yr : Nat) (date : String) : Bool :=
  match date.splitOn "-" with
  | [ys, ms, ds] =>
    let month := ms.toNat?.getD 0
    let day := ds.toNat?.getD 0
    let days : List Nat := [31,28,31,30,31,30,31,31,30,31,30,31]
    (yr == 2025 || yr == 2026) && ys == toString yr && ms.length == 2 && ds.length == 2 && month >= 1 && month <= 12
    && day >= 1 && day <= (days[month-1]?).getD 0
  | _ => false

def iqLineDate (raw : Lean.Json) (g : CanonGlobal) : String :=
  let date := strField raw "date"
  if date == "" then strField g.raw "date" else date

def iqRate (yr : Nat) (good : Good) (sub : String) : Option Int :=
  if good != .restaurants && good != .hotels then none else
  match sub with
  | "iqExcellentClass" | "iqFirstClass" => some 1000
  | "iqSecondClass" => if yr == 2025 then some 1000 else none
  | "iqThirdClass" | "iqPopularEstablishment" => some 0
  | _ => none

def iqDue (yr : Nat) (good : Good) (raw : Lean.Json) (date : String) (value : Int) (inclusive : Bool) : Option Int :=
  if !iqDate yr date || value < 0 then none else
  do
    let bp ← iqRate yr good (strField raw "sub")
    some (divR .down (value*bp) (if inclusive then BP+bp else BP))

def iqScopedStatute : String := "RCCDecision36/1997First/Second10%;Instructions7/1997art3;BudgetLaw13/2023for2023-2025art20Firstclassifiedhotel/restaurantservices throughsecondclass; https://www.moj.gov.iq/upload/pdf/4726_72.pdf p40; https://tax.mof.gov.iq/"

def iqBasketActive (g : CanonGlobal) : Bool :=
  (consumptionX g).any fun (s, x) => s.good == .restaurants || s.good == .hotels || x.sub != ""

def iqBasketAmounts (g : CanonGlobal) : List (Option Int) :=
  let raw := arrField g.raw "consumption"
  g.consumption.zipIdx.map fun (s,i) =>
    let line := (raw[i]?).getD Lean.Json.null
    iqDue g.year s.good line (iqLineDate line g) s.amount true

def iqBasketReady (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) && iqDate g.year (strField g.raw "date")
  && (consumptionX g).all (fun (s,x) => s.amount >= 0 && !x.imported)
  && (iqBasketAmounts g).all (·.isSome)

def iqBasket (g : CanonGlobal) : List Charge :=
  if g.consumption.isEmpty || !iqBasketActive g || !iqBasketReady g then [] else
  [charge .goodsOther salesTax.name (isum (g.consumption.map (·.amount))) id
    (fun _ => isum ((iqBasketAmounts g).map (·.getD 0)))
    (event := "basket") (bearer := .consumer) (statute := iqScopedStatute)]

def iqRegime (g : CanonGlobal) : String := strField (g.raw.getObjValD "company") "vatRegime"
def iqBusinessActive (g : CanonGlobal) : Bool :=
  iqRegime g != "" || g.company.sales.any (fun s => s.good == .restaurants || s.good == .hotels)
def iqBusinessAmounts (g : CanonGlobal) : List (Option Int) :=
  let raw := arrField (g.raw.getObjValD "company") "sales"
  g.company.sales.zipIdx.map fun (s,i) =>
    let line := (raw[i]?).getD Lean.Json.null
    iqDue g.year s.good line (iqLineDate line g) s.net false
def iqBusinessReady (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD "company"
  (g.year == 2025 || g.year == 2026) && iqDate g.year (strField g.raw "date")
  && (iqRegime g == "iqHotelRestaurant2025" || (g.year == 2026 && iqRegime g == "iqHotelRestaurant2026"))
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
    ["5120 incomplete: explicit hotel/restaurant establishment class (RCC Decision 36/1997 item First: excellent/first class in 2025-2026; Budget Law 13/2023 art. 20 First: through second class in 2025, 2026 extension unverified) and domestic IQD invoice date required; imports, exports, input VAT credits, absent/unknown classes and dates unpriced"] else [])
  ++ (if g.consumption.any (fun s => s.good == .communication || s.good == .cigarettes || s.good == .spirits || s.good == .beer || s.good == .wine) then
    ["sales taxes of Finance Ministry Instructions 5/2015 (Federal Budget Law 2015 art. 33: mobile and internet 20 %, air tickets 15 %, imported or local cigarettes and alcohol 300 % of the customs value; car imports 15 %, collection stopped by GCT circular of 13/4/2016): in force in 2025-2026 not established (annual budget-law basis; no continuation found in Budget Law 13/2023): not computed (incomplete)"] else [])

#guard iqRate 2025 .restaurants "iqFirstClass" == some 1000
#guard iqRate 2025 .restaurants "iqSecondClass" == some 1000
#guard iqRate 2026 .restaurants "iqSecondClass" == none
#guard iqRate 2025 .restaurants "iqThirdClass" == some 0
#guard iqRate 2025 .restaurants "" == none

end IqGlobal
