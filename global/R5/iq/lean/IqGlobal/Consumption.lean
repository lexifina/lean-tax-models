import IqGlobal.Sub
import TaxKernel.Global2
import R5Common
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Iraq 2025 & 2026: sales tax on hotel and restaurant services (5126, booked under 5120)

Primary official sources:
* RCC (dissolved) Decision No. 36 of 4/5/1997 (in force 1/6/1997) and Ministry of Finance Instructions No. 7 of 1997
  (amended by Instructions No. 4 of 2005), text reproduced by the General Commission for Taxes
  (`https://tax.mof.gov.iq/قرار-رقم36-لسنة-1997-ضريبة-المبيعات/`, archived 2023-09-25; held `R5/iq/law/iq_rcc36_1997_gct.txt`,
  SHA-256 `9a939e2e0261db232964ae7e341287ba0d3fa8761e4494ed44302795e2989d87`), item First:
  «تفرض ضريبة تسمى ضريبة المبيعات بنسبة (10%) عشر من المئة على اقيام جميع الخدمات التي تقدمها فنادق ومطاعم الدرجتين الممتازة
  والأولى»; item Second & Instructions 7/1997 art. 3: collected by the establishment on the invoice.
* Federal General Budget Law No. 13 of 2023 for Fiscal Years 2023–2025 (*Al-Waqai' Al-Iraqiyya* Issue No. 4726 of
  26/06/2023; official Ministry of Justice PDF `https://www.moj.gov.iq/upload/pdf/4726_72.pdf`, p. 40; held
  `othertax/ot1/sources/iq_gazette4726.pdf`, SHA-256 `35ba2d02937a07809dad98b95dc9d5b1d06afa0819f8a0f9de6e369c912d2a1a`),
  art. 20 First:
  «تجري أحكام ضريبة المبيعات المنصوص عليها بقرار مجلس قيادة الثورة المنحل رقم (36) لسنة 1997 على الخدمة المقدمة في المطاعم
  والفنادق لغاية الدرجة الثانية بالإضافة الى الخدمات التي تقدمها فنادق ومطاعم الدرجتين الممتازة والأولى» (extends the 10 %
  sales tax through the second class for 2023–2025; 2026 second-class extension unverified).
Model: 10 % on proven qualifying domestic IQD hotel/restaurant services (`iqExcellentClass`, `iqFirstClass` in 2025–2026;
`iqSecondClass` in 2025; `0` on proven out-of-scope `iqThirdClass` / `iqPopularEstablishment`). When establishment class
is absent or unknown (or `iqSecondClass` in 2026), no levy is computed and a `5120 grade C` note is emitted.
-/

namespace IqGlobal
open TaxKernel TaxKernel.Global R5Common

def salesTax : Vat :=
  { name := "ضريبة المبيعات (الفنادق والمطاعم)", standard := 1000,
    classOf := fun g => match g with
      | .restaurants | .hotels => .standard
      | _ => .exempt }

-- provenance: property (well-formedness of the parameter record)
theorem salesTax_valid : TaxKernel.Global.Vat.wf salesTax = true := by decide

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
  let date := TaxKernel.K.«date».str raw
  if date == "" then TaxKernel.K.«date».str g.raw else date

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
    let bp ← iqRate yr good (TaxKernel.K.«sub».str raw)
    some (divR .down (value*bp) (if inclusive then BP+bp else BP))

def iqScopedStatute : String := "RCCDecision36/1997First/Second10%;Instructions7/1997art3;BudgetLaw13/2023for2023-2025art20Firstclassifiedhotel/restaurantservices throughsecondclass; https://www.moj.gov.iq/upload/pdf/4726_72.pdf p40; https://tax.mof.gov.iq/"

def iqBasketActive (g : CanonGlobal) : Bool :=
  (consumptionX g).any fun (s, x) => s.good == .restaurants || s.good == .hotels || IqGlobal.IqSub.ofText x.sub != IqGlobal.IqSub.unstated

def iqBasketAmounts (g : CanonGlobal) : List (Option Int) :=
  let raw := TaxKernel.K.«consumption».arr g.raw
  g.consumption.zipIdx.map fun (s,i) =>
    let line := (raw[i]?).getD Lean.Json.null
    iqDue g.year s.good line (iqLineDate line g) s.amount true

def iqBasketReady (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) && iqDate g.year (TaxKernel.K.«date».str g.raw)
  && (consumptionX g).all (fun (s,x) => s.amount >= 0 && !x.imported)
  && (iqBasketAmounts g).all (·.isSome)

def iqBasket (g : CanonGlobal) : List Charge :=
  if g.consumption.isEmpty || !iqBasketActive g || !iqBasketReady g then [] else
  [charge .goodsOther salesTax.name (isum (g.consumption.map (·.amount))) id
    (fun _ => isum ((iqBasketAmounts g).map (·.getD 0)))
    (eventTag := some .basket) (bearer := .consumer) (statute := iqScopedStatute)]

def iqRegime (g : CanonGlobal) : String := TaxKernel.K.«vatRegime».str (g.raw.getObjValD TaxKernel.K.«company».name)
def iqBusinessActive (g : CanonGlobal) : Bool :=
  iqRegime g != "" || g.company.sales.any (fun s => s.good == .restaurants || s.good == .hotels)
def iqBusinessAmounts (g : CanonGlobal) : List (Option Int) :=
  let raw := TaxKernel.K.«sales».arr (g.raw.getObjValD TaxKernel.K.«company».name)
  g.company.sales.zipIdx.map fun (s,i) =>
    let line := (raw[i]?).getD Lean.Json.null
    iqDue g.year s.good line (iqLineDate line g) s.net false
def iqBusinessReady (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  (g.year == 2025 || g.year == 2026) && iqDate g.year (TaxKernel.K.«date».str g.raw)
  && (iqRegime g == "iqHotelRestaurant2025" || (g.year == 2026 && iqRegime g == "iqHotelRestaurant2026"))
  && g.company.inputs.isEmpty && TaxKernel.K.«inputVat».int co 0 == 0
  && g.company.sales.all (fun s => s.net >= 0 && !s.exported)
  && (iqBusinessAmounts g).all (·.isSome)
def iqBusiness (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.sales.isEmpty || !iqBusinessActive g || !iqBusinessReady g then [] else
  [charge .goodsOther salesTax.name (isum (g.company.sales.map (·.net))) id
    (fun _ => isum ((iqBusinessAmounts g).map (·.getD 0)))
    (eventTag := some .supplies) (bearer := .consumer) (statute := iqScopedStatute)]

def consumption : Family :=
  { name := "5126 ضريبة المبيعات", covers := [.goodsOther],
    run := fun _ g _ => iqBasket g ++ iqBusiness g }

def consumptionUnsupported (g : CanonGlobal) : List String :=
  (if (iqBasketActive g && !iqBasketReady g) || (iqBusinessActive g && g.entity == .company && !g.company.sales.isEmpty && !iqBusinessReady g) then
    ["5120 grade C: explicit hotel/restaurant establishment class (RCC Decision 36/1997 item First: excellent/first class in 2025-2026; Budget Law 13/2023 art. 20 First: through second class in 2025, 2026 extension unverified) and domestic IQD invoice date required; imports, exports, input VAT credits, absent/unknown classes and dates unpriced"] else [])
  ++ (if g.consumption.any (fun s => s.good == .communication || s.good == .cigarettes || s.good == .spirits || s.good == .beer || s.good == .wine) then
    ["sales taxes of Finance Ministry Instructions 5/2015 (Federal Budget Law 2015 art. 33: mobile and internet 20 %, air tickets 15 %, imported or local cigarettes and alcohol 300 % of the customs value; car imports 15 %, collection stopped by GCT circular of 13/4/2016): in force in 2025-2026 not established (annual budget-law basis; no continuation found in Budget Law 13/2023): not computed (grade C)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard iqRate 2025 .restaurants "iqFirstClass" == some 1000
#guard iqRate 2025 .restaurants "iqSecondClass" == some 1000
#guard iqRate 2026 .restaurants "iqSecondClass" == none
#guard iqRate 2025 .restaurants "iqThirdClass" == some 0
#guard iqRate 2025 .restaurants "" == none

end IqGlobal


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: Gregorian calendar, 2025 is not a leap year; month lengths 31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31; dates are YYYY-MM-DD as the input schema documents)
#guard (IqGlobal.iqDate 2025 "2025-01-31") && !(IqGlobal.iqDate 2025 "2025-01-32")
#guard (IqGlobal.iqDate 2025 "2025-02-28") && !(IqGlobal.iqDate 2025 "2025-02-29")
#guard (IqGlobal.iqDate 2025 "2025-03-31") && !(IqGlobal.iqDate 2025 "2025-03-32")
#guard (IqGlobal.iqDate 2025 "2025-04-30") && !(IqGlobal.iqDate 2025 "2025-04-31")
#guard (IqGlobal.iqDate 2025 "2025-05-31") && !(IqGlobal.iqDate 2025 "2025-05-32")
#guard (IqGlobal.iqDate 2025 "2025-06-30") && !(IqGlobal.iqDate 2025 "2025-06-31")
#guard (IqGlobal.iqDate 2025 "2025-07-31") && !(IqGlobal.iqDate 2025 "2025-07-32")
#guard (IqGlobal.iqDate 2025 "2025-08-31") && !(IqGlobal.iqDate 2025 "2025-08-32")
#guard (IqGlobal.iqDate 2025 "2025-09-30") && !(IqGlobal.iqDate 2025 "2025-09-31")
#guard (IqGlobal.iqDate 2025 "2025-10-31") && !(IqGlobal.iqDate 2025 "2025-10-32")
#guard (IqGlobal.iqDate 2025 "2025-11-30") && !(IqGlobal.iqDate 2025 "2025-11-31")
#guard (IqGlobal.iqDate 2025 "2025-12-31") && !(IqGlobal.iqDate 2025 "2025-12-32")
-- provenance: property (independent expected value: calendar, there is no month 13 and no day 0)
#guard !(IqGlobal.iqDate 2025 "2025-13-01") && !(IqGlobal.iqDate 2025 "2025-01-00")
-- provenance: property (independent expected value: Gregorian calendar, 2026 is not a leap year; month lengths 31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31; dates are YYYY-MM-DD as the input schema documents)
#guard (IqGlobal.iqDate 2026 "2026-01-31") && !(IqGlobal.iqDate 2026 "2026-01-32")
#guard (IqGlobal.iqDate 2026 "2026-02-28") && !(IqGlobal.iqDate 2026 "2026-02-29")
#guard (IqGlobal.iqDate 2026 "2026-03-31") && !(IqGlobal.iqDate 2026 "2026-03-32")
#guard (IqGlobal.iqDate 2026 "2026-04-30") && !(IqGlobal.iqDate 2026 "2026-04-31")
#guard (IqGlobal.iqDate 2026 "2026-05-31") && !(IqGlobal.iqDate 2026 "2026-05-32")
#guard (IqGlobal.iqDate 2026 "2026-06-30") && !(IqGlobal.iqDate 2026 "2026-06-31")
#guard (IqGlobal.iqDate 2026 "2026-07-31") && !(IqGlobal.iqDate 2026 "2026-07-32")
#guard (IqGlobal.iqDate 2026 "2026-08-31") && !(IqGlobal.iqDate 2026 "2026-08-32")
#guard (IqGlobal.iqDate 2026 "2026-09-30") && !(IqGlobal.iqDate 2026 "2026-09-31")
#guard (IqGlobal.iqDate 2026 "2026-10-31") && !(IqGlobal.iqDate 2026 "2026-10-32")
#guard (IqGlobal.iqDate 2026 "2026-11-30") && !(IqGlobal.iqDate 2026 "2026-11-31")
#guard (IqGlobal.iqDate 2026 "2026-12-31") && !(IqGlobal.iqDate 2026 "2026-12-32")
-- provenance: property (independent expected value: calendar, there is no month 13 and no day 0)
#guard !(IqGlobal.iqDate 2026 "2026-13-01") && !(IqGlobal.iqDate 2026 "2026-01-00")
-- B1 helper tests: end
