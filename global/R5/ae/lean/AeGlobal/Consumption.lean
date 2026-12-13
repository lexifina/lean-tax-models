import AeGlobal.Sub
import TaxKernel.Global2
import R5Common
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# United Arab Emirates 2025: VAT (5111); excise tax (5121)

Sources: Executive Regulation of Federal Decree-Law No. 8 of 2017 on VAT (Cabinet Decision No. 52 of 2017 as amended
by Cabinet Decisions 46/2020 … 100/2024, 100/2025 (from 29 Sep 2025) and 149/2026 (from 1 Oct 2026)), FTA
consolidation `law/vat_fdl8_2017_consol_2026-09.pdf` ("not an official translation"; the articles used carry no 2025
or 2026 amendment note):
* art. 1: "Standard rate: The Tax rate specified in Article 3 of the Decree-Law." The Decree-Law itself was not
  reached (uaelegislation.gov.ae answered HTML, government.ae refused); its 5 % rate is from the official news agency
  WAM ("President issues VAT Decree-Law", 2017): **grade B**.
* art. 7(1): "The Mandatory Registration Threshold shall be AED 375,000".
* art. 40 zero-rating of education services; art. 41 zero-rating of healthcare services; art. 42 financial services
  (exempt, except fee-based ones); art. 43 exemption of residential buildings (rent); art. 45 exemption of local
  passenger transport.
* Excise: Cabinet Decision No. 52 of 2019 and its amendments, MOF consolidation "as published by the Ministry of
  Finance" of 18 Sep 2025 (to CD 99/2025, effective 9 Sep 2025, which amended art. 3 only), archived on the FTA site
  2025-10-13 (`law/cd52_2019_amended_20250918.pdf`): art. 12 "Tobacco and tobacco products 100% … Carbonated drinks
  50% Energy drinks 100% Sweetened drinks 50%"; art. 13 excise price = the higher of the FTA standard price list
  and the retail sales price less tax (the list floor is not applied). Rate on the price before excise and VAT.
-/

namespace AeGlobal
open TaxKernel TaxKernel.Global R5Common

def vat : Vat :=
  { name := "Value Added Tax", standard := 500, threshold := 375000,
    classOf := fun g => match g with
      | .education | .health => .zero
      | .financial | .rent | .transport => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def drink (sub : String) (bp : Int) (what : String) : ExciseRule :=
  { good := .nonAlcoholic, sub, name := "Excise Tax", adValoremBp := bp, valueBase := .beforeTax, vatBp := 500,
    statute := s!"Cabinet Decision 52/2019 (as amended to 99/2025) art. 12: {what}" }

def excise : List ExciseRule :=
  [drink "softDrinks" 5000 "carbonated drinks 50 %", drink "sweetenedDrinks" 5000 "sweetened drinks 50 %",
   drink "energyDrinks" 10000 "energy drinks 100 %",
   { good := .cigarettes, name := "Excise Tax", adValoremBp := 10000, valueBase := .beforeTax, vatBp := 500,
     statute := "Cabinet Decision 52/2019 art. 3, 12: tobacco and tobacco products 100 %" },
   { good := .tobaccoOther, name := "Excise Tax", adValoremBp := 10000, valueBase := .beforeTax, vatBp := 500,
     statute := "Cabinet Decision 52/2019 art. 3, 12: tobacco and tobacco products 100 %" }]

/-- CabinetDecision55/2019art2(a): exciseprice at least AED0.40 per cigarette.
CD52/2019arts12-14: 100percent, retailprice excluding5percentVAT and includedexcise.
FTA publishedEnglish text: https://tax.gov.ae/DataFolder/Files/Legislation/Decision%20no%2055%20of%202019%20%20%20excise%20price%20for%20tobbaco%20products.pdf -/
def cigaretteDue2025 (s : Spend) : Int :=
  max (divR .down (pos s.amount * 100) 210) (divR .down (pos s.quantity * 4) 10000)

def cigaretteCharges2025 (g : CanonGlobal) : List Charge :=
  (g.consumption.filter (fun s => s.good == .cigarettes)).map fun s =>
    charge .excise "Excise Tax" s.quantity id (fun _ => cigaretteDue2025 s)
      (event := "cigarettes") (bearer := .consumer)
      (statute := "CabinetDecision55/2019art2(a);CD52/2019arts12-14; minimumAED0.4perstick; https://tax.gov.ae/DataFolder/Files/Legislation/Decision%20no%2055%20of%202019%20%20%20excise%20price%20for%20tobbaco%20products.pdf")

/-- 2025 domestic qualifications. FDL8/2017 arts3/13/17/19/21/46;
ExecutiveRegulation CD52/2017 arts7/8/42/43/45 (selected articles as100/2024).
https://tax.gov.ae/en/legislation.aspx
Read the Ministry/FTA2025 Decree-Law consolidation and held ExecutiveRegulation;
selected provisions predate2025. Later2026healthcare/inputcredit changes are not used.
Separate prior12months/next30days registration totals include all art19 components;
unregistered treatment needs resident/noearlierliability facts. Registration is never
cancelled merely because currentturnover falls. The supplied life, margin, residential
and transport qualifications exclude zero-rated/cross-border transactions.
No input credits or registration-effective-date allocation is computed. -/
def aeDate (date : String) : Bool :=
  match date.splitOn "-" with
  | [ys, ms, ds] =>
    let month := ms.toNat?.getD 0
    let day := ds.toNat?.getD 0
    let days : List Nat := [31,28,31,30,31,30,31,31,30,31,30,31]
    ys == "2025" && ms.length == 2 && ds.length == 2 && month >= 1 && month <= 12
    && day >= 1 && day <= (days[month-1]?).getD 0
  | _ => false

def aeRate (good : Good) (raw : Lean.Json) (_date : String) : Option Int :=
  match good, TaxKernel.K.«sub».str raw with
  | .other, "aeOrdinaryDomestic" | .financial, "aeExplicitFinancialFee"
  | .insurance, "aeNonlifeContract" | .rent, "aeCommercialLease"
  | .transport, "aeDomesticSightseeing" => some 500
  | .financial, "aeImplicitFinancialMargin" | .insurance, "aeLifeContract"
  | .rent, "aeResidentialLeaseOverSixMonths" | .transport, "aeQualifyingLocalPassenger" => some 0
  | _, _ => none

def aeScopedStatute : String := "FDL8/2017arts3/13/17/19/21/46;CD52/2017arts7/8/42/43/45,selectedprovisionsas100/2024; https://tax.gov.ae/en/legislation.aspx"

def aeLineDate (raw : Lean.Json) (g : CanonGlobal) : String :=
  let date := TaxKernel.K.«date».str raw
  if date == "" then TaxKernel.K.«date».str g.raw else date

def aeBasketActive (g : CanonGlobal) : Bool :=
  (consumptionX g).any fun (_,x) => AeGlobal.AeScope.ofText x.sub == .scoped

def aeBasketRates (g : CanonGlobal) : List (Option Int) :=
  let raw := TaxKernel.K.«consumption».arr g.raw
  g.consumption.zipIdx.map fun (s,i) =>
    let line := (raw[i]?).getD Lean.Json.null
    if aeDate (aeLineDate line g) then aeRate s.good line (aeLineDate line g) else none

def aeBasketReady (g : CanonGlobal) : Bool :=
  g.year == 2025 && aeDate (TaxKernel.K.«date».str g.raw)
  && (consumptionX g).all (fun (s,x) => s.amount >= 0 && !x.imported)
  && (aeBasketRates g).all (·.isSome)

def aeBasket (g : CanonGlobal) : List Charge :=
  if g.consumption.isEmpty then [] else
  if !aeBasketActive g then [vat.basketCharge g.consumption "FDL 8/2017 art. 3 (5 %, via WAM); Exec. Reg. art. 40, 41 (zero), 42, 43, 45 (exempt)"] else
  if !aeBasketReady g then [] else
  let due := isum ((g.consumption.zip (aeBasketRates g)).map fun (s,r) =>
    let bp := r.getD 0
    divR .down (s.amount*bp) (BP+bp))
  [charge .vat vat.name (isum (g.consumption.map (·.amount))) id (fun _ => due)
    (eventTag := some .basket) (bearer := .consumer) (statute := aeScopedStatute)]

def aeRegime (g : CanonGlobal) : String := TaxKernel.K.«vatRegime».str (g.raw.getObjValD TaxKernel.K.«company».name)
def aeBusinessActive (g : CanonGlobal) : Bool := (aeRegime g).startsWith "ae"

def aeBusinessRates (g : CanonGlobal) : List (Option Int) :=
  let raw := TaxKernel.K.«sales».arr (g.raw.getObjValD TaxKernel.K.«company».name)
  g.company.sales.zipIdx.map fun (s,i) =>
    let line := (raw[i]?).getD Lean.Json.null
    if aeDate (aeLineDate line g) then aeRate s.good line (aeLineDate line g) else none

def aeBusinessReady (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  let past := TaxKernel.K.«vatRolling12MonthTotal».int co (-1)
  let future := TaxKernel.K.«vatExpectedNext30DayTotal».int co (-1)
  g.year == 2025 && aeDate (TaxKernel.K.«date».str g.raw)
  && g.company.inputs.isEmpty && TaxKernel.K.«inputVat».int co 0 == 0
  && g.company.sales.all (fun s => s.net >= 0 && !s.exported)
  && (aeBusinessRates g).all (·.isSome)
  && (if aeRegime g == "aeResidentUnregistered2025" then
      past >= 0 && past <= 375000 && past >= isum (g.company.sales.map (·.net))
      && future >= 0 && future <= 375000
      && TaxKernel.K.«vatThresholdTotalsComplete».bool co false
      && TaxKernel.K.«vatDomesticResident».bool co false
      && TaxKernel.K.«vatNoPriorRegistrationLiability».bool co false
      && (aeBusinessRates g).all (· == some 500)
    else aeRegime g == "aeRegistered2025")

def aeBusiness (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.sales.isEmpty then [] else
  if !aeBusinessActive g then [vat.businessCharge g.company "Exec. Reg. art. 7(1) (AED 375,000), art. 55 (apportionment)"] else
  if !aeBusinessReady g then [] else
  let due := if aeRegime g == "aeResidentUnregistered2025" then 0 else
    isum ((g.company.sales.zip (aeBusinessRates g)).map fun (s,r) => divR .down (s.net*r.getD 0) BP)
  [charge .vat vat.name (isum (g.company.sales.map (·.net))) id (fun _ => due)
    (eventTag := some .supplies) (bearer := .consumer) (statute := aeScopedStatute)]

def consumption : Family :=
  { name := "5111 VAT, 5121 excise tax", covers := [.vat, .excise],
    run := fun _ g _ =>
      aeBasket g
      ++ aeBusiness g
      ++ (if g.year == 2025 then
          exciseRuleCharges (excise.filter (fun r => r.good != .cigarettes)) g ++ cigaretteCharges2025 g
        else exciseRuleCharges excise g) }

def consumptionUnsupported (g : CanonGlobal) : List String :=
  (if aeBasketActive g && !g.consumption.isEmpty && !aeBasketReady g then
    ["5111 grade C: explicit2025domestic product qualification and validdate required; imports, unknown/mixed qualifications unpriced"] else []) ++
  (if aeBusinessActive g && g.entity == .company && !g.company.sales.isEmpty && !aeBusinessReady g then
    ["5111 grade C: establishedregistration or eligibleunregistered resident status, complete separate12month/30daytotals and no earlierregistrationliability required; inputs,exports,unknownstatus and invaliddates unpriced"] else []) ++
  (if g.consumption.any (·.good == .medicines) then ["medicines: zero-rating of designated medicines (Cabinet list) not read; taxed at 5 %"] else [])
  ++ (if !aeBasketActive g && g.consumption.any (·.good == .insurance) then ["insurance: life insurance exempt (art. 42), other insurance taxed: all taxed at 5 %"] else [])
  ++ (if g.consumption.any (fun s => s.good == .cigarettes || s.good == .tobaccoOther) then
    ["tobacco excise: the FTA standard price list floor (CD 52/2019 art. 13) not applied"] else [])
  ++ (if (consumptionX g).any (fun (s, x) => s.good == .nonAlcoholic && AeGlobal.AeSub.ofText x.sub == AeGlobal.AeSub.unstated) then
    ["nonAlcoholic lines without sub (softDrinks/sweetenedDrinks/energyDrinks): no excise applied"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .food, amount := 10500 } == 500
#guard vat.embedded { good := .education, amount := 10500 } == 0
#guard vat.net { turnover := 375000, sales := [{ good := .other, net := 375000 }] } == 0
-- a zero-rated supplier recovers its input tax (pro rata counts zero-rated supplies as taxable)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.net { turnover := 1000000, sales := [{ good := .education, net := 1000000 }], inputs := [{ good := .other, net := 200000 }] } == -10000

-- 100 % on the price before excise and VAT: 210 = 100 + 100 + 5 % VAT
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (excise.getD 2 default).dutyOn { good := .nonAlcoholic, amount := 210 } { sub := "energyDrinks" } == 100
#guard (excise.getD 0 default).dutyOn { good := .nonAlcoholic, amount := 1575 } { sub := "softDrinks" } == 500

end AeGlobal


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: Gregorian calendar, 2025 is not a leap year; month lengths 31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31; dates are YYYY-MM-DD as the input schema documents)
#guard (AeGlobal.aeDate "2025-01-31") && !(AeGlobal.aeDate "2025-01-32")
#guard (AeGlobal.aeDate "2025-02-28") && !(AeGlobal.aeDate "2025-02-29")
#guard (AeGlobal.aeDate "2025-03-31") && !(AeGlobal.aeDate "2025-03-32")
#guard (AeGlobal.aeDate "2025-04-30") && !(AeGlobal.aeDate "2025-04-31")
#guard (AeGlobal.aeDate "2025-05-31") && !(AeGlobal.aeDate "2025-05-32")
#guard (AeGlobal.aeDate "2025-06-30") && !(AeGlobal.aeDate "2025-06-31")
#guard (AeGlobal.aeDate "2025-07-31") && !(AeGlobal.aeDate "2025-07-32")
#guard (AeGlobal.aeDate "2025-08-31") && !(AeGlobal.aeDate "2025-08-32")
#guard (AeGlobal.aeDate "2025-09-30") && !(AeGlobal.aeDate "2025-09-31")
#guard (AeGlobal.aeDate "2025-10-31") && !(AeGlobal.aeDate "2025-10-32")
#guard (AeGlobal.aeDate "2025-11-30") && !(AeGlobal.aeDate "2025-11-31")
#guard (AeGlobal.aeDate "2025-12-31") && !(AeGlobal.aeDate "2025-12-32")
-- provenance: property (independent expected value: calendar, there is no month 13 and no day 0)
#guard !(AeGlobal.aeDate "2025-13-01") && !(AeGlobal.aeDate "2025-01-00")
-- B1 helper tests: end

-- B2 statute tests: begin (expected values hand-computed from the provisions quoted in this module's docstring; not the model's output)
-- provenance: statute (Cabinet Decision 52/2019 art. 12: "Tobacco and tobacco products 100% ... Sweetened drinks 50%", on the price before excise and the 5 % VAT, as quoted): a price of 2,100,000 incl. VAT and a 100 % excise is 1,000,000 + 1,000,000 + 5 %; 1,575,000 incl. VAT and a 50 % excise -> 500,000
#guard (AeGlobal.excise.getD 3 default).dutyOn { good := .cigarettes, amount := 2100000 } {} == 1000000
#guard (AeGlobal.excise.getD 4 default).dutyOn { good := .tobaccoOther, amount := 2100000 } {} == 1000000
#guard (AeGlobal.excise.getD 1 default).dutyOn { good := .nonAlcoholic, amount := 1575000 } { sub := "sweetenedDrinks" } == 500000
-- provenance: statute (VAT Executive Regulation art. 7(1): "The Mandatory Registration Threshold shall be AED 375,000"; 5 % standard rate, as quoted): taxable supplies 375,000 (not above the threshold) / 400,000
#guard AeGlobal.vat.net { turnover := 400000, sales := [{ good := .other, net := 400000 }] } == 20000
-- B2 statute tests: end
