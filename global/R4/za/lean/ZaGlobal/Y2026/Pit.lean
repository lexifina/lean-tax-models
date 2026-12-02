import ZaTax.Basic

/-! # South Africa 2026: normal tax on individuals, 2027 year of assessment (1 March 2026 - 28 February 2027)

The 2026 calendar key uses the 2027 assessment period. Act 3 of 2026 s. 2(3)(a) and Schedule I para. 1
apply to assessment years commencing on or after 1 March 2025. The Income Tax Act s. 6(2) rebates are
as amended by Act 19 of 2023 s. 3. B34-2026 proposals are not reflected pending enactment. -/

namespace ZaGlobal.Y2026.Pit
open TaxKernel

/-- Act 3 of 2026 s. 2(3)(a), Schedule I para. 1; the same enacted bands cover both calendar keys. -/
def sched26 : Schedule :=
  /- CALC-ZA-1 (2 Dec 2026): SARS, "Rates of Tax for Individuals", 2027 tax year (1 March 2026 - 28 February 2027),
     page updated 28.10.2026: 18 % to R245 100; 26 % to R383 100 (R44 118 at the band's start); 31 % to R530 200
     (R79 998); 36 % to R695 800 (R125 599); 39 % to R887 000 (R185 215); 41 % to R1 878 600 (R259 783); 45 % above
     (R666 339). The Budget 2026 rates announced on 25 February 2026 apply from 1 March 2026 (Income Tax Act
     s. 5 (2), Rates Bill B34-2026); the 2026 key had kept the 2025/26 table "pending enactment". -/
  Schedule.ofList [(0, 1800), (245100, 2600), (383100, 3100), (530200, 3600), (695800, 3900), (887000, 4100), (1878600, 4500)]
#guard [(245100, 44118), (383100, 79998), (530200, 125599), (695800, 185215), (887000, 259783), (1878600, 666339)].all
  (fun (x, t) => sched26.tax Rule.unitDown x = t)

/-- Income Tax Act s. 6(2)(a)–(c), as substituted by Act 19 of 2023 s. 3(1). -/
def rebate26 (age : Nat) : Int :=
  -- SARS 2027 tax year: primary R17 820, secondary (65 and older) R9 765, tertiary (75 and older) R3 249.
  17820 + (if age ≥ 65 then 9765 else 0) + (if age ≥ 75 then 3249 else 0)

def personTax26 (age : Nat) (ti : Int) : Int := pos (sched26.tax Rule.unitDown (pos ti) - rebate26 age)

-- SARS 2027 thresholds: R99 000 / R153 250 / R171 300 (guards changed from the 2026-year figures to these)
#guard personTax26 40 99000 = 0 ∧ personTax26 40 99006 > 0
#guard personTax26 65 153250 = 0 ∧ personTax26 65 153256 > 0
#guard personTax26 75 171300 = 0 ∧ personTax26 75 171306 > 0
#guard personTax26 40 1878600 - personTax26 40 1817000 = 25256

/-- Interest of a non-resident (in force for interest accruing from 1 March 2015, so for the whole 2027 year).
Income Tax Act s. 10(1)(h), as SARS states it ('Interest and dividends', 25 February 2026, official secondary, the
source of this model's other interest figures): "Interest earned by non-residents who are not physically present in
South Africa for more than 183 days during the 12 month period before the interest accrues, or the debt from which the
interest arises is not effectively connected to a fixed place of business of the non-resident in South Africa, is
exempt from income tax." An adult with `resident = false` is taken as not present unless `days.ZA` exceeds 183 (days in
the year stand for the 12 months before accrual); a fixed place of business is not an input (taken as absent). The
s. 6(2) rebates turn on age only (Act 19 of 2023 s. 3: "(b) a secondary rebate, if the taxpayer was ... 65 years of
age or older"), so they are unchanged for a non-resident. -/
def nonResNotPresent (j : Lean.Json) : Bool :=
  (match j.getObjVal? "resident" with | .ok (.bool false) => true | _ => false) &&
  (match j.getObjVal? "days" with | .ok d => decide (intField d "ZA" 0 ≤ 183) | _ => true)

/-- Withholding tax on interest paid to a foreign person (ss. 50A-50H; 15 % from 1 March 2015). SARS 'Withholding
Tax on Interest' (9.7.2025): "Interest paid is taxed at a final withholding tax rate of 15% where exemptions or reduced
rate does not apply." Exemptions (s. 50D; enacted as s. 37K by Act 7 of 2010 s. 58): "any amount of interest ...
(i) in respect of any government debt instrument; (ii) in respect of any listed debt instrument; (iii) in respect of
any debt owed by— (aa) any bank". Payer of the household aggregate: `incomePayers.interest.payer`; "bank" or
"government" is exempt, an absent or other payer bears 15 %. Treaty rates are not an input. -/
def wtiRate : Int := 1500

def interestPayerExempt (raw : Lean.Json) : Bool :=
  match raw.getObjVal? "incomePayers" with
  | .ok o => match o.getObjVal? "interest" with
    | .ok f => (match f.getObjVal? "payer" with | .ok (.str s) => s == "bank" || s == "government" | _ => false)
    | _ => false
  | _ => false

def out26 (c : Canon) : Out :=
  let n : Int := c.adults.length
  let share (x : Int) (i : Nat) : Int := if n = 1 then x else if i = 0 then half1 x else half2 x
  let js := arrField c.raw "adults"
  let nr (i : Nat) : Bool := match js[i]? with | some j => nonResNotPresent j | none => false
  let tis := (c.adults.zip (List.range c.adults.length)).map fun (a, i) =>
    (a.age, ZaTax.personTI a (if nr i then 0 else share c.interest i) (share c.rentalIncome i))
  let nrInt := sumInts ((List.range c.adults.length).map fun i => if nr i then pos (share c.interest i) else 0)
  let wti := if interestPayerExempt c.raw then 0 else divR .down (wtiRate * nrInt) BP
  let it := sumInts (tis.map fun (age, ti) => personTax26 age ti)
  let dt := divR .down (ZaTax.dividendsTaxRate * c.dividends) BP
  let ss := sumInts (c.adults.map fun a => ZaTax.uif.amount a.wages)
  Out.make c "ZA" "ZAR" it (surtaxes := [("dividendsTax", dt)] ++ (if wti ≠ 0 then [("withholdingTaxOnInterest", wti)] else []))
    (employeeSocial := ss)
    (detail := [Out.d "taxableIncome" (sumInts (tis.map (·.2))),
      Out.d "taxBeforeCredits" (sumInts (tis.map fun (_, ti) => sched26.tax Rule.unitDown (pos ti)))])
    (unsupported := (if c.capitalGains ≠ 0 then ["capital gains (Eighth Schedule inclusion and annual exclusion) not modelled"] else []) ++
      (if c.pensionContributions ≠ 0 then ["retirement-fund contribution deduction (s. 11F) not modelled"] else []) ++
      (if nrInt ≠ 0 then ["non-resident not present over 183 days: interest exempt from normal tax (s. 10(1)(h)); withholding tax on interest 15 % unless paid by a bank or government (ss. 50B, 50D); treaty rates and a fixed place of business are not inputs"] else []) ++
      ["medical scheme fees tax credit (s. 6A/6B): no contract input",
       "2027 year of assessment: uses the enacted schedule and rebates; the rates and rebates proposed in B34-2026 are not applied (at Introduction on 2026-11-27)",
       "2027 year: interest exemption (R23 800 / R34 500), UIF ceiling (R212 544) and dividends tax rate (20 %) not read for 2027; 2026-year values kept"])

def k26 : Country :=
  { ZaTax.country with
    name := "South Africa (2027 year of assessment)", year := "2026", compute := out26
    computeWith := fun _ c => out26 c }

def evidence : String :=
  "2027 year of assessment (1.3.2026-28.2.2027): SARS Rates of Tax for Individuals, 2027 tax year (page of 28.10.2026; Budget 2026, Rates Bill B34-2026, Income Tax Act s. 5 (2)): 18 % through R245 100; 45 % over R1 878 600; rebates R17 820 / R9 765 / R3 249 (s. 6 (2))."

def h1 : Canon := { id := "h", adults := [{ age := 40, wages := 500000, selfEmployment := 0, pension := 0 }] }
-- CALC-ZA-1: 2027 table: 79 998 + 31 % x (500 000 - 383 100) - 17 820 = 98 417 (the 2026-year table gives 100 272)
#guard (k26.computeWith [] h1).incomeTax = 98417
#guard (ZaTax.country.computeWith [] h1).incomeTax = 100272
-- s. 10(1)(h): a non-resident's R100 000 of interest is left out of taxable income (resident: R76 200 taxable after
-- the R23 800 exemption); present more than 183 days, it is taxed as a resident's.
def rawNR (days : Option Int) : Lean.Json :=
  let dayF : List (String × Lean.Json) := match days with
    | some d => [("days", Lean.Json.mkObj [("ZA", Lean.Json.num (Lean.JsonNumber.fromInt d))])]
    | none => []
  Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj ([("resident", Lean.Json.bool false)] ++ dayF)])]
def hRes : Canon := { id := "h", adults := h1.adults, interest := 100000 }
def hNR (days : Option Int) : Canon := { id := "h", adults := h1.adults, interest := 100000, raw := rawNR days }
#guard (k26.computeWith [] (hNR none)).incomeTax = 98417
#guard (k26.computeWith [] (hNR (some 200))).incomeTax = (k26.computeWith [] hRes).incomeTax
#guard (k26.computeWith [] hRes).incomeTax > 98417

end ZaGlobal.Y2026.Pit
