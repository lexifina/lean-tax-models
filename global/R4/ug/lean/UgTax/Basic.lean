import TaxKernel.World
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Uganda: income tax of a resident individual, Income Tax Act (Revised Edition text in force 2024-12-23),
year of income 1 July 2024 - 30 June 2025

Year: the Act's "year of income" is "the period of twelve months ending on 30th June" (s. 2). The year beginning in
2025 (2025/26) would follow any Income Tax (Amendment) Act 2025; none was reachable (ULII lists none for 2025 in its
legislation index, the Parliament's "Acts" pages stop at 2024), so the model is the year 2024/25 (CONTRACTWORLD: the
statute's latest accessible text is the earlier year).

Sources (files in `ug/law/`):
* Income Tax Act as in the Revised Edition, version 2024-12-23 (ULII, Internet Archive capture 2025-10-20 of
  ulii.org/en/akn/ug/act/1997/11/eng@2024-12-23; ULII answers scripts 403, not bypassed): s. 6(1) "The chargeable income
  of an individual for a year of income is charged to income tax at the rates prescribed in Part I of Schedule 4";
  Schedule 4 Part I para. 1: "Not exceeding Ushs. 2,820,000 | Nil | Exceeding Ushs. 2,820,000 but not exceeding Ushs.
  4,020,000 | 10% of the amount by which chargeable income exceeds Ushs. 2,820,000. | ... not exceeding Ushs. 4,920,000
  | Ushs. 120,000 plus 20% ... | Exceeding Ushs. 4,920,000 | (a) Ushs. 300,000 plus 30% of the amount by which
  chargeable income exceeds shs. 4,920,000; and (b) where the chargeable income of an individual exceeds Ushs.
  120,000,000 an additional 10% charged on the amount by which chargeable income exceeds Ushs. 120,000,000."
* Income Tax (Amendment) Act 2024 (Parliament of Uganda, cmis.parliament.go.ug, `ita_amend_2024.pdf`): amends the
  First and Third Schedules (withholding on payment-service-provider commissions) only; the individual rates are
  unchanged for 2024/25.
* National Social Security Fund Act (ULII version 2022-01-07, `nssf_2022-01-07.html`)
  s. 12(1): "the employee's share of a standard contribution of 5 percent calculated on the total wages paid during
  that month"; s. 11(1): standard contribution "of 15 percent". No ceiling. Income Tax Act s. 22(3)(h) disallows "a contribution or similar
  payment made to a retirement fund by the employee either for the benefit of the employee or for the benefit
  of any other person"; the employee contribution remains outside deductions on both 2025/2026 keys.
* Local service tax: Local Governments Act s. 83(2)(b) (Global law `uganda/national/acts/local-governments/sec-083.md`)
  levies it "on all persons in gainful employment"; its rates are not in the consolidated Act (Schedule not in the
  record): not modelled.
-/

namespace UgTax
open TaxKernel

/-- Schedule 4 Part I para. 1 (resident individuals), annual, with the 10 % addition above 120,000,000 as a band. -/
def sched : Schedule :=
  Schedule.ofList [(0, 0), (2820000, 1000), (4020000, 2000), (4920000, 3000), (120000000, 4000)]

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide
def nssfRate : Int := 500

def pct (bp x : Int) : Int := divR .down (bp * x) BP

/-- National Uganda, Income Tax Act Cap. 338, held Revised Edition 2024-12-23:
https://ulii.org/en/akn/ug/act/1997/11/eng@2024-12-23
world/B10-anglophone-africa/ug/law/ita_2024-12-23.html
SHA256 6c32f938c0a3077fecaa696813843e70cc38f4fbc10b1b117e06393e526e5443.
Ss. 17(1)(c), 20(1)(a): "property income" includes "interest".
S. 139(a),(e): financial-institution interest to resident individuals and BoU
Government-security interest are final and "not aggregated with the other income".
S. 146(3): non-final tax "is credited against the tax assessed on the payee".
These inclusion/finality rules apply to keys 2025 and 2026; key 2027 uses its own scale.
2026 current-year confirmation: official URA Guide to Taxation FY2025/26, Eighth Edition,
2025-12-09, https://ura.go.ug/wp-content/uploads/2025/12/TAXATION-HANDBOOK-FY-2025-26-1.pdf,
held jobs/ownug/ura2025_26_guide.pdf, SHA256
2d217a0a4b787dc66e22b67ebcf00e46a61b66df5c4d6fbf15e512096b3dbd57,
annual table and interest withholding/credit passages read. -/
def interestString (j : Lean.Json) (key : String) : String :=
  match j.getObjValAs? String key with | .ok x => x | _ => ""

def interestMeta (j : Lean.Json) : Lean.Json :=
  match j.getObjVal? TaxKernel.K.«incomePayers».name with
  | .ok o => match o.getObjVal? TaxKernel.K.«interest».name with | .ok x => x | _ => Lean.Json.null
  | _ => Lean.Json.null

/-- The household model covers domestic interest of resident individuals. Explicit
foreign source or another recipient capacity requires a separate assessment; no
individual rate is substituted for the unmodelled recipient rules (ITA ss. 17, 139). -/
def interestSupported (j : Lean.Json) : Bool :=
  !(TaxKernel.K.«foreign».bool j || TaxKernel.K.«trustee».bool j ||
    TaxKernel.K.«residentRetirementFund».bool j || TaxKernel.K.«exemptOrganisation».bool j)

def interestScopeMessage : String :=
  "1100 interest income: foreign source or trustee, resident retirement fund, or exempt organisation recipient requires separate assessment; amount not computed"

def interestScopeNotes (c : HouseholdLine) : List String :=
  let aggregate := pos c.interest != 0 && !(interestSupported (interestMeta c.raw))
  let records := (TaxKernel.K.«incomes».arr c.raw).any (fun j => interestString j "kind" == "interest" &&
    pos (TaxKernel.K.«amount».int j) != 0 && !(interestSupported j))
  if aggregate || records then [interestScopeMessage] else []

def interestFinal (j : Lean.Json) : Bool :=
  let payer := interestString j "payer"
  let instrument := interestString j "instrument"
  let excluded := TaxKernel.K.«trustee».bool j || TaxKernel.K.«residentRetirementFund».bool j || TaxKernel.K.«exemptOrganisation».bool j
  !excluded && (payer == "bank" || payer == "financialInstitution" ||
    (payer == "bankOfUganda" && (instrument == "treasuryBill" || instrument == "governmentSecurity")))

/-- Sch. 4 Part IX: "15%" ordinary interest; Government securities "twenty percent"
up to ten years / "ten percent" at least ten years. Exact ten-year overlap requires review. -/
def interestRate (j : Lean.Json) : Int :=
  if interestString j "payer" == "bankOfUganda" && interestFinal j then
    let years := TaxKernel.K.«maturityYears».int j (-1)
    if years < 0 || years == 10 then 0 else if 10 < years then 1000 else 2000
  else 1500

/-- Aggregate ownership is split as in the existing household adapter; explicit income
records retain their person's index. Foreign-source credits remain outside this rule. -/
def interestShare (c : HouseholdLine) (i : Nat) : Int :=
  let source := interestMeta c.raw
  let x := if !(interestSupported source) || interestFinal source then 0 else pos c.interest
  let aggregate := if 2 ≤ c.adults.length then
      if i == 0 then half1 x else if i == 1 then half2 x else 0
    else if i == 0 then x else 0
  aggregate + sumInts ((TaxKernel.K.«incomes».arr c.raw).toList.filterMap fun j =>
    if interestString j "kind" == "interest" && !(TaxKernel.K.«foreign».bool j) &&
        TaxKernel.K.«person».int j == Int.ofNat i && interestSupported j && !(interestFinal j) then
      some (pos (TaxKernel.K.«amount».int j)) else none)

def personWithInterest (a : Adult) (interest : Int) : Int × Int × Int :=
  let w := pos a.wages
  let nssf := perPeriod 12 (fun m => pct nssfRate (pos m)) w
  let ci := w + pos interest -- ITA ss. 15, 17(1)(c), 20(1)(a): ordinary interest is assessable.
  (sched.tax Rule.unitDown ci, ci, nssf)

def person (a : Adult) : Int × Int × Int := personWithInterest a 0

def out (c : HouseholdLine) : Out :=
  let ps := c.adults.zipIdx.map fun (a, i) => personWithInterest a (interestShare c i)
  let unsup :=
    interestScopeNotes c ++
    (if (c.adults.map (·.selfEmployment)).any (· ≠ 0) then ["business income not modelled"] else []) ++
    (if c.dividends ≠ 0 || interestFinal (interestMeta c.raw) then ["final withholding on dividends and specified interest is computed in the global interface"] else []) ++
    (if c.rentalIncome ≠ 0 then ["rental income: separate rental tax (Schedule 4 Part II) not modelled"] else []) ++
    (if c.capitalGains ≠ 0 then ["capital gains not modelled"] else []) ++
    (if (c.adults.map (·.pension)).any (· ≠ 0) then ["pensions not modelled"] else [])
  Out.make c "UG" "UGX" (sumInts (ps.map (·.1))) (employeeSocial := sumInts (ps.map (·.2.2)))
    (detail := [Out.d "chargeableIncome" (sumInts (ps.map (·.2.1))),
      Out.dStr "year" "year of income 2024/25 (1 July 2024 - 30 June 2025)",
      Out.dStr "note" "individual taxation; Schedule 4 Part I rates on employment and assessable interest income; NSSF 5 % not deductible"])
    (unsupported := unsup ++ ["local service tax (Local Governments Act s. 83): rates not in the consolidated Act",
      "Income Tax (Amendment) Act 2025 (if any) not reached: year 2024/25 modelled"])

def country : Country := { code := "UG", name := "Uganda (Income Tax Act)", currency := "UGX", year := "2024/25", compute := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide

/- The printed fixed amounts of Schedule 4 Part I: 120,000 at 4,020,000 and 300,000 at 4,920,000. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sched.tax Rule.unitDown 4020000 = 120000
#guard sched.tax Rule.unitDown 4920000 = 300000
/- Above 120,000,000 the marginal rate is 40 % (30 % + the additional 10 %). -/
#guard sched.rate 120000000 = 4000 ∧ sched.rate 119999999 = 3000

end UgTax
