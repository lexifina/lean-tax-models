import FiGlobal.Y2026.Pit.Years
import TaxKernel.Keys

-- Copied from the vendored 1.x `FiTax/Household.lean` by y2026/tools/pit_copy.py (namespace FiTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# Finland 2025: the household (individual assessment; what still links spouses) and the contract output

Finland taxes each person separately (no joint filing). What links spouses ("puolisot", TVL 7 §: married, or
cohabiting with a common child) in this model: the child increase of the deficit-credit maximum goes to the spouse
with the larger state tax on earned income (TVL 131 § 1 mom), the unused part of one spouse's maximum raises the
other's (131 § 2 mom), and an unused deficit credit is deducted from the spouse's taxes on request (134 §; assumed
requested). The work-credit child increase is doubled only for a sole guardian who has no spouse (125 § 4 mom).
Investment income of a couple is split half and half (contract); unlisted-company dividends (extension field
`fiUnlistedDividends`, with the shares' net asset value `fiNetAssets`) belong to adult 1.
The lapsilisä (Lapsilisälaki) is a benefit of the family, with the single-parent supplement for one adult.
-/

namespace FiTax26
open TaxKernel Lean

/-- A JSON number in cents, half up. -/
def numCents (n : JsonNumber) : Int :=
  let d : Int := (10 : Int) ^ n.exponent
  (2 * n.mantissa * 100 + d) / (2 * d)

/-- A numeric field of a JSON object in cents (`dflt` if absent). -/
def centsField (j : Json) (k : String) (dflt : Int) : Int :=
  match j.getObjVal? k with
  | .ok (.num n) => numCents n
  | _ => dflt

def rawAdults (c : HouseholdLine) : List Json :=
  match c.raw.getObjVal? TaxKernel.K.«adults».name with
  | .ok (.arr a) => a.toList
  | _ => []

/-- Adult `i`'s field `k` in cents: from the raw line when present (keeps the cents), else 100 × the parsed unit. -/
def adultCents (c : HouseholdLine) (i : Nat) (k : String) (dflt : Int) : Int :=
  match (rawAdults c)[i]? with
  | some j => centsField j k (100 * dflt)
  | none => 100 * dflt

def topCents (c : HouseholdLine) (k : String) (dflt : Int) : Int := centsField c.raw k (100 * dflt)

/-- Spouses in the sense of TVL 7 §: married, or cohabiting with a (common) child. -/
def spouses (c : HouseholdLine) : Bool :=
  c.adults.length == 2 && (c.married || ((c.bool? "cohabiting").getD false && !c.children.isEmpty))

def minors (c : HouseholdLine) : Nat := (c.children.filter (fun k => k.age < 18)).length

/-- TVL 33 b §: unlisted dividends `d` on shares with net asset value `na` → (capital-income part, earned part). -/
def unlistedSplit (d na : Int) : Int × Int :=
  let ret := divR .down (unlistedReturnRate * pos na) BP
  let within := min (pos d) ret
  let cap := pctOf unlistedCapitalPart (min within unlistedLimit)
    + pctOf unlistedCapitalPartAbove (pos (within - unlistedLimit))
  (cap, pctOf unlistedEarnedPart (pos (pos d - within)))

/-- 1341/1990 §3 final-source-taxed interest, a part of aggregate `interest`.
`fiFinalSourceInterest` is the classified gross EUR amount, not a confirmation
flag; qualifying resident/product and collected-source-tax facts are required.
Generic interest is not classified automatically. 484/2012 §2(1), wording920/2024
in force1.1.2025 and unchanged2026, uses "puhtaan ansiotulon ja puhtaan pääomatulon".
TVL1535/1992 section139 (30December1993/1502): "Korkotulon lähdeverosta
annetussa laissa tarkoitettu korko ei ole tämän lain mukaan veronalaista tuloa."
Official https://www.finlex.fi/fi/lainsaadanto/1992/1535, version2026-10-09,
fetched2026-11-27, SHA2562b8528fbcddad5955f23140d22334d98baaf3e0ae47514f0241872317fbcd257.
The classified part is excluded from TVL capital income in2025/2026.
Payment-based source tax is separately modelled by FiGlobal.FinalInterest.
Original Yle provenance: jobs/ownfi/X4e_conditions.md. -/
def finalSourceInterestOf (c : HouseholdLine) : Int :=
  if c.year != 2025 && c.year != 2026 then 0 else
  min (pos (topCents c "interest" c.interest)) (pos (topCents c "fiFinalSourceInterest" 0))

/-- TVL139: classified source-taxed interest is outside taxable capital income;
other interest remains in the ordinary TVL assessment,2025/2026. -/
def householdCapital (c : HouseholdLine) : Int :=
  topCents c "interest" c.interest - finalSourceInterestOf c
    + pctOf listedDividendTaxable (topCents c "dividends" c.dividends)
    + topCents c "capitalGains" c.capitalGains + topCents c "rentalIncome" c.rentalIncome

/-- National Finland; TyEL395/2006 sections5,72,150,153: comparable
insured remuneration, not necessarily taxable wages. Official current source
https://www.finlex.fi/fi/lainsaadanto/2006/395 fetched2026-11-27,
SHA2567a49871af7e9aaa7304c46ec7cbe7be34918231c2df39a28b79380f1dc69d443.
72: "palkkaa, jota vastaavasta työstä Suomessa olisi maksettava".
TVL1535/1992 section96(1), wording22December2005/1115, applicable2025/2026:
"Verovelvollisella on oikeus vähentää puhtaasta ansiotulostaan lakisääteinen
 työntekijän eläkemaksu". Current official source fetched2026-11-27:
https://www.finlex.fi/fi/lainsaadanto/1992/1535
SHA2562b8528fbcddad5955f23140d22334d98baaf3e0ae47514f0241872317fbcd257.
Held2025-07-03 text SHA2562e5d61fc5b0780dabb846bfaf2113eb03ee3b5ff2f78bb5a69b8e66d28d0b591;
same operative96(1) words read. Existing assessment fact certifies contribution-
law coverage and inclusions/exclusions; never inferred from foreign wages.
Only2025/2026 keys: historical rate notices have not been read for this input.
ETK annual rate notice already cited by Params/2026Years: employee2025
"7,15"/"8,65" (53-62); employee2026 "7,3". Age17-67/YEL exclusions retained.
Insured base enters both cash contribution and TVL96 deduction via tyel. -/
def pensionBaseOf (c : HouseholdLine) (i : Nat) : Option Int :=
  if c.year != 2025 && c.year != 2026 then none else
  let j := ((rawAdults c)[i]?).getD Json.null
  let base := centsField j "socialContributionAssessmentBase" 0
  let employeeBase := centsField j "fiEmployeePensionInsuranceAssessmentBase" 0
  -- TyEL395/2006 5,72,153;TVL96(1): employee-only eligible assessment.
  if base > 0 then some base else if employeeBase > 0 then some employeeBase
  else if (j.getObjValAs? Bool "fiTerminationPaymentPensionBaseFixed").toOption.getD false then
    -- TyEL70/TVL96: the concept layer fixed the insured base before adding genuine termination income.
    if centsField j "terminationPayment" 0 > 0 then
      some (centsField j "fiTerminationPaymentPensionBase" 0)
    else none
  else none

/-- National Finland,2025/2026.555/1998 sections12,15,19(3):
"Ulkomaan työstä työansiona ... sitä palkkaa, jota vastaavasta työstä Suomessa
olisi maksettava." Applicable Finnish coverage and eligible comparable wages
are confirmed inputs. Official https://www.finlex.fi/fi/lainsaadanto/1998/555,
version2026-01-16, fetched2026-11-27, SHA256
ba3ac70a41efb283ae23a9b4a5a9cf0ff1bf260e3cd353a8578b4cda1edd0b8a.
TVL96(1) statutory contribution deduction; source at pensionBaseOf.
Existing positive common assessment takes precedence; otherwise employee-only
assessment fixed before taxable-income stacking. Ages18-64/YEL gates retained.
Vero official social-insurance-contributions table, updated8December2025,
SHA256903fade62184ccf744fcef422d6a515f8c9732952001875980d63a314f7f4b51:
"Employee's unemployment insurance contribution"2025"0.59%",2026"0.89%";
existing year-specific rates are unchanged. -/
def unemploymentBaseOf (c : HouseholdLine) (i : Nat) : Option Int :=
  if c.year != 2025 && c.year != 2026 then none else
  let j := ((rawAdults c)[i]?).getD Json.null
  let base := centsField j "socialContributionAssessmentBase" 0
  let employeeBase := centsField j "fiEmployeeUnemploymentInsuranceAssessmentBase" 0
  if base > 0 then some base else if employeeBase > 0 then some employeeBase else none

/-- National Finland, 2025/2026. Sairausvakuutuslaki (1224/2004) 18:15 (12.4.2019/535),
18:17 (22.12.2005/1113, 20.8.2010/700), 18:18 (22.12.2006/1264):
- 18:15: "Sairausvakuutuksen päivärahamaksu määrätään vakuutetun veronalaisen palkkatulon ja
  yrittäjätulon perusteella, ellei tässä laissa toisin säädetä."
  "Päivärahamaksua ei peritä, jos vuotuisen palkka- ja yrittäjätulon yhteismäärä alittaa
  14 000 euroa. Tuloraja tarkistetaan kalenterivuosittain työntekijän eläkelain 96 §:n
  1 momentissa tarkoitetulla palkkakertoimella."
- 18:17: "Tuloverolain 77 §:ssä tarkoitetusta ulkomaantyöskentelystä saatu ennakkoperintälain
  13 §:ssä tarkoitettu ennakonpidätyksen alainen palkka otetaan huomioon sairausvakuutuksen
  sairaanhoito- ja päivärahamaksun perusteeksi pantavaa tulon yhteismäärää vahvistettaessa".
- 18:18: "käytetään ulkomaantyötulon sijasta työeläkelaeissa tarkoitettua vakuutuspalkkaa".
Official https://www.finlex.fi/fi/lainsaadanto/2004/1224, fetched 2026-11-30,
SHA256 ff0bc051871889a0250600462a46a8ecf5135ddb90aaf1c0c3761fa25f82f7b1.
Vero official social-insurance-contributions table (updated 2025-12-08,
SHA256 903fade62184ccf744fcef422d6a515f8c9732952001875980d63a314f7f4b51):
2025 daily allowance 0.84% (floor 16,862 EUR); 2026 daily allowance 0.88% (floor 17,255 EUR).
Conditions: Finnish health-insurance coverage is an input fact (confirmed positive
socialContributionAssessmentBase or fiEmployeeHealthInsuranceAssessmentBase); age < 68
and annual threshold modelled in Assess.dailyAllowance; TVL 96(1) deduction retained. -/
def dailyBaseOf (c : HouseholdLine) (i : Nat) : Option Int :=
  if c.year != 2025 && c.year != 2026 then none else
  let j := ((rawAdults c)[i]?).getD Json.null
  let base := centsField j "socialContributionAssessmentBase" 0
  let employeeBase := centsField j "fiEmployeeHealthInsuranceAssessmentBase" 0
  if base > 0 then some base else if employeeBase > 0 then some employeeBase else none

/-- SVL 1224/2004 18:13, 18:15 and 11:4: confirmed YEL work income;
not trading profit. This input profile covers a constant full insured year,
first adult, no separate employment wages. Partial-year/change-of-base and
mixed YEL/employment salary assessments remain outside this profile.
Official Vero 2025/2026 annual figures: ownfi/X114_conditions.md. -/
def yelDailyBaseOf (c : HouseholdLine) (i : Nat) (age : Nat) (wages : Int) : Option Int :=
  if c.year != 2025 && c.year != 2026 then none else
  let insured := (c.bool? "fiYel").getD false
  let months := (c.raw.getObjValAs? Int "fiYelInsuredMonths").toOption.getD 12
  let base := topCents c "fiYelWorkIncome" 0
  if insured && i == 0 && age ≥ 18 && age < 68 && months == 12 && wages == 0 && base > 0 then some base else none

/-- Voluntary pension saving (2 Dec 2026). Tuloverolaki 54 d § 1 mom (as amended 27.6.2025/377): «Verovelvollisella on
oikeus vähentää 34 a §:ssä tarkoitetun oman eläkevakuutuksensa ja pitkäaikaissäästämissopimuksensa maksuja yhteensä
5 000 euroa vuodessa. Vähennyskelpoinen enimmäismäärä on kuitenkin 2 500 euroa, jos verovelvollisen työnantaja on
verovuonna maksanut verovelvolliselle ottamansa vapaaehtoisen yksilöllisen eläkevakuutuksen maksuja»; the deduction
is from capital income, and where the deductions exceed the taxable capital income the taxpayer has the special
deficit credit of 131 a and 132-134 § against the tax on earned income. `pensionContributions` are the first
adult's premiums of the year (cents); `fiEmployerPaidPensionInsurance` true halves the cap. The excess over capital
income goes through the person's deficit credit (30 %), within that credit's maximum. Tax year 2026. -/
def pensionSavingDeduction (c : HouseholdLine) : Int :=
  if c.year != 2026 then 0 else
  min (pos (topCents c "pensionContributions" c.pensionContributions))
    (if (c.bool? "fiEmployerPaidPensionInsurance").getD false then eur 2500 else eur 5000)

/-- The persons of a household. -/
def persons (c : HouseholdLine) : List Person :=
  let n := c.adults.length
  let cap := householdCapital c
  let (uc, ue) := unlistedSplit (topCents c "fiUnlistedDividends" 0) (topCents c "fiNetAssets" 0)
  let kids := minors c
  let sole := n == 1
  let yel := (c.bool? "fiYel").getD false
  (List.range n).zip c.adults |>.map fun (i, a) =>
    { age := a.age, wages := adultCents c i "wages" a.wages, selfEmp := adultCents c i "selfEmployment" a.selfEmployment,
      pension := adultCents c i "pension" a.pension,
      earnedDiv := if i = 0 then ue else 0,
      capital := (if n = 1 then cap else if i = 0 then half1 cap else half2 cap) + (if i = 0 then uc else 0)
        - (if i = 0 then pensionSavingDeduction c else 0),
      kids := kids, sole := sole, yel := yel && i = 0,
      yleExcludedInterest := 0, --TVL139 already removes source interest from capital;484/2012 section2(1).
      pensionWages := pensionBaseOf c i,
      unemploymentWages := unemploymentBaseOf c i, --555/1998 section19;TVL96(1).
      dailyWages := dailyBaseOf c i, -- SVL 1224/2004 18:15, 17-18; TVL 96(1).
      yelWorkIncome := yelDailyBaseOf c i a.age (adultCents c i "wages" a.wages), yelYear := c.year, taxYear := c.year }

/-- One person without a spouse: the deficit credit against their own taxes. -/
def finishAlone (st : Stage) (p : Person) (inc : Int) : Result :=
  let (cr, _) := deficitCredit p inc
  let (t, lost) := applyDeficit st.afterWork cr
  { st, final := t, capitalTax := st.capitalTax, deficitUsed := cr - lost, deficitLost := lost }

/-- Two spouses: 131 § 1 mom (child increase to the larger state tax), 131 § 2 mom (unused maximum), 134 § (transfer
of the unused credit). -/
def finishCouple (sa sb : Stage) (pa pb : Person) (n : Nat) : Result × Result :=
  let inc := deficitChildInc n
  let aGets := sa.afterWork.state ≥ sb.afterWork.state
  let incA := if aGets then inc else 0
  let incB := if aGets then 0 else inc
  let (ca0, shA) := deficitCredit pa incA
  let (cb0, shB) := deficitCredit pb incB
  let roomA := pos (deficitMax + incA - shA)
  let roomB := pos (deficitMax + incB - shB)
  let ca := if shA > deficitMax + incA then min shA (deficitMax + incA + roomB) else ca0
  let cb := if shB > deficitMax + incB then min shB (deficitMax + incB + roomA) else cb0
  let (ta, la) := applyDeficit sa.afterWork ca
  let (tb, lb) := applyDeficit sb.afterWork cb
  let (tb2, la2) := applyDeficit tb la
  let (ta2, lb2) := applyDeficit ta lb
  ({ st := sa, final := ta2, capitalTax := sa.capitalTax, deficitUsed := ca - la2, deficitLost := la2 },
   { st := sb, final := tb2, capitalTax := sb.capitalTax, deficitUsed := cb - lb2, deficitLost := lb2 })

/-- All persons' results. -/
def results (r : Rates) (c : HouseholdLine) : List Result :=
  let ps := persons c
  let sts := match ypFor c.year with
    | some q => ps.map (stageY q r)
    | none => ps.map (stage r)
  match ps, sts with
  | [pa, pb], [sa, sb] =>
    if spouses c then
      let (ra, rb) := finishCouple sa sb pa pb (minors c)
      [ra, rb]
    else [finishAlone sa pa (deficitChildInc (minors c)), finishAlone sb pb 0]
  | _, _ => (ps.zip sts).map fun (p, s) => finishAlone s p (deficitChildInc (minors c))

/-- Insertion sort, oldest first (structural, so `decide` can evaluate it). -/
def insertDesc (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: t => if a ≥ b then a :: b :: t else b :: insertDesc a t

def sortDesc : List Nat → List Nat
  | [] => []
  | a :: t => insertDesc a (sortDesc t)

/-- Lapsilisä per month (cents): children under 17, the oldest counted first, the under-3 increase and the
single-parent supplement. -/
def childBenefitMonth (ages : List Nat) (single : Bool) : Int :=
  let elig := sortDesc (ages.filter (· < childBenefitAgeLimit))
  let rec go : List Nat → Nat → Int
    | [], _ => 0
    | a :: rest, i =>
      childBenefitBase i + (if a < 3 then childBenefitUnder3 else 0) + (if single then childBenefitSingle else 0)
        + go rest (i + 1)
  go elig 0

def childBenefit (c : HouseholdLine) : Int :=
  let single := !c.married && !(c.bool? "cohabiting").getD false -- Lapsilisälaki 796/1992 7 § 3 mom.
  -- Y2026 (builder 2): lapsilisa 2026 unchanged (research): the 2025 amounts
  match (if c.year = 2026 then none else ypFor c.year) with
  | some q =>
    -- the year's single-parent supplement and the months with the under-3 increase (round 8)
    let elig := sortDesc ((c.children.map (·.age)).filter (· < childBenefitAgeLimit))
    let rec go : List Nat → Nat → Int
      | [], _ => 0
      | a :: rest, i =>
        -- 1218/2019 section 7(2): "neljännestä lapsesta 163,24 euroa" and "192,69" is
        -- the 1299/2023 amount from 2024; "182,69" applies to each later child in 2022-2023.
        q.cbMonths * (childBenefitBase i - (if (q.year == 2022 || q.year == 2023) && i >= 3 then 1000 else 0))
          + (if a < 3 then (q.under3Months : Int) * childBenefitUnder3 else 0)
          + (if single then q.cbMonths * q.cbSingle else 0) + go rest (i + 1)
    go elig 0
  | none => 12 * childBenefitMonth (c.children.map (·.age)) single

def sumBy (l : List Result) (f : Result → Int) : Int := l.foldl (fun a x => a + f x) 0

/-- Cents → whole euros, half up (the contract's unit). -/
def toEur (x : Int) : Int := divR .halfUp x 100

/-- The rates of a household: Helsinki by default; `municipalRateBp` / `churchRateBp` override. -/
def ratesOf (c : HouseholdLine) : Rates :=
  { municipal := (c.int? "municipalRateBp").getD (match ypFor c.year with | some q => q.average | none => averageMunicipalRate), -- no municipality stated: weighted national average rate of the year (Kuntaliitto), as used by OECD Taxing Wages and Eurostat earn_nt_net
    church := (c.int? "churchRateBp").getD 0 }

def personJson (x : Result) : Json :=
  Json.mkObj [("netEarnedCents", toJson x.st.netEarned), ("contributionsCents", toJson x.st.contributions),
    ("pensionDeductionCents", toJson x.st.pensionDed), ("basicDeductionCents", toJson x.st.basicDed),
    ("taxableEarnedCents", toJson x.st.taxable), ("stateTaxBeforeCreditsCents", toJson x.st.stateBefore),
    ("workCreditCents", toJson x.st.workCredit), ("stateTaxCents", toJson x.final.state),
    ("municipalTaxCents", toJson x.final.municipal), ("medicalCents", toJson x.final.medical),
    ("churchTaxCents", toJson x.final.church), ("capitalTaxCents", toJson x.capitalTax),
    ("yleCents", toJson x.st.yle), ("deficitCreditUsedCents", toJson x.deficitUsed),
    ("deficitCreditLostCents", toJson x.deficitLost)]

/-- The four OECD lines at the national average municipal rate (7,54 %, no church tax), in cents. -/
def oecdLines (c : HouseholdLine) : List (String × Json) :=
  let avg := match ypFor c.year with | some q => q.average | none => averageMunicipalRate
  let rs := results { municipal := avg, church := 0 } c
  [("oecd754_CGITFP_cents", toJson (sumBy rs Result.stateTotal + sumBy rs (·.st.yle))),
   ("oecd754_SLT_cents", toJson (sumBy rs Result.local)),
   ("oecd754_EECSSC_cents", toJson (sumBy rs Result.employee))]

def out (c : HouseholdLine) : Out :=
  let r := ratesOf c
  let rs := results r c
  let cb := childBenefit c
  Out.make c "FI" "EUR" (toEur (sumBy rs Result.stateTotal))
    (surtaxes := [("yleisradiovero", toEur (sumBy rs (·.st.yle)))])
    (localIncomeTax := toEur (sumBy rs Result.local))
    (employeeSocial := toEur (sumBy rs Result.employee))
    (benefits := toEur cb)
    (detail := [Out.d "taxableIncome" (toEur (sumBy rs (·.st.taxable))),
      Out.d "taxBeforeCredits" (toEur (sumBy rs (·.st.stateBefore))),
      Out.d "taxableIncomeCents" (sumBy rs (·.st.taxable)),
      Out.d "taxBeforeCreditsCents" (sumBy rs (·.st.stateBefore)),
      Out.d "workCreditCents" (sumBy rs (·.st.workCredit)),
      Out.d "childBenefitCents" cb,
      Out.d "municipalRateBp" r.municipal, Out.d "churchRateBp" r.church,
      Out.dBool "spouses" (spouses c),
      ("persons", Json.arr (rs.map personJson).toArray)] ++
      (if finalSourceInterestOf c > 0 then [("yleExcludedFinalSourceInterestCents", toJson (finalSourceInterestOf c))] else []) ++ oecdLines c)
    -- Y2026 (builder 2)
    (unsupported := (if c.year = 2026 then ["2026: TyEL 53-62 at the single 7,30 % (B), the elaketulovahennys reduction (22 500 / 19,6 %), lisavero rate 5,85 %, capital income tax and Yle at 2025 values (not re-read); union fees not deductible from 2026 (not an input)"] else [])
      ++ (if (ypFor c.year).isSome && c.year != 2026 then ["tax years 2022-2024: the deficit credit's first-home increase (131 §, until 2024) "
        ++ "follow the 2025 rules; capital income tax (124 § 2 mom, 785/2012) and eläketulon lisävero (124 § 4 mom, "
        ++ "1510/2016) are the same wording in all four years"] else []) ++ (if c.adults.any (fun a => a.selfEmployment ≠ 0) then
        ["selfEmployment: taxed as earned income from work; YEL contributions and the business-income split are not modelled; a business loss (negative selfEmployment) is not deducted from earned income (TVL 119 §: carried forward against business income for 10 years, or on claim from capital income under 59 §; neither modelled)"]
      else []) ++
      (if c.charitable ≠ 0 || (c.pensionContributions ≠ 0 && c.year != 2026) then
        ["charitable / pensionContributions: not deductible in this model (TVL 98 a § gifts to universities only)"]
      else []) ++
      (if c.pensionContributions ≠ 0 && c.year == 2026 then
        ["pensionContributions: deducted from the first adult's capital income as premiums of a voluntary pension insurance or long-term savings contract (TVL 54 d §: at most 5 000 euros, 2 500 with fiEmployerPaidPensionInsurance), the excess through the deficit credit; the contract conditions of 54 d § 2-3 mom are taken as met; payouts (capital income, 34 a §) are not an input"]
      else []) ++ (if finalSourceInterestOf c > 0 then
        ["Source-taxed interest is outside ordinary TVL income; separate source-tax payment amounts are accounted for in the global profile with supplied payment facts."]
      else []))

end FiTax26

-- B7 statute tests: begin (euro cents, 2026; expected differences by arithmetic from the anchored TVL 54 d § cap (FiGlobal/Anchors.lean); not the model's output)
section B7Pension
private def b7c (pc : Nat) (employer : Bool) : TaxKernel.HouseholdLine :=
  match TaxKernel.parseCanon (Lean.Json.mkObj [("id", "f"), ("year", (2026 : Nat)), ("interest", (10000 : Nat)), ("pensionContributions", pc),
    ("fiEmployerPaidPensionInsurance", employer), ("adults", Lean.Json.arr #[Lean.Json.mkObj [("age", (40 : Nat)), ("wages", (50000 : Nat))]])]) with
  | .ok c => c
  | .error _ => { id := "" }
/- Tuloverolaki 54 d § (2026): voluntary pension insurance premiums are deducted from capital income, at most 5 000 euros
   (2 500 euros when the employer has paid pension insurance premiums for the taxpayer). Premiums 6 000: 5 000 less
   capital income (500 000 cents); 3 000: 300 000; with employer-paid insurance, 6 000: 250 000. -/
-- provenance: statute (Tuloverolaki 54 d §, via anchor anchor_FiTax26_pensionSavingDeduction_2026)
#guard [((FiTax26.persons (b7c 0 false)).head?.map (·.capital)).getD 0 - ((FiTax26.persons (b7c 6000 false)).head?.map (·.capital)).getD 0, ((FiTax26.persons (b7c 0 false)).head?.map (·.capital)).getD 0 - ((FiTax26.persons (b7c 3000 false)).head?.map (·.capital)).getD 0, ((FiTax26.persons (b7c 0 true)).head?.map (·.capital)).getD 0 - ((FiTax26.persons (b7c 6000 true)).head?.map (·.capital)).getD 0] == [500000, 300000, 250000]
end B7Pension
-- B7 statute tests: end
