import NzTax.Model
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# New Zealand: the canonical household (contract) in, the contract's output out

* Individual assessment (no joint return in New Zealand). Two adults are partners (married, civil union or de facto:
  Working for Families tests a "partner", which includes a de facto partner), whether or not `married` is set.
* Household investment income (interest, dividends, rent) and gifts are split equally between partners (`half1`,
  `half2`). Ordinary domestic cash dividends before withholding are fully imputed by default. For 2025 and 2026,
  `nzUnimputedDividends` is the whole-dollar part of `dividends` paid without an attached credit (ITA 2007 s CD 15).
* Capital gains: New Zealand has no general capital gains tax; gains on long-held listed shares held as an investor
  are not income (they are reported as untaxed; the bright-line test applies to residential land, not shares).
* `pension`: taxed as income; at age 65+ it is taken to be NZ Superannuation for the default IETC calculation.
  For 2025 and 2026, `adults[i].nzSuperFullYear: true` declares receipt in every month, independently of age.
* Children: dependent if under 18 (Working for Families); Best Start for a child aged 0 (first year, no income test,
  born before 1 April 2026) or aged 1-2 (abated).
* Extra input fields: `adults[i].studentLoan` (bool) adds the student loan repayment to `detail` (not a tax).
* `pensionContributions` (KiwiSaver member contributions) are not deductible and change no tax; the KiwiSaver
  government contribution is not modelled (listed in `unsupported` when contributions are given).
* Output: `incomeTax` = sum over persons of tax on taxable income − imputation credits used − IETC − donation
  credit (whole dollars, rounded half away from zero from cents; may be negative when refundable donation credit
  exceeds tax liability, CONTRACT.md line 33); `employeeSocial` = ACC earners' levy (whole dollars); `benefits` =
  Working for Families (FTC + IWTC + MFTC + Best Start) (+ 2022 cost of living payment / 2026-27 KiwiSaver government
  contribution where applicable; donation credit refund is booked in `incomeTax`, not `benefits`); `detail` carries
  every figure in cents as dollars with two decimals.
-/

namespace NzTax
open TaxKernel Lean

/-- Cents to whole dollars, half away from zero (symmetric for negative refundable credits). -/
def toDollars (c : Int) : Int := if c ≥ 0 then (c + 50) / 100 else -((-c + 50) / 100)

/-- Cents as a JSON number of dollars with two decimals. -/
def money (c : Int) : Json := Json.num { mantissa := c, exponent := 2 }

def dm (k : String) (c : Int) : String × Json := (k, money c)

def adultStudentLoan (c : HouseholdLine) (i : Nat) : Bool :=
  match c.raw.getObjVal? TaxKernel.K.«adults».name with
  | .ok a => match a.getArrVal? i with
    | .ok ad => match ad.getObjVal? TaxKernel.K.«studentLoan».name with
      | .ok b => b.getBool?.toOption.getD false
      | .error _ => false
    | .error _ => false
  | .error _ => false

/-- The supplied eligible-period fact; absence and JSON null are neutral. -/
def adultIetcMonthsField (c : HouseholdLine) (i : Nat) : Option Json :=
  match c.raw.getObjVal? TaxKernel.K.«adults».name with
  | .ok a => match a.getArrVal? i with
    | .ok ad => match ad.getObjVal? TaxKernel.K.«nzIetcEligibleMonths».name with
      | .ok .null => none
      | .ok j => some j
      | .error _ => none
    | .error _ => none
  | .error _ => none

/-- Invalid supplied counts grant no credit and are reported in `unsupported`.
The count incorporates residence and benefit/WFF exclusions for each whole month;
these monthly facts cannot be inferred from the annual income or annual WFF amount. -/
def adultIetcMonths (c : HouseholdLine) (i : Nat) : Option Int :=
  if c.year != 2025 && c.year != 2026 then none else
  match adultIetcMonthsField c i with
  | none => none
  | some j => match j.getInt? with
    | .ok n => some (if 0 ≤ n ∧ n ≤ 12 then n else 0)
    | .error _ => some 0

def adultIetcMonthsUnsupported (c : HouseholdLine) (i : Nat) : Bool :=
  match adultIetcMonthsField c i with
  | none => false
  | some j =>
    if c.year != 2025 && c.year != 2026 then true else
    match j.getInt? with
    | .ok n => !(decide (0 ≤ n ∧ n ≤ 12))
    | .error _ => true

structure HouseholdResult where
  persons : List PersonOut
  wff : Wff
  ietcAllowed : List Bool
  deriving Repr

def unimputedDividendPart (c : HouseholdLine) : Option Int :=
  match c.raw.getObjVal? TaxKernel.K.«nzUnimputedDividends».name with
  | .error _ | .ok .null => some 0
  | .ok field => do
    let amount ← field.getInt?.toOption
    guard ((c.year == 2025 || c.year == 2026) && decide (0 ≤ amount ∧ amount ≤ c.dividends))
    return amount

/-- The persons of a household, with investment income split equally; extension: `"investmentTo": 1` or `2` puts
all of it (interest, dividends, rent, gifts) on that adult (for the income-splitting scans). -/
def personsRaw (c : HouseholdLine) : List PersonIn :=
  let two := c.adults.length == 2
  let to := (c.int? "investmentTo").getD 0
  let sh1 (x : Int) := if !two then x else if to == 1 then x else if to == 2 then 0 else half1 x
  let sh2 (x : Int) := if !two then 0 else if to == 2 then x else if to == 1 then 0 else half2 x
  c.adults.zipIdx.map fun (a, i) =>
    let f := if i == 0 then sh1 else sh2
    let recordCash := if c.year == 2025 || c.year == 2026 then
      pos (((TaxKernel.K.«_nzRecordDividendCash».arr c.raw).getD i Json.null).getInt?.toOption.getD 0) else 0
    { age := a.age, wages := a.wages, selfEmployment := a.selfEmployment, pension := a.pension,
      interest := f c.interest, dividends := f c.dividends + recordCash, rental := f c.rentalIncome, gifts := f c.charitable,
      unimputedDividends := f ((unimputedDividendPart c).getD 0) + recordCash,
      studentLoan := adultStudentLoan c i, ietcEligibleMonths := adultIetcMonths c i }

/-- N1 (30 Nov 2026), income year 2026-27 only: an adult whose `resident` or `taxResident` key is false is not resident in
New Zealand. Income Tax Act 2007 (version as at 1 January 2026) s RF 2(1)(a)(i), (iv), (3)(a), (d), (4): a non-resident's
New Zealand dividends and interest from a non-associated payer are non-resident passive income, and the tax withheld under
Part R is the final liability; s RF 7(2): payment x 0.15; s RF 8(1)(d), (2): a dividend not fully imputed x 0.3;
s LC 13(1)(h): the IETC requires that the person "is resident in New Zealand". -/
def adultNonResident (c : HouseholdLine) (i : Nat) : Bool :=
  c.year == 2026 &&
    (let a := (TaxKernel.K.«adults».arr c.raw).getD i Json.null
     a.getObjValD TaxKernel.K.«resident».name == Json.bool false || a.getObjValD TaxKernel.K.«taxResident».name == Json.bool false)

/-- The persons, with a non-resident adult's dividends and interest taken off the scale (s RF 2(4)). -/
def personsOf (c : HouseholdLine) : List PersonIn :=
  (personsRaw c).zipIdx.map fun (x, i) =>
    if adultNonResident c i then { x with interest := 0, dividends := 0, unimputedDividends := 0 } else x

/-- Final NRWT in cents (s RF 7, s RF 8) on each non-resident adult's dividends and interest. -/
def nrwtTotal (c : HouseholdLine) : Int :=
  sumInts ((personsRaw c).zipIdx.map fun (x, i) =>
    if !adultNonResident c i then 0 else
      nzd (pos x.interest) * 15 / 100 + nzd (pos (x.dividends - x.unimputedDividends)) * 15 / 100
        + nzd (pos x.unimputedDividends) * 30 / 100)

def nzSuper (x : PersonIn) : Bool := x.age ≥ 65 && x.pension > 0

def adultNzSuperFullYear (c : HouseholdLine) (index : Nat) : Bool :=
  (c.year == 2025 || c.year == 2026) &&
    boolField ((TaxKernel.K.«adults».arr c.raw).getD index Json.null) "nzSuperFullYear"

def householdCalc (c : HouseholdLine) : HouseholdResult :=
  let y2024 := c.year == 2024
  let p := paramsFor c.year
  let xs := personsOf c
  let first := xs.map fun x => person p c.year x false
  let fsi := sumInts (first.map (·.netIncome))
  let tax := sumInts (first.map (·.taxOnIncome))
  let n := c.childrenUnder 18
  let nb0 := (c.children.filter (·.age == 0)).length
  let nb12 := (c.children.filter fun ch => ch.age == 1 || ch.age == 2).length
  let work := xs.any fun x => x.wages + x.selfEmployment > 0
  -- ITA2007 ME1: 20 hours for a sole parent, 30 combined hours for a couple, as employees.
  let hours := sumInts ((TaxKernel.K.«adults».arr c.raw).toList.map (fun a =>
    if TaxKernel.K.«wages».int a > 0 then pos (TaxKernel.K.«weeklyWorkHours».int a) else 0))
  let required := if c.adults.length >= 2 then 30 else 20
  let wages := xs.any (fun x => x.wages > 0) && hours >= required
  let weeks := clamp 0 52 ((c.int? "mftcQualifyingWeeks").getD 52)
  let w0 := if y2024 then wff2024 n nb0 nb12 fsi work wages tax else wff p n nb0 nb12 fsi work wages tax
  -- Annual income is treated as a steady weekly rate, as elsewhere in this annual model.
  let w : Wff := { w0 with mftc := w0.mftc * weeks / 52 }
  let allowed := xs.zipIdx.map fun (personInput, index) =>
    if adultNonResident c index then false -- ITA 2007 s LC 13(1)(h): a non-resident has no IETC (2026-27 on, N1)
    else if adultNzSuperFullYear c index then false -- Income Tax Act 2007 s. LC 13: receipt excludes each month.
    else match personInput.ietcEligibleMonths with
      | some months => decide (months > 0)
      | none => decide (w.total = 0) && !nzSuper personInput
  let ps := (xs.zip allowed).map fun (x, ok) => person p c.year x ok
  { persons := ps, wff := w, ietcAllowed := allowed }

def personJson (x : PersonIn) (r : PersonOut) (ok : Bool) : Json := Json.mkObj (
  (match x.ietcEligibleMonths with
    | none => []
    | some months => [("ietcEligibleMonths", toJson months)]) ++ [
  ("age", Json.num (JsonNumber.fromNat x.age)), dm "netIncome" r.netIncome, dm "taxableIncome" r.netIncome,
  dm "taxOnTaxableIncome" r.taxOnIncome, dm "imputationCredit" r.imputationCredit,
  dm "imputationCreditUsed" r.imputationUsed, dm "imputationCreditToLoss" r.imputationExcess,
  ("ietcEligible", Json.bool ok), dm "ietc" r.ietc, dm "donationCredit" r.donationCredit,
  dm "donationCreditRefund" r.donationRefund,
  dm "incomeTax" r.incomeTax, dm "accEarnersLevy" r.acc, dm "studentLoanRepayment" r.studentLoan])

/-- Extension: `"pieIncome"` (dollars, household total, attributed by a multi-rate PIE) taxed at `"pir"` (bp,
default 2800: 28 %, the top PIR) by the PIE as a final tax (IRD "Find your prescribed investor rate": PIRs 10.5 %,
17.5 %, 28 %). Not part of taxable income here; reported as the surtax `PIEtax`. -/
/- Ordinary resident-individual multi-rate PIE class, 2025-26 and 2026-27:
ITA2007 schedule6 clause1 table1 rows1/4/6: "0.280", "0.175", "0.105".
Held official schedule, version10July2026, SHA256
91b1cda0bc19a40406af72fed666e3f449f365642cbf7127fda1c611af13f49b;
IRD IR860 April2025 confirms the owned-year ordinary rates. Original conditions,
source URL and excluded zero/foreign investor classes: owners/NZ/PIE_RATE_REVIEW.md.
The supplied PIR remains an eligibility fact; income history is not inferred here.
Absent/null rate keeps the existing default. With no PIE income, rate is inactive. -/
def pieUnsupported (c : HouseholdLine) : Bool :=
  if c.year != 2025 && c.year != 2026 then false else
  if (c.int? "pieIncome").getD 0 == 0 then false else
  match c.raw.getObjVal? TaxKernel.K.«pir».name with
  | .error _ => false
  | .ok .null => false
  | .ok (.num n) =>
    let scale : Int := 10 ^ n.exponent
    if n.mantissa % scale != 0 then true else
    let r := n.mantissa / scale
    !(r == 1050 || r == 1750 || r == 2800)
  | .ok _ => true

def pieTax (c : HouseholdLine) : Int :=
  if pieUnsupported c then 0
  else (c.int? "pir").getD 2800 * nzd ((c.int? "pieIncome").getD 0) / BP

/-- **Cost of living payment 2022** (Taxation (Cost of Living Payments) Act 2022; IRD Special report, July 2022,
"Eligibility": net income for 1 April 2021 - 31 March 2022 "of $70,000 or less", not eligible for a Winter Energy
Payment qualifying benefit (here: NZ super, `nzSuper`), "aged 18 or over"; a person with no net income has no
assessment and is not eligible ("Exclusion" paragraph); "$350 in total", paid August-October 2022, tax exempt). Paid
in the 2022-23 income year (household `year` 2022). The statute tests 2021-22 income, which the contract does not
carry: this year's net income stands in for it (listed in `unsupported`). Cents. -/
def costOfLiving2022 (c : HouseholdLine) (h : HouseholdResult) : Int :=
  if c.year != 2022 then 0 else
  let xs := personsOf c
  let n := ((xs.zip h.persons).filter fun (x, r) =>
    decide (x.age ≥ 18) && !nzSuper x && decide (0 < r.netIncome) && decide (r.netIncome ≤ nzd 70000)).length
  nzd 350 * (n : Int)

/-- KiwiSaver member contribution (whole NZD) for adult `i`: reads `adults[i].nzKiwiSaverContribution`,
falling back for adult 0 to household-level `nzKiwiSaverContribution`. Absence or <= 0 yields 0. -/
def adultKiwiSaverContrib (c : HouseholdLine) (i : Nat) : Int :=
  let a := (TaxKernel.K.«adults».arr c.raw).getD i Json.null
  let v := pos ((a.getObjVal? TaxKernel.K.«nzKiwiSaverContribution».name).toOption.bind (fun j => j.getInt?.toOption) |>.getD 0)
  if v > 0 then v else if i == 0 then pos ((c.int? "nzKiwiSaverContribution").getD 0) else 0

/-- ITA 2007 s MK 4(2) (as amended 1 July 2025 by the Taxation (Budget Measures) Act 2025): "quarter of a person's
total member credit contributions ... up to a maximum amount of $260.72" = 26,072 cents. -/
def kiwiSaverGovMaxCents : Int := 26072
/-- ITA 2007 s MK 4(2): "quarter of" the member contributions = 25 cents per dollar. -/
def kiwiSaverGovCentsPerDollar : Int := 25
/-- ITA 2007 s MK 2(1)(a) (as amended 1 July 2025): "they must be 16 years or older". -/
def kiwiSaverGovMinAge : Nat := 16
/-- ITA 2007 s MK 2(1)(cc) (inserted 1 July 2025): "their taxable income ... must be $180,000 or less" (dollars). -/
def kiwiSaverGovIncomeCap : Int := 180000

/-- KiwiSaver government contribution for 2026-27 (Inland Revenue, updated 3 June 2026; ITA 2007 Subpart MK):
25 cents per dollar of member contribution up to $260.72/year (26,072 cents; reached at $1,042.86),
for NZ resident members aged 16-64 (full-year eligible) with annual taxable income <= $180,000. Cents. -/
def kiwiSaverGovContrib2026 (c : HouseholdLine) (xs : List PersonIn) (ps : List PersonOut) : Int :=
  if c.year != 2026 then 0 else
  sumInts (((xs.zip ps).zipIdx).map fun ((x, r), i) =>
    let contrib := adultKiwiSaverContrib c i
    if contrib == 0 || adultNonResident c i then 0
    else if decide (kiwiSaverGovMinAge ≤ x.age) && decide (x.age ≤ 64) && decide (r.netIncome ≤ nzd kiwiSaverGovIncomeCap) then
      min kiwiSaverGovMaxCents (contrib * kiwiSaverGovCentsPerDollar)
    else 0)

def out (c : HouseholdLine) : Out :=
  let h := householdCalc c
  let p := paramsFor c.year
  let xs := personsOf c
  let ps := h.persons
  let it := sumInts (ps.map (·.incomeTax))
  let ti := sumInts (ps.map (·.netIncome))
  let t0 := sumInts (ps.map (·.taxOnIncome))
  let acc := sumInts (ps.map (·.acc))
  let ie := sumInts (ps.map (·.ietc))
  let un := ((c.adults.zipIdx.filter fun (_, i) => adultIetcMonthsUnsupported c i).map
      fun (_, i) => s!"adults[{i}].nzIetcEligibleMonths: requires integer 0..12 for 2025 or 2026; invalid count grants no IETC, other years retain ordinary annual rules")
    ++ (if (unimputedDividendPart c).isNone then ["nzUnimputedDividends: requires a whole-dollar portion of dividends from zero to the total, for 2025 or 2026; ordinary fully imputed calculation retained"] else [])
    ++ (if c.capitalGains ≠ 0 then ["capitalGains: not income (no general CGT; investor in listed shares)"] else [])
    ++ (if pieUnsupported c then ["pir: unsupported rate or investor class for individual multi-rate PIE income; requires integer basis points 1050, 1750 or 2800; zero-rated and foreign investor classes not modelled; no PIE charge computed"] else [])
    ++ (if c.pensionContributions ≠ 0 then ["pensionContributions: KiwiSaver government contribution (s MK) not modelled; member contributions not deductible"] else [])
    ++ (if c.adults.length > 2 then ["more than two adults"] else [])
    ++ (if c.year ≤ 2023 then ["student loan repayment (detail only, when requested): the 2025-26 threshold is used for this year"] else [])
    ++ (if c.year == 2022 then ["cost of living payment 2022: eligibility read on this year's net income (the Act: 2021-22 net income)"] else [])
    ++ (if c.year < 2022 then [s!"income year {c.year} not modelled: 2022-23 rules used"] else [])
    ++ (if c.year == 2026 then ["2026-27: IWTC and Best Start rules carried from 2025-26; temporary IWTC changes and Best Start birth-date income test not implemented"] else [])
    ++ ["MFTC requires employee weeklyWorkHours (20 sole parent/30 couple); mftcQualifyingWeeks defaults52, with annual income treated as a steady weekly rate",
        "ACC self-employed minimum liable earnings and work levy not modelled",
        "Best Start and paid parental leave interaction not modelled"]
  let pie := pieTax c
  let ksGov := kiwiSaverGovContrib2026 c xs ps
  let dcRef := sumInts (ps.map (·.donationRefund))
  Out.make c "NZ" "NZD" (toDollars (it + nrwtTotal c)) (surtaxes := if pie = 0 then [] else [("PIEtax", toDollars pie)])
    (employeeSocial := toDollars acc) -- Statutory cash levy: Accident Compensation Act 2001 ss 219–221.
    -- CONTRACT.md line 33 & 37: refundable donation tax credit is booked in `incomeTax` (negative), not `benefits`.
    (benefits := toDollars (h.wff.total + costOfLiving2022 c h + ksGov))
    (detail := [
      ("incomeYear", Json.str p.year),
      ("taxableIncome", money ti), ("taxBeforeCredits", money t0), ("ietc", money ie),
      ("incomeTaxCents", money it), ("accEarnersLevy", money acc),
      dm "donationCreditRefund" dcRef,
      ("familySchemeIncome", money (sumInts (ps.map (·.netIncome)))),
      dm "ftc" h.wff.ftc, dm "iwtc" h.wff.iwtc, dm "mftc" h.wff.mftc, dm "bestStart" h.wff.bestStart,
      dm "wffAbatement" h.wff.abatement, dm "wffTotal" h.wff.total,
      dm "studentLoanRepayment" (sumInts (ps.map (·.studentLoan))),
      ("employeeSocialIs", Json.str "ACC earners' levy (Accident Compensation Act 2001 ss 219-221); the OECD does not book it as a social contribution"),
      ("persons", Json.arr ((xs.zip (ps.zip h.ietcAllowed)).map fun (x, r, ok) => personJson x r ok).toArray)])
    (unsupported := un)

def country : Country :=
  { code := "NZ", name := "New Zealand", currency := "NZD", year := "2025-26 (1 April 2025 - 31 March 2026)",
    compute := out }

/-! O6C probe pins (13 Dec 2026), 2026-27 key. NRWT: Income Tax Act 2007 as at 1 January 2026 (law/nz_ita2007_RF7-RF9_v20260101.txt,
SHA256 2047c1cf04b06600fe30143f5c6e15b42aa32d1661ca64280128c328d3d5bc91 of the PDF): s RF 7(2) "payment × 0.15";
s RF 8(2) "dividend payment × 0.3" for a dividend that is not fully imputed (s RF 8(1)(d)).
Input: one non-resident adult, interest $12,345, dividends $6,789 of which $2,345 unimputed.
Hand arithmetic: interest 1,234,500 c × 0.15 = 185,175; imputed part (6,789 − 2,345) = 4,444 → 444,400 × 0.15 = 66,660;
unimputed 234,500 × 0.3 = 70,350; total 185,175 + 66,660 + 70,350 = 322,185 cents. -/
-- provenance: statute (ITA 2007 ss RF 7(2), RF 8(2); expected value by hand arithmetic above)
#guard (match Json.parse "{\"id\":\"t\",\"year\":2026,\"adults\":[{\"age\":40,\"resident\":false}],\"interest\":12345,\"dividends\":6789,\"nzUnimputedDividends\":2345}" with
  | .ok j => (match parseCanon j with | .ok c => nrwtTotal c == 322185 | .error _ => false)
  | .error _ => false)
-- provenance: property (whole-dollar output rounds cents half away from zero: 123.50 -> 124, 123.49 -> 123, -123.50 -> -124)
#guard toDollars 12350 = 124 ∧ toDollars 12349 = 123 ∧ toDollars (-12350) = -124 ∧ toDollars (-12349) = -123

/-- Test helper: a 2026-27 household from a JSON string (none if it does not parse). -/
def o6cHh (s : String) : Option HouseholdLine :=
  match Json.parse s with | .ok j => (match parseCanon j with | .ok c => some c | .error _ => none) | .error _ => none

/-! O6C probe pins (13 Dec 2026), 2026-27 key, household rules. Texts (law/ARCHIVE_INDEX.tsv, lexifina/new-zealand-law
@386dbc93): ITA 2007 s MA 7(1) (law/ita2007_ma07_mirror.md): a full-time earner "(a) is employed for 20 hours or more
and does not have a spouse ... (b) has a spouse ... and either the person or the partner or both of them in total are
employed for 30 hours or more"; s ME 1(2)(c) "weekly periods is the number of periods of 1 week in the entitlement
period"; s YA 1 "child" (law/ita2007_ya01_child_excerpt_mirror.md): "(a) is aged 15 years or less; or (b) is aged 16
or 17 years and is not financially independent; or (c) is aged 18 years and is a person for whom a tax credit is
allowed" (the model counts under 18; an 18-year-old already credited is not modelled); ME 1 threshold 2026-27 $36,604
(anchor_NzTax_p2026_mftcThreshold_o6); MD 3 eldest child $7,921 (anchor_NzTax_p2026_ftcEldest_o6).
Hand arithmetic, sole parent, wages $30,000, one child aged 17: tax on $30,000 (sch 1 pt A, sched2025, unchanged
2026-27) = 15,600 × 0.105 + 14,400 × 0.175 = 1,638 + 2,520 = $4,158; MFTC = 36,604 − (30,000 − 4,158) = $10,762 =
1,076,200 c (52 weeks); 26 weeks: 1,076,200 × 26 / 52 = 538,100 c. FTC: income below $44,900, so $7,921 = 792,100 c. -/
-- provenance: statute (ITA 2007 s MA 7(1)(a) 20 hours sole parent; s ME 1; hand arithmetic above)
#guard (match o6cHh "{\"id\":\"t\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":30000,\"weeklyWorkHours\":20}],\"children\":[{\"age\":17}]}" with
  | some c => (householdCalc c).wff.mftc == 1076200 && (householdCalc c).wff.ftc == 792100 | none => false)
-- provenance: statute (ITA 2007 s MA 7(1)(a): 19 hours is under 20, no MFTC)
#guard (match o6cHh "{\"id\":\"t\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":30000,\"weeklyWorkHours\":19}],\"children\":[{\"age\":17}]}" with
  | some c => (householdCalc c).wff.mftc == 0 | none => false)
-- provenance: statute (ITA 2007 s YA 1 "child" (a)-(b): a child aged 18 not already credited is not a child; no FTC)
#guard (match o6cHh "{\"id\":\"t\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":30000,\"weeklyWorkHours\":20}],\"children\":[{\"age\":18}]}" with
  | some c => (householdCalc c).wff.ftc == 0 && (householdCalc c).wff.mftc == 0 | none => false)
-- provenance: statute (ITA 2007 s MA 7(1)(b): a couple needs 30 hours in total; 30 gives 1,076,200 c, 29 gives 0)
#guard (match o6cHh "{\"id\":\"t\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":30000,\"weeklyWorkHours\":30},{\"age\":40}],\"children\":[{\"age\":17}]}" with
  | some c => (householdCalc c).wff.mftc == 1076200 | none => false)
#guard (match o6cHh "{\"id\":\"t\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":30000,\"weeklyWorkHours\":29},{\"age\":40}],\"children\":[{\"age\":17}]}" with
  | some c => (householdCalc c).wff.mftc == 0 | none => false)
-- provenance: statute (ITA 2007 s ME 1(2)(c) weekly periods: 26 of 52 weeks gives 538,100 c; 53 is capped at the 52 weeks of a year)
#guard (match o6cHh "{\"id\":\"t\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":30000,\"weeklyWorkHours\":20}],\"children\":[{\"age\":17}],\"mftcQualifyingWeeks\":26}" with
  | some c => (householdCalc c).wff.mftc == 538100 | none => false)
#guard (match o6cHh "{\"id\":\"t\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":30000,\"weeklyWorkHours\":20}],\"children\":[{\"age\":17}],\"mftcQualifyingWeeks\":53}" with
  | some c => (householdCalc c).wff.mftc == 1076200 | none => false)

/-! PIE prescribed investor rates: ITA 2007 schedule 6 table 1 (law/nz_ita2007_sch_wb20260719.txt, lines 79560-79620:
row 1 "For a natural person who is resident in New Zealand ..." "0.280"; row 4 "... $53,500 or less in taxable
income ..." "0.175"; row 5 "0.105"). PIE income $12,345 = 1,234,500 c. Hand arithmetic (cents, down):
0.175: 1,234,500 × 1,750 / 10,000 = 216,037.5 → 216,037; 0.105: × 1,050 → 129,622.5 → 129,622;
0.280 (also the rate when no rate is notified): × 2,800 → 345,660. A rate not in the table (1,751 bp) is not computed. -/
-- provenance: statute (ITA 2007 sch 6 table 1 rows 1, 4, 5; hand arithmetic above)
#guard (match o6cHh "{\"id\":\"t\",\"year\":2026,\"adults\":[{\"age\":40}],\"pieIncome\":12345,\"pir\":1750}" with
  | some c => pieTax c == 216037 | none => false)
#guard (match o6cHh "{\"id\":\"t\",\"year\":2026,\"adults\":[{\"age\":40}],\"pieIncome\":12345,\"pir\":1050}" with
  | some c => pieTax c == 129622 | none => false)
#guard (match o6cHh "{\"id\":\"t\",\"year\":2026,\"adults\":[{\"age\":40}],\"pieIncome\":12345,\"pir\":2800}" with
  | some c => pieTax c == 345660 | none => false)
#guard (match o6cHh "{\"id\":\"t\",\"year\":2026,\"adults\":[{\"age\":40}],\"pieIncome\":12345}" with
  | some c => pieTax c == 345660 | none => false)
#guard (match o6cHh "{\"id\":\"t\",\"year\":2026,\"adults\":[{\"age\":40}],\"pieIncome\":12345,\"pir\":1751}" with
  | some c => pieUnsupported c && pieTax c == 0 | none => false)

/-! KiwiSaver government contribution, 2026-27: ITA 2007 s MK 2(1)(c) (law/ita2007_mk02_mirror.md): "they must not be
entitled under schedule 1, clause 4 of the KiwiSaver Act 2006 ... to withdraw an amount"; KiwiSaver Act 2006 sch 1
cl 4(2) (law/kiwisaver2006_sch1_mirror.md): "permitted to withdraw ... on and after the date on which the member reaches
the New Zealand superannuation qualification age"; NZ Superannuation and Retirement Income Act 2001 s 7(1)
(law/nzsra2001_s007_mirror.md): "who attains the age of 65 years". So a member aged 64 qualifies, aged 65 does not.
s MK 4(2): a quarter of member contributions, at most $260.72. Contribution $1,000: 1,000 × 25 = 25,000 c (< 26,072).
NZ superannuation (same s 7(1), age 65) also marks a person with pension income as an NZ super recipient (IETC, s LC 13(1)(c)). -/
-- provenance: statute (ITA 2007 s MK 2(1)(c), KiwiSaver Act 2006 sch 1 cl 4(2), NZSRIA 2001 s 7(1); MK 4(2) arithmetic above)
#guard (match o6cHh "{\"id\":\"t\",\"year\":2026,\"adults\":[{\"age\":64,\"wages\":50000,\"nzKiwiSaverContribution\":1000}]}" with
  | some c => kiwiSaverGovContrib2026 c (personsOf c) (householdCalc c).persons == 25000 | none => false)
#guard (match o6cHh "{\"id\":\"t\",\"year\":2026,\"adults\":[{\"age\":65,\"wages\":50000,\"nzKiwiSaverContribution\":1000}]}" with
  | some c => kiwiSaverGovContrib2026 c (personsOf c) (householdCalc c).persons == 0 | none => false)
-- provenance: statute (NZSRIA 2001 s 7(1) "attains the age of 65 years"; ITA 2007 s LC 13(1)(c) "is not receiving New Zealand superannuation")
#guard nzSuper { age := 65, wages := 0, selfEmployment := 0, pension := 20000, interest := 0, dividends := 0, rental := 0, gifts := 0, studentLoan := false } = true
  ∧ nzSuper { age := 64, wages := 0, selfEmployment := 0, pension := 20000, interest := 0, dividends := 0, rental := 0, gifts := 0, studentLoan := false } = false

end NzTax
