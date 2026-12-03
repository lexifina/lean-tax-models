import NzTax.Model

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
  credit (whole dollars, rounded half up from cents); `employeeSocial` = ACC earners' levy (whole dollars);
  `benefits` = Working for Families (FTC + IWTC + MFTC + Best Start); `detail` carries every figure in cents
  as dollars with two decimals.
-/

namespace NzTax
open TaxKernel Lean

/-- Cents to whole dollars, half up. -/
def toDollars (c : Int) : Int := (c + 50) / 100

/-- Cents as a JSON number of dollars with two decimals. -/
def money (c : Int) : Json := Json.num { mantissa := c, exponent := 2 }

def dm (k : String) (c : Int) : String × Json := (k, money c)

def adultStudentLoan (c : Canon) (i : Nat) : Bool :=
  match c.raw.getObjVal? "adults" with
  | .ok a => match a.getArrVal? i with
    | .ok ad => match ad.getObjVal? "studentLoan" with
      | .ok b => b.getBool?.toOption.getD false
      | .error _ => false
    | .error _ => false
  | .error _ => false

/-- The supplied eligible-period fact; absence and JSON null are neutral. -/
def adultIetcMonthsField (c : Canon) (i : Nat) : Option Json :=
  match c.raw.getObjVal? "adults" with
  | .ok a => match a.getArrVal? i with
    | .ok ad => match ad.getObjVal? "nzIetcEligibleMonths" with
      | .ok .null => none
      | .ok j => some j
      | .error _ => none
    | .error _ => none
  | .error _ => none

/-- Invalid supplied counts grant no credit and are reported in `unsupported`.
The count incorporates residence and benefit/WFF exclusions for each whole month;
these monthly facts cannot be inferred from the annual income or annual WFF amount. -/
def adultIetcMonths (c : Canon) (i : Nat) : Option Int :=
  if c.year != 2025 && c.year != 2026 then none else
  match adultIetcMonthsField c i with
  | none => none
  | some j => match j.getInt? with
    | .ok n => some (if 0 ≤ n ∧ n ≤ 12 then n else 0)
    | .error _ => some 0

def adultIetcMonthsUnsupported (c : Canon) (i : Nat) : Bool :=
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

def unimputedDividendPart (c : Canon) : Option Int :=
  match c.raw.getObjVal? "nzUnimputedDividends" with
  | .error _ | .ok .null => some 0
  | .ok field => do
    let amount ← field.getInt?.toOption
    guard ((c.year == 2025 || c.year == 2026) && decide (0 ≤ amount ∧ amount ≤ c.dividends))
    return amount

/-- The persons of a household, with investment income split equally; extension: `"investmentTo": 1` or `2` puts
all of it (interest, dividends, rent, gifts) on that adult (for the income-splitting scans). -/
def personsRaw (c : Canon) : List PersonIn :=
  let two := c.adults.length == 2
  let to := (c.int? "investmentTo").getD 0
  let sh1 (x : Int) := if !two then x else if to == 1 then x else if to == 2 then 0 else half1 x
  let sh2 (x : Int) := if !two then 0 else if to == 2 then x else if to == 1 then 0 else half2 x
  c.adults.zipIdx.map fun (a, i) =>
    let f := if i == 0 then sh1 else sh2
    let recordCash := if c.year == 2025 || c.year == 2026 then
      pos (((arrField c.raw "_nzRecordDividendCash").getD i Json.null).getInt?.toOption.getD 0) else 0
    { age := a.age, wages := a.wages, selfEmployment := a.selfEmployment, pension := a.pension,
      interest := f c.interest, dividends := f c.dividends + recordCash, rental := f c.rentalIncome, gifts := f c.charitable,
      unimputedDividends := f ((unimputedDividendPart c).getD 0) + recordCash,
      studentLoan := adultStudentLoan c i, ietcEligibleMonths := adultIetcMonths c i }

/-- N1 (30 Nov 2026), income year 2026-27 only: an adult whose `resident` or `taxResident` key is false is not resident in
New Zealand. Income Tax Act 2007 (version as at 1 January 2026) s RF 2(1)(a)(i), (iv), (3)(a), (d), (4): a non-resident's
New Zealand dividends and interest from a non-associated payer are non-resident passive income, and the tax withheld under
Part R is the final liability; s RF 7(2): payment x 0.15; s RF 8(1)(d), (2): a dividend not fully imputed x 0.3;
s LC 13(1)(h): the IETC requires that the person "is resident in New Zealand". -/
def adultNonResident (c : Canon) (i : Nat) : Bool :=
  c.year == 2026 &&
    (let a := (arrField c.raw "adults").getD i Json.null
     a.getObjValD "resident" == Json.bool false || a.getObjValD "taxResident" == Json.bool false)

/-- The persons, with a non-resident adult's dividends and interest taken off the scale (s RF 2(4)). -/
def personsOf (c : Canon) : List PersonIn :=
  (personsRaw c).zipIdx.map fun (x, i) =>
    if adultNonResident c i then { x with interest := 0, dividends := 0, unimputedDividends := 0 } else x

/-- Final NRWT in cents (s RF 7, s RF 8) on each non-resident adult's dividends and interest. -/
def nrwtTotal (c : Canon) : Int :=
  sumInts ((personsRaw c).zipIdx.map fun (x, i) =>
    if !adultNonResident c i then 0 else
      nzd (pos x.interest) * 15 / 100 + nzd (pos (x.dividends - x.unimputedDividends)) * 15 / 100
        + nzd (pos x.unimputedDividends) * 30 / 100)

def nzSuper (x : PersonIn) : Bool := x.age ≥ 65 && x.pension > 0

def adultNzSuperFullYear (c : Canon) (index : Nat) : Bool :=
  (c.year == 2025 || c.year == 2026) &&
    boolField ((arrField c.raw "adults").getD index Json.null) "nzSuperFullYear"

def householdCalc (c : Canon) : HouseholdResult :=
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
  let hours := sumInts ((arrField c.raw "adults").toList.map (fun a =>
    if intField a "wages" > 0 then pos (intField a "weeklyWorkHours") else 0))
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
  dm "incomeTax" r.incomeTax, dm "accEarnersLevy" r.acc, dm "studentLoanRepayment" r.studentLoan])

/-- Extension: `"pieIncome"` (dollars, household total, attributed by a multi-rate PIE) taxed at `"pir"` (bp,
default 2800: 28 %, the top PIR) by the PIE as a final tax (IRD "Find your prescribed investor rate": PIRs 10.5 %,
17.5 %, 28 %). Not part of taxable income here; reported as the surtax `PIEtax`. -/
/- Ordinary resident-individual multi-rate PIE class, 2025-26 and 2026-27:
ITA2007 schedule6 clause1 table1 rows1/4/6: "0.280", "0.175", "0.105".
Held official schedule, version10July2026, SHA256
91b1cda0bc19a40406af72fed666e3f449f365642cbf7127fda1c611af13f49b;
IRD IR860 April2025 confirms the owned-year ordinary rates. Original conditions,
source URL and excluded zero/foreign investor classes
The supplied PIR remains an eligibility fact; income history is not inferred here.
Absent/null rate keeps the existing default. With no PIE income, rate is inactive. -/
def pieUnsupported (c : Canon) : Bool :=
  if c.year != 2025 && c.year != 2026 then false else
  if (c.int? "pieIncome").getD 0 == 0 then false else
  match c.raw.getObjVal? "pir" with
  | .error _ => false
  | .ok .null => false
  | .ok (.num n) =>
    let scale : Int := 10 ^ n.exponent
    if n.mantissa % scale != 0 then true else
    let r := n.mantissa / scale
    !(r == 1050 || r == 1750 || r == 2800)
  | .ok _ => true

def pieTax (c : Canon) : Int :=
  if pieUnsupported c then 0
  else (c.int? "pir").getD 2800 * nzd ((c.int? "pieIncome").getD 0) / BP

/-- **Cost of living payment 2022** (Taxation (Cost of Living Payments) Act 2022; IRD Special report, July 2022,
"Eligibility": net income for 1 April 2021 - 31 March 2022 "of $70,000 or less", not eligible for a Winter Energy
Payment qualifying benefit (here: NZ super, `nzSuper`), "aged 18 or over"; a person with no net income has no
assessment and is not eligible ("Exclusion" paragraph); "$350 in total", paid August-October 2022, tax exempt). Paid
in the 2022-23 income year (household `year` 2022). The statute tests 2021-22 income, which the contract does not
carry: this year's net income stands in for it (listed in `unsupported`). Cents. -/
def costOfLiving2022 (c : Canon) (h : HouseholdResult) : Int :=
  if c.year != 2022 then 0 else
  let xs := personsOf c
  let n := ((xs.zip h.persons).filter fun (x, r) =>
    decide (x.age ≥ 18) && !nzSuper x && decide (0 < r.netIncome) && decide (r.netIncome ≤ nzd 70000)).length
  nzd 350 * (n : Int)

/-- KiwiSaver member contribution (whole NZD) for adult `i`: reads `adults[i].nzKiwiSaverContribution`,
falling back for adult 0 to household-level `nzKiwiSaverContribution`. Absence or <= 0 yields 0. -/
def adultKiwiSaverContrib (c : Canon) (i : Nat) : Int :=
  let a := (arrField c.raw "adults").getD i Json.null
  let v := pos ((a.getObjVal? "nzKiwiSaverContribution").toOption.bind (fun j => j.getInt?.toOption) |>.getD 0)
  if v > 0 then v else if i == 0 then pos ((c.int? "nzKiwiSaverContribution").getD 0) else 0

/-- KiwiSaver government contribution for 2026-27 (Inland Revenue, updated 3 June 2026; ITA 2007 Subpart MK):
25 cents per dollar of member contribution up to $260.72/year (26,072 cents; reached at $1,042.86),
for NZ resident members aged 16-64 (full-year eligible) with annual taxable income <= $180,000. Cents. -/
def kiwiSaverGovContrib2026 (c : Canon) (xs : List PersonIn) (ps : List PersonOut) : Int :=
  if c.year != 2026 then 0 else
  sumInts (((xs.zip ps).zipIdx).map fun ((x, r), i) =>
    let contrib := adultKiwiSaverContrib c i
    if contrib == 0 || adultNonResident c i then 0
    else if decide (16 ≤ x.age) && decide (x.age ≤ 64) && decide (r.netIncome ≤ nzd 180000) then
      min 26072 (contrib * 25)
    else 0)

/-- KiwiSaver member contribution (whole NZD) for adult `i`: reads `adults[i].nzKiwiSaverContribution`,
falling back for adult 0 to household-level `nzKiwiSaverContribution`. Absence or <= 0 yields 0. -/
def adultKiwiSaverContrib (c : Canon) (i : Nat) : Int :=
  let a := (arrField c.raw "adults").getD i Json.null
  let v := pos ((a.getObjVal? "nzKiwiSaverContribution").toOption.bind (fun j => j.getInt?.toOption) |>.getD 0)
  if v > 0 then v else if i == 0 then pos ((c.int? "nzKiwiSaverContribution").getD 0) else 0

/-- KiwiSaver government contribution for 2026-27 (Inland Revenue, updated 3 June 2026; ITA 2007 Subpart MK):
25 cents per dollar of member contribution up to $260.72/year (26,072 cents; reached at $1,042.86),
for NZ resident members aged 16-64 (full-year eligible) with annual taxable income <= $180,000. Cents. -/
def kiwiSaverGovContrib2026 (c : Canon) (xs : List PersonIn) (ps : List PersonOut) : Int :=
  if c.year != 2026 then 0 else
  sumInts (((xs.zip ps).zipIdx).map fun ((x, r), i) =>
    let contrib := adultKiwiSaverContrib c i
    if contrib == 0 || adultNonResident c i then 0
    else if decide (16 ≤ x.age) && decide (x.age ≤ 64) && decide (r.netIncome ≤ nzd 180000) then
      min 26072 (contrib * 25)
    else 0)

def out (c : Canon) : Out :=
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
  Out.make c "NZ" "NZD" (toDollars (it + nrwtTotal c)) (surtaxes := if pie = 0 then [] else [("PIEtax", toDollars pie)])
    (employeeSocial := toDollars acc) -- Statutory cash levy: Accident Compensation Act 2001 ss 219–221.
    (benefits := toDollars (h.wff.total + costOfLiving2022 c h + ksGov))
    (detail := [
      ("incomeYear", Json.str p.year),
      ("taxableIncome", money ti), ("taxBeforeCredits", money t0), ("ietc", money ie),
      ("incomeTaxCents", money it), ("accEarnersLevy", money acc),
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

end NzTax
