import UsGlobal.Pit
import UsGlobal.Y2026.Pit.Compare.Us
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! # United States 2026: the PIT line (the 1.x Form 1040 model copied by `y2026/build/b1/copy_tree.py` into
`UsGlobal/Y2026/Pit/` under `TaxCode26`/`Compare26`, its 2025 proofs and guards dropped, 2026 parameters patched by
`y2026/build/b1/us_patch26.py`, every patch marked `-- Y2026`).

`copyRaw` reads the year from the line (before patching it printed the 1.x line for every year: copy check);
`pitLine26` is the 2026 model's PIT: tax year 2026 whatever the line says. -/

namespace UsGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def copyRaw (_ : List String) (j : Json) : Json :=
  match Compare26.parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (Compare26.Us.out c).toJson

def pitLine26Core (_ : List String) (j : Json) : Json :=
  match Compare26.parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c =>
    let o := Compare26.Us.out { c with year := 2026 }
    -- 26 U.S.C. § 931(a),(c),(d); IRS Form 4563; IRS Pub. 570 (2025): bona fide resident of American Samoa
    -- excludes AS-source gross income from federal Subtitle A income tax (excl. U.S. government employee pay
    -- under § 931(d)); Chapter 2 SE tax (§ 1402, Form 1040-SS) and Chapter 21 FICA (§ 3121(e)) still apply.
    let isAsBonaFide := (TaxKernel.K.«usState».str j).toUpper == "AS" && TaxKernel.K.«bonaFideResident».bool j
      && !c.adults.any (fun p => p.x.usGovernmentEmployee)
    let o' := if isAsBonaFide then
        { o with
            incomeTax := 0, surtaxes := [("NIIT", 0)], benefits := 0,
            detail := o.detail ++ [("irc931Exclusion", Lean.toJson true)] }
      else o
    o'.toJson

/-! ## Supplemental Nutrition Assistance Program (2 Dec 2026)
7 U.S.C. 2014 (c): a household is ineligible if its income after the deductions of (e) exceeds the poverty line, and,
where it has no elderly or disabled member, if its income before those deductions exceeds the poverty line by more
than 30 per centum; 2014 (e) (1) the standard deduction, (e) (2) (B) «a deduction of 20 percent of all earned income»;
2017 (a): the allotment is the thrifty food plan «reduced by an amount equal to 30 per centum of the household's
income ... rounded to the nearest lower whole dollar», with the minimum allotment for households of one and two.
Monthly figures of the Food and Nutrition Service tables for the 48 States and the District of Columbia (fns.usda.gov,
read 2 Dec 2026): fiscal year 2026 (October 2025 to September 2026) and fiscal year 2027 (from October 2026); calendar
2026 is nine months of the first and three of the second. Household key `usSnapClaimed` true: the household takes
part. Income: a twelfth of the year's wages and self-employment (earned), pensions, social security, interest,
dividends and positive rents (unearned). Elderly: an adult of 60 or more (no gross test). Not applied (no inputs): the
excess shelter, dependent care, medical and child support deductions, the resource limits, the work requirements,
State broad-based categorical eligibility, Alaska, Hawaii and the territories (no figure there). No key: nothing. -/
def snapPick (xs : List Int) (add : Int) (n : Nat) : Int :=
  if n == 0 then 0 else if n ≤ 8 then xs.getD (n - 1) 0 else xs.getD 7 0 + add * ((n : Int) - 8)

/-- (net limit, gross limit, maximum allotment, standard deduction, minimum allotment) of a month. -/
def snapRow (fy27 : Bool) (n : Nat) : Int × Int × Int × Int × Int :=
  if fy27 then
    (snapPick [1330, 1804, 2277, 2750, 3224, 3697, 4170, 4644] 474 n, snapPick [1729, 2345, 2960, 3575, 4191, 4806, 5421, 6037] 616 n,
     snapPick [306, 562, 808, 1023, 1217, 1463, 1616, 1841] 225 n, (if n ≤ 3 then 217 else if n == 4 then 229 else if n == 5 then 268 else 308), 25)
  else
    (snapPick [1305, 1763, 2221, 2680, 3138, 3596, 4055, 4513] 459 n, snapPick [1696, 2292, 2888, 3483, 4079, 4675, 5271, 5867] 596 n,
     snapPick [298, 546, 785, 994, 1183, 1421, 1571, 1789] 218 n, (if n ≤ 3 then 209 else if n == 4 then 223 else if n == 5 then 261 else 299), 24)

def snapMonth (fy27 : Bool) (n : Nat) (earned unearned : Int) (elderly : Bool) : Int :=
  let (netLim, grossLim, maxA, std, minA) := snapRow fy27 n
  let gross := earned + unearned
  if n == 0 || (!elderly && gross > grossLim) then 0 else
  let net := max 0 (gross - earned * 20 / 100 - std)
  if net > netLim then 0 else
  let b := maxA - (30 * net + 99) / 100
  max 0 (if n ≤ 2 then max b minA else b)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard snapMonth false 1 0 0 false == 298 ∧ snapMonth false 4 2000 0 false == 994 - (30 * (2000 - 400 - 223) + 99) / 100
#guard snapMonth false 4 3500 0 false == 0 ∧ snapMonth true 1 1700 0 false == 25 ∧ snapMonth true 2 1900 0 false == 171

/- Pins the 20 % earned-income deduction and the 30 % benefit reduction (O1C). Law: 7 USC 2014(e)(2)(B) (law/usc7_2014_gl_20261213.md)
"a household with earned income shall be allowed a deduction of 20 percent of all earned income"; 7 USC 2017(a)
(law/usc7_2017_gl_20261213.md) "the thrifty food plan reduced by an amount equal to 30 per centum of the household's income
... rounded to the nearest lower whole dollar"; FY 2026 figures from law/fns_snap_cola_fy26memo_wb20251226_20261213.txt.
Case 1, FY 2026, 3 persons, earned 1,537 a month: 20 % = 307.40 -> net 1,537 - 307.40 - 209 = 1,020.60 (or 1,021 with the
deduction in whole dollars); 30 % = 306.18 (306.30); allotment 785 - 306.18 = 478.82 (478.70) -> 478.
Case 2, FY 2026, 1 person, unearned 913: net 913 - 209 = 704; 30 % = 211.20; 298 - 211.20 = 86.80 -> 86.
Case 3, FY 2027, 5 persons, earned 2,203 and unearned 461: gross 2,664 <= 4,191; 20 % of 2,203 = 440.60; net 2,664 - 440.60 - 268
= 1,955.40 (1,956 with 440); 30 % = 586.62 (586.80); 1,217 - 586.62 = 630.38 (630.20) -> 630. -/
-- provenance: statute (7 USC 2014(e)(2)(B), 2017(a); FNS FY2026/FY2027 tables; arithmetic above)
#guard snapMonth false 3 1537 0 false == 478 ∧ snapMonth false 1 0 913 false == 86 ∧ snapMonth true 5 2203 461 false == 630

def snapYear (j : Json) : Int :=
  if !TaxKernel.K.«usSnapClaimed».bool j then 0 else
  let st := (TaxKernel.K.«usState».str j).toUpper
  if st == "AK" || st == "HI" || st == "GU" || st == "VI" then 0 else
  let adults := (TaxKernel.K.«adults».arr j).toList
  let n := adults.length + (TaxKernel.K.«children».arr j).size
  let earned := isum (adults.map fun a => max 0 (TaxKernel.K.«wages».int a) + max 0 (TaxKernel.K.«selfEmployment».int a)) / 12
  let unearned := (isum (adults.map fun a => max 0 (TaxKernel.K.«pension».int a) + max 0 (TaxKernel.K.«socialSecurity».int a))
    + max 0 (TaxKernel.K.«interest».int j) + max 0 (TaxKernel.K.«dividends».int j) + max 0 (TaxKernel.K.«rentalIncome».int j)) / 12
  let elderly := adults.any fun a => TaxKernel.K.«age».int a 40 ≥ 60
  9 * snapMonth false n earned unearned elderly + 3 * snapMonth true n earned unearned elderly

def pitLine26 (args : List String) (j : Json) : Json :=
  let o := pitLine26Core args j
  let s := snapYear j
  if s ≤ 0 then o else o.setObjVal! TaxKernel.K.«benefits».name (toJson (TaxKernel.K.«benefits».int o + s))

/-- The 2026 federal income tax of a household (for stacking). -/
def pitOf26 (args : List String) (c : Canon) : Int := jsonIncomeTax (pitLine26 args c.raw)

end UsGlobal.Y2026
