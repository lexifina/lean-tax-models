import HuGlobal.Y2026.Pit.Model
import TaxKernel.Keys
import TaxKernel.KeyRead

-- Copied from the vendored 1.x `HuTax/Household.lean` by y2026/tools/pit_copy.py (namespace HuTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# Hungary: canonical household → model inputs → contract output

Canonical fields (`cmp/shared/CONTRACT.md`) and Hungary-only optional fields:
* per adult: `huBirthMonth` (1-12, default 7: the month of the 25th birthday for an adult aged 25 in 2025),
  `huMother4` (§ 29/D), `huMother3` (2025. évi XV. tv., from October), `huQ4` (qualifying income earned after
  30 September), `huU30Months` (§ 29/G months), `huDisabled` (§ 29/E), `huPensioner` (default: `retired=true` with a pension at age 65 or older; explicit flag states own-right status, Tbj. §§ 4 (11), 6 (1)),
  Explicit `huPensioner=true` asserts own-right supplemental status throughout claimed KATA months; inferred pensioner status does not assert that duration.
  `huSkilled` (guaranteed-minimum-wage bases), `huRegime` ("atalany" default, "ordinary" when `selfEmployment` is booked withdrawal, or "kata"),
  `huSelfRevenue` (flat-rate gross receipts; ignored under explicit ordinary treatment),
  `huRetailPostOnly` (qualifying retail/postal exception), `huActiveDays` (active days, default full year),
  `huLimitGrant` (qualifying grant that raises the receipt limit), `huBookedWithdrawal` (ordinary booked withdrawal
  after the flat-rate receipt limit is exceeded with stated gross receipts; absent means that amount cannot be assessed),
  when gross receipts are absent and `selfEmployment` itself exceeds the receipt limit, that income is treated as ordinary personal income;
  explicit ordinary `selfEmployment` is booked withdrawal,
  `huCostRatio` (2026 general 45%, or 80%/90% when the activity qualifies), `huKataMonths`, `huFullTimeMonths` (months of employment of at least 36 hours a
  week, Tbj. § 42 (2) a); default: wages / the year's minimum wage, at most 12: `Model.notFullTimeShare`);
* per household: `huStudents` (children 18+ still in education for whom családi pótlék is paid), `huExtraDependants`
  (dependants counted but not beneficiaries, § 29/A (5) b)), `huDisabledChildren` (§ 29/A (2a)),
  `huFirstMarriageMonths` (§ 29/C), `huCspMonths`, `huInYearCredit` (§ 29/B (6)), `huFrame` (a family-allowance
  frame to use instead of the 2025 one, for year-shift scans), `cohabiting`; per adult also `huYouthIncome` /
  `huU30Income` (income accounted to the under-25 / under-30-mother months; default pro rata).
Children under 18 are beneficiaries (családi pótlék is paid to the end of schooling: use `huStudents` for older ones).
Investment and rental income of a couple are split half and half (contract).
-/

namespace HuTax26
open TaxKernel Lean

def rawAdult (c : HouseholdLine) (i : Nat) : Json :=
  match c.raw.getObjVal? TaxKernel.K.«adults».name with
  | .ok (.arr a) => a.getD i Json.null
  | _ => Json.null

def strField (j : Json) (k : String) (d : String := "") : String :=
  match j.getObjVal? k with
  | .ok (.str s) => s
  | _ => d

/-- Szja tv. §§ 50–53; NAV 100 (2026) § 2: “az éves minimálbér ... tízszeresét” / “ötvenszeresét”; active-period limits “időarányosan”, qualifying grants “megemeli”. -/
def flatRateOverLimit (c : HouseholdLine) (j : Json) (income : Int := 0) : Bool :=
  let rev := TaxKernel.K.«huSelfRevenue».int j (-1)
  let days : Int := max 0 (min 365 (TaxKernel.K.«huActiveDays».int j 365))
  let annual := minWageFor c.year * (if TaxKernel.K.«huRetailPostOnly».bool j then 600 else 120)
  let cap := annual * days / 365 + max 0 (TaxKernel.K.«huLimitGrant».int j 0)
  -- Szja tv. §§ 52 (1)-(2), 53 (1): taxable flat-rate income cannot exceed gross receipts;
  -- income above the receipts ceiling proves the regime unavailable even if receipts are not supplied.
  c.year == 2026 && strField j TaxKernel.K.«huRegime».name "atalany" == "atalany" &&
    ((rev >= 0 && rev > cap) || (rev < 0 && income > cap))

/-- Kata tv. § 5 (1) g): “a bevétel megszerzését megelőző nappal” KATA ends
when a payer under Art. pays for goods or services, except TESZOR’15 49.32.11 taxi
transport. `kataBusinessClients` asserts a payer receipt; `huKataTaxi493211`
asserts the narrow statutory exception. Annual receipts alone do not date the end. -/
def kataCompanyTermination (c : HouseholdLine) (j : Json) : Bool :=
  decide (c.year ≥ 2023) && strField j TaxKernel.K.«huRegime».name "atalany" == "kata" &&
    TaxKernel.K.«kataBusinessClients».bool j && !(TaxKernel.K.«huKataTaxi493211».bool j) &&
    !(TaxKernel.K.«kataRulesBefore2022».bool j)

def personOf (c : HouseholdLine) (i : Nat) (a : Adult) (interest dividends gains rental : Int) : Person :=
  let j := rawAdult c i
  let regime := strField j TaxKernel.K.«huRegime».name "atalany"
  let overLimit := flatRateOverLimit c j a.selfEmployment
  let companyTermination := kataCompanyTermination c j
  let ordinary := regime == "ordinary" || overLimit || companyTermination
  -- Kata tv. § 7 (4)-(5): when the household KATA regime is selected, read the optional receipt field for the excess-tax base.
  let rev := TaxKernel.K.«huSelfRevenue».int j (if regime == "kata" then TaxKernel.K.«kataRevenue».int j (-1) else -1)
  -- Szja tv. § 53 (1)-(2), NAV 100 (2026-02-20) § 3: general activities have a 45% expense ratio.
  -- Szja tv. § 53 (2), NAV 100 (2026-02-20) § 3: “Kizárólag kiskereskedelmi tevékenység ... 90%”.
  let cost := if c.year == 2026 && TaxKernel.K.«huRetailPostOnly».bool j then 9000 else TaxKernel.K.«huCostRatio».int j atalanyCostDefault
  -- Szja tv. §§ 16 (4), 49/B: ordinary business income uses booked withdrawal, never flat-rate revenue.
  let selfInc := if companyTermination then 0
    else if regime == "ordinary" then a.selfEmployment
    -- Szja tv. §§ 50–53, NAV 100 § 2: ineligible receipts cannot use the flat-rate exemption; only a separately booked withdrawal can enter ordinary PIT.
    else if overLimit then
      -- Szja tv. §§ 49/B, 52 (2): use stated withdrawal with explicit receipts;
      -- when income alone exceeds the ceiling, the canonical selfEmployment amount is ordinary income.
      TaxKernel.K.«huBookedWithdrawal».int j (if TaxKernel.K.«huSelfRevenue».int j (-1) < 0 then a.selfEmployment else 0)
    else if rev ≥ 0 then atalanyIncome rev cost else a.selfEmployment
  let kata := regime == "kata" && !companyTermination
  { age := a.age, wages := a.wages,
    atalany := if kata then 0 else selfInc, ordinary,
    -- Tbj. § 40 (3), Szocho tv. § 8 (3): an explicitly full-year ordinary trader retains the monthly minimum bases when booked withdrawal is zero or negative.
    fullYearTrader := (overLimit && TaxKernel.K.«huActiveDays».int j 365 ≥ 365) ||
      (regime == "ordinary" && TaxKernel.K.«huActiveDays».int j (-1) ≥ 365) ||
      -- 2026: a negative selfEmployment cannot be flat-rate (átalány) income: it is an ordinary sole trader's loss, and
      -- the monthly minimum bases still apply (Tbj. § 40; Szocho tv. § 8 (3); NAV 100 (2026-02-20): «A biztosított egyéni
      -- vállalkozó társadalombiztosítási járulékának alapja 2026-ban is havonta legalább a minimálbér»), all year unless
      -- `huActiveDays` says otherwise.
      (c.year == 2026 && a.selfEmployment < 0 && regime == "atalany" && rev < 0 && TaxKernel.K.«huActiveDays».int j 365 ≥ 365),
    -- Szocho tv. § 8 (3), NAV 03: annual active days below a full year do not identify the monthly minimum periods.
    partialOverLimit := overLimit && TaxKernel.K.«huActiveDays».int j 365 < 365,
    skilled := TaxKernel.K.«huSkilled».bool j,
    rental, disabled := TaxKernel.K.«huDisabled».bool j,
    birthMonth := TaxKernel.K.«huBirthMonth».nat j 7,
    mother4 := TaxKernel.K.«huMother4».bool j, mother3 := TaxKernel.K.«huMother3».bool j,
    q4 := TaxKernel.K.«huQ4».int j (-1), u30Months := TaxKernel.K.«huU30Months».nat j 0,
    youthIncome := TaxKernel.K.«huYouthIncome».int j (-1), u30Income := TaxKernel.K.«huU30Income».int j (-1),
    -- Tbj. § 4 (11): "saját jogú nyugdíjas személy"; age and pension alone do not state that status.
    pensioner := TaxKernel.K.«huPensioner».bool j (TaxKernel.K.«retired».bool j false && a.pension > 0 && 65 ≤ a.age),
    -- Kata tv. § 2 point 2(b), Tbj. § 4 points 11,17 and Tny. § 18 (1) g): annual retired status after age 65 with pension asserts supplemental activity unless huPensioner is explicit.
    kataSupplemental := TaxKernel.K.«huPensioner».bool j (TaxKernel.K.«retired».bool j false && a.pension > 0 && 65 ≤ a.age),
    kata, kataRevenue := if kata then (if rev ≥ 0 then rev else a.selfEmployment) else 0,
    kataMonths := TaxKernel.K.«huKataMonths».nat j 12,
    ftMonths := TaxKernel.K.«huFullTimeMonths».int j (-1),
    interest, dividends, gains,
    -- Szocho tv. §§ 5 (3), 1 (5) (d): these flags assert that the entire respective receipt qualifies.
    eeaRegulatedDividend := TaxKernel.K.«huEeaRegulatedDividend».bool j ((c.bool? "huEeaRegulatedDividend").getD false),
    controlledMarketGain := TaxKernel.K.«huControlledMarketGain».bool j ((c.bool? "huControlledMarketGain").getD false),
    -- gfr1c (2026-11-30), Szocho tv. 5. § (6), Tbj. 4. § 1., 12. pont: an adult declared non-resident (`resident` or
    -- `taxResident` false) is taken to have no registered Hungarian domicile and no long-term residence right, so
    -- "külföldi"; `huTbjForeign` states it directly.
    szochoForeign := TaxKernel.K.«huTbjForeign».bool j ((j.getObjValAs? Bool "resident").toOption == some false ||
      (j.getObjValAs? Bool "taxResident").toOption == some false),
    year := c.year }

/-- 2025-only allowances (§ 29/G under-30 mothers from 2025.I.1; 2025. évi XV. tv. mothers of three from
2025.X.1) do not exist in earlier years. -/
def gateYear (y : Nat) (p : Person) : Person :=
  if y ≥ 2025 then p else { p with mother3 := false, u30Months := 0 }

def houseOf (c : HouseholdLine) (startOfYear : Bool := false) : House :=
  let couple := c.adults.length == 2 && (c.married || (c.bool? "cohabiting").getD false)
  let n := c.adults.length
  let split (x : Int) (i : Nat) : Int := if n ≥ 2 then (if i = 0 then half1 x else if i = 1 then half2 x else 0) else x
  -- `--eurostat`: the mothers-of-three exemption (2025. évi XV. tv., in force 2025.X.1) is a later-in-year change
  let persons := (c.adults.zip (List.range n)).map fun (a, i) =>
    (fun p => if startOfYear then { p with mother3 := false } else p) <| gateYear c.year <|
    -- 2026-11-30: Szja tv. 65. § (15 % on kamatjövedelem received) and Szocho tv. (13 % on it) give no deduction for interest
    -- an individual pays: a negative household interest is not income and lowers neither tax.
    personOf c i a (split (max 0 c.interest) i) (split c.dividends i) (split (max 0 c.capitalGains) i) (split c.rentalIncome i)
  let bens := c.childrenUnder 18 + ((c.int? "huStudents").getD 0).toNat
  let deps := bens + ((c.int? "huExtraDependants").getD 0).toNat
  { persons, couple, deps, bens, disabledKids := ((c.int? "huDisabledChildren").getD 0).toNat,
    firstMarriageMonths := if c.married then ((c.int? "huFirstMarriageMonths").getD 0).toNat else 0,
    cspMonths := ((c.int? "huCspMonths").getD 12).toNat,
    inYearCredit := (c.int? "huInYearCredit").getD 0, frame := c.int? "huFrame", year := c.year, startOfYear }

def personJson (p : Person) (s : Stage1) (fm fam tax tbg fc tb ss kt cs cz : Int) : Json :=
  Json.mkObj [("base", toJson s.base), ("atalanyTaxable", toJson s.atTaxable), ("mothers", toJson s.mothers),
    ("under25", toJson s.youth), ("under30Mothers", toJson s.u30), ("personal", toJson s.personal),
    ("firstMarriage", toJson fm), ("family", toJson fam), ("taxable", toJson (s.rest - fm - fam)),
    ("szja", toJson tax), ("tbGross", toJson tbg), ("familyContribCredit", toJson fc), ("tb", toJson tb),
    ("szochoSelf", toJson ss), ("kata", toJson kt), ("capitalSzja", toJson cs), ("capitalSzocho", toJson cz),
    ("age", toJson p.age)]

def outWith (args : List String) (c : HouseholdLine) : Out :=
  -- `--euromod` (convention, not statute; EUROMOD "Nowcasting prices" note, Feb 2025, s. 1.3-1.4: parameters "referred
  -- in EM to 30 June"; country report HU 2022-2025 lists the § 29/A (2) increase under "Additional notes (from 1st of
  -- July 2025)"): on 30 June 2025 the January-June family-allowance amounts and no mothers-of-three exemption
  -- (2025.X.1) were in force, the same parameters as on 1 January for an employee in 2022-2025, so it shares the
  -- start-of-year path. Not switched: the December 2023 minimum wage for sole traders' minimum bases (no grid case).
  let h := houseOf c (args.contains "--eurostat" || args.contains "--euromod")
  let r := compute h
  let n := h.persons.length
  let g (l : List Int) (i : Nat) : Int := l.getD i 0
  let persons := (List.range n).map fun i =>
    personJson (h.persons.getD i default) (r.stages.getD i default) (g r.firstMarriage i) (g r.family i)
      (g r.szja i) (g r.tbGross i) (g r.famCredit i) (g r.tb i) (g r.szochoSelf i) (g r.kata i) (g r.capSzja i)
      (g r.capSzocho i)
  let szjaAll := sumInts r.szja
  Out.make c "HU" "HUF" (szjaAll + sumInts r.capSzja)
    (surtaxes := [("szochoCapital", sumInts r.capSzocho), ("szochoSelfEmployed", sumInts r.szochoSelf),
      ("kata", sumInts r.kata)])
    (employeeSocial := sumInts r.tb) (benefits := r.csp)
    (detail := [Out.d "taxableIncome" (sumInts r.taxable), Out.d "taxBeforeCredits" szjaAll,
      Out.d "familyFrame" r.frame, Out.d "familyUsedAgainstTax" (sumInts r.family),
      Out.d "familyContribCredit" (sumInts r.famCredit), Out.d "tbGross" (sumInts r.tbGross),
      Out.d "under25" (sumInts (r.stages.map (·.youth))), Out.d "mothers" (sumInts (r.stages.map (·.mothers))),
      Out.d "capitalSzja" (sumInts r.capSzja), Out.d "csaladiPotlek" r.csp,
      Out.dBool "couple" h.couple, ("persons", Json.arr persons.toArray),
      -- Szja tv. 8. § (1), 29/A. § (2): name the year selected by the canonical input.
      Out.dStr "note" ("Szja tv. " ++ toString c.year ++ " (annual return), Tbj. 18.5 % TB with family contribution allowance, Cst. családi pótlék; amounts in whole forints")])
    (unsupported := ["CSED/GYED/örökbefogadói díj allowance (2025. évi XVI. tv.) not modelled",
      "ordinary business profit and dividend beyond supplied selfEmployment income not modelled; flat-rate rules apply only while eligible",
      "monthly withholding (adóelőleg) not modelled: annual liability only",
      "children 18+ in education only via huStudents"] ++
      (if (List.range c.adults.length).any (fun i => kataCompanyTermination c (rawAdult c i)) then
        ["KATA ended before an asserted non-taxi company-payer receipt under Kata tv. § 5 (1) g); receipt date, earlier KATA months and ordinary business income/contributions require separate facts"] else []) ++
      (if (c.adults.zip (List.range c.adults.length)).any
          (fun (a, i) => flatRateOverLimit c (rawAdult c i) a.selfEmployment) then
        ["flat-rate eligibility ends at the statutory receipts limit; stated gross receipts require booked withdrawal for ordinary PIT, while income that itself exceeds the limit is treated as ordinary personal income; other business profit, dividend and part-year minimum contributions without month-level dates remain unmodelled"] else []) ++
      (if h.persons.any (fun p => p.kata && p.kataSupplemental) then
        ["KATA unavailable for explicitly asserted supplemental activity; ordinary business taxation needs separate income facts"] else []) ++
      -- Kata tv. § 2 point 2(a), § 3: a declared twelve months at 36+ hours/week excludes the fixed regime.
      (if h.persons.any (fun p => p.kata && p.ftMonths ≥ 12) then
        ["KATA unavailable for asserted all-year employment of at least 36 hours per week; ordinary business taxation needs separate income facts"] else []) ++
      -- Y2026 (builder 2): what the 2026 copy keeps at 2025 or does not model
      (if c.year = 2026 then ["tax year 2026: TB járulék 18,5 %, szocho 13 % and the családi pótlék amounts kept at 2025 (not read for 2026, grade C)",
        "tax year 2026: kedvezmény of mothers of two under 40 (exempt from 2026.I.1) not modelled (grade C)"]
       else if c.year = 2022 then ["tax year 2022: KATA: the old regime (January-August 2022, 2012. évi CXLVII. tv.) is not modelled (2022. évi XIII. tv. rules used)"]
       else if c.year = 2023 || c.year = 2024 then ["tax year " ++ toString c.year ++ ": the under-25 cap uses the 2025 amount (the KSH July average wage of the year before not cited); szocho on interest under the 2023 emergency decree not modelled; KATA as in 2025 (2022. évi XIII. tv.)"] else []))

def out (c : HouseholdLine) : Out := outWith [] c

def country : Country :=
  { code := "HU", name := "Hungary", currency := "HUF", year := "2025", compute := out, computeWith := outWith }

end HuTax26
