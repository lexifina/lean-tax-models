import AtTax.Tax
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Austria 2025: the household (contract `HouseholdLine` → `Out`)

* Taxpayers: each adult is assessed alone. Investment income (household totals) is split equally (contract);
  interest is taken as bank interest (§ 27a Abs. 1 Z 1, 25 %), dividends and capital gains as listed shares (27,5 %).
* Wages are paid in 14 instalments by default (12 laufende + 13th/14th as sonstige Bezüge, as the OECD assumes);
  `--payments=12|13|14` or the household field `"atPayments"` changes that.
* A couple (§ 106 Abs. 3, § 33 Abs. 4 Z 1): married, or `"cohabiting": true`. Two other adults are two separate
  taxpayers; the children are then the first adult's (Alleinerzieher).
* Children: Familienbeihilfe for every child under 18 (FLAG § 2 Abs. 1 lit. a); 18-23 only with the household
  field `"atChildrenInEducation": true` (lit. b, not checked further). Kinderabsetzbetrag with each.
* Familienbonus Plus (§ 33 Abs. 3a Z 3): a couple may claim each child's amount on one partner or half each; the
  model tries every allocation and keeps the cheapest (`--fbp=a1|a2|half` fixes it).
* Familienbeihilfe recipient (for § 33 Abs. 7 lit. b): the second adult (FLAG § 2a: the household-running parent,
  "vorrangig … die Mutter"; assumption).
Options: `--oecd` (OECD convention for the age band of the 6-year-old child, FINDINGS F2), `--kmb-literal`
(literal reading of § 33 Abs. 7; default is the BMF's per-child reading, FINDINGS), `--payments=N`, `--fbp=…`.
-/

namespace AtTax
open TaxKernel

/-- L057 (reviewer D6 2026-12-12, vendored 1.x copy): the Familienbonus Plus allocation fixed by `--fbp=a1|a2|half` (EStG § 33 Abs. 3a Z 3); was a String
compared in the rules. `auto` (the default) tries every allocation; any other text is `other`: it fixes no allocation
(as before) and is reported in `unsupported`. -/
inductive FbpAlloc where
  | auto | a1 | a2 | half | other (text : String)
  deriving Repr, BEq, Inhabited
def FbpAlloc.ofString : String → FbpAlloc
  | "auto" => .auto | "a1" => .a1 | "a2" => .a2 | "half" => .half | s => .other s
-- provenance: regression (the typed reading selects the same inputs as the text comparisons it replaces)
#guard ["auto", "a1", "a2", "half", "", "A1"].all fun s =>
  (FbpAlloc.ofString s == .auto) == (s == "auto") && (FbpAlloc.ofString s == .a1) == (s == "a1") &&
  (FbpAlloc.ofString s == .a2) == (s == "a2") && (FbpAlloc.ofString s == .half) == (s == "half")

structure Opts where
  oecd : Bool := false
  kmbLiteral : Bool := false
  payments : Option Int := none
  fbp : FbpAlloc := .auto
  withholding : Bool := false
  aprilAt6 : Bool := false
  noGfb : Bool := false
  noVfb : Bool := false
  noRegel : Bool := false
  /-- Explicit application of EStG § 27a Abs. 5 to each adult. -/
  regel : Bool := false
  /-- `--eurostat`: Eurostat earn_net ESMS 3.4 (sha256 89ab2734..., `tests/data/_methodology/earn_net_esms.htm`) -/
  eurostat : Bool := false
  deriving Repr, Inhabited

def parseOpts (args : List String) : Opts :=
  args.foldl (fun o a =>
    if a == "--oecd" then { o with oecd := true }
    else if a == "--eurostat" then { o with eurostat := true }
    else if a == "--no-gfb" then { o with noGfb := true }
    else if a == "--no-vfb" then { o with noVfb := true }
    else if a == "--no-regel" then { o with noRegel := true }
    else if a == "--regel" then { o with regel := true }
    else if a == "--bmf-pension-april" then { o with aprilAt6 := true }
    else if a == "--withholding" then { o with withholding := true }
    else if a == "--kmb-literal" then { o with kmbLiteral := true }
    else if a.startsWith "--payments=" then { o with payments := (a.drop 11).toString.toInt? }
    else if a.startsWith "--fbp=" then { o with fbp := FbpAlloc.ofString (a.drop 6).toString }
    else o) {}

/-- Children for whom Familienbeihilfe (and so the Kinderabsetzbetrag, § 106 Abs. 1) is paid. -/
def fbChildren (c : HouseholdLine) : List Nat :=
  let edu := (c.bool? "atChildrenInEducation").getD false
  (c.children.map (·.age)).filter fun a => a < 18 ∨ (edu ∧ a < 24)

/-- FLAG § 8 Abs. 2, 3, 8; § 9; EStG § 33 Abs. 3: Familienbeihilfe + Geschwisterstaffel + Schulstartgeld +
Mehrkindzuschlag + Kinderabsetzbetrag for the year (cents). `oecd`: a child aged 3-9 gets the amount from age 10. -/
def familyBenefits (ages : List Nat) (oecd : Bool) (familyEinkommen : Int) (y : YP := yp2025) (eurostat : Bool := false) :
    Int :=
  let n := ages.length
  let fb := sumInts (ages.map fun a =>
    -- `eurostat` (ESMS 3.4): "dependent children aged between 6 and 11 years ... If the amounts vary within this age
    -- range, the most generous are used": a child aged 6-11 gets the largest FLAG § 8 Abs. 2 amount over ages 6-11
    if eurostat ∧ 6 ≤ a ∧ a ≤ 11 then 12 * ([6, 7, 8, 9, 10, 11].map (fbByAgeY y)).foldl max 0
    else 12 * fbByAgeY y (if oecd ∧ 3 ≤ a ∧ a < 10 then 10 else a))
  let gs := 12 * (n : Int) * geschwisterY y n
  let ss := y.schulstart * ((ages.filter fun a => 6 ≤ a ∧ a ≤ 15).length : Int)
  let mkz := if n ≥ 3 ∧ familyEinkommen ≤ mkzLimit then 12 * y.mkzMonth * ((n : Int) - 2) else 0
  let kab := 12 * y.kabMonth * (n : Int)
  -- FLAG § 8 Abs. 10: one-off amount per child (August 2022)
  let oneOff := y.fbOneOff * (n : Int)
  fb + gs + ss + mkz + kab + oneOff

/-- Familienbonus Plus per child and year (§ 33 Abs. 3a Z 1; for 2022 § 124b Z 392:
"§ 33 Abs. 3a Z 1 in der Fassung des Bundesgesetzes BGBl. I Nr. 10/2022 ist für Kalendermonate ab Jänner 2022 anzuwenden"). -/
def fbpYear (age : Nat) (y : YP := yp2025) : Int :=
  if age < 18 then 12 * y.fbpU18 else 12 * y.fbp18

/-- All allocations of the children's Familienbonus between two partners: each child to the first (0), the
second (1) or half each (2) (§ 33 Abs. 3a Z 3 lit. a). Returns (amount on partner 1, amount on partner 2). -/
def fbpAllocations : List Int → List (Int × Int)
  | [] => [(0, 0)]
  | a :: rest =>
    (fbpAllocations rest).flatMap fun (x, y) =>
      [(x + a, y), (x, y + a), (x + a / 2, y + (a - a / 2))]

/-- The narrow ASVG § 51 Abs. 7 branch does not combine separate wage-changing facts. -/
def deferralUnmixed (a : Lean.Json) : Bool :=
  ["terminationPayment", "employerPensionContribution", "companyCarListPrice",
   "employeeShareBenefit", "employerHousingValue", "wagesForWorkAbroad",
   "socialContributionAssessmentBase"].all (fun k => intField a k == 0) &&
    !(TaxKernel.K.«inboundRegimeElected».bool a)

/-- Calendar and payment-count facts must be whole JSON numbers, not rounded. -/
def wholeNumberOrAbsent (j : Lean.Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .error _ | .ok Lean.Json.null => true
  | .ok (Lean.Json.num n) => n.mantissa % ((10 : Int) ^ n.exponent) == 0
  | _ => false

/-- ASVG § 49 Abs. 3 Z 18 lit. b; EStG § 26 Z 7 lit. a: an expressly additional
employer payment to a qualifying domestic fund, apart from the unchanged cash wages. -/
def additionalPensionFacts (adult : Lean.Json) : Bool :=
  let conversionOk := match adult.getObjVal? TaxKernel.K.«atPensionWageConversionTaxable».name with
    | .error _ | .ok (.bool false) => true
    | _ => false
  adult.getObjValD TaxKernel.K.«atPensionAdditionalDomesticFundConfirmed».name == Lean.Json.bool true && conversionOk &&
    !(adult.getObjVal? TaxKernel.K.«atPensionConvertedWages».name).isOk &&
    18 ≤ TaxKernel.K.«age».int adult && TaxKernel.K.«age».int adult < 60 &&
    0 < TaxKernel.K.«wages».int adult && 0 < TaxKernel.K.«employerPensionContribution».int adult &&
    ["age", "wages", "employerPensionContribution"].all (wholeNumberOrAbsent adult) &&
    deferralUnmixed (adult.setObjVal! TaxKernel.K.«employerPensionContribution».name (Lean.toJson (0 : Int)))

/-- AlVG Art. I § 1 Abs. 2 lit. e; APG §§ 4, 38; IESG § 12 Abs. 2:
the caller confirms twelve equal regular payments, the birthday month, any
equal special-payment months, one employment and no earlier exemption. If the
annual amount does not divide exactly, the caller confirms the model's equal
payments rounded half-up to cents and the annual amount rounded to euros. -/
def avAge63BirthdayEligible (year : Nat) (pay : Int) (h a : Lean.Json) : Bool :=
  let month := TaxKernel.K.«atAvAge63BirthdayMonth».int a
  let m1 := TaxKernel.K.«atAvAge63SpecialMonth1».int a
  let m2 := TaxKernel.K.«atAvAge63SpecialMonth2».int a
  let wages := TaxKernel.K.«wages».int a
  let specialOk := if pay == 12 then m1 == 0 && m2 == 0 else
    TaxKernel.K.«atAvAge63SpecialPaymentsConfirmed».bool a && 1 <= m1 && m1 <= 12 &&
      (if pay == 13 then m2 == 0 else m1 <= m2 && m2 <= 12)
  -- AlVG Art. I § 1 Abs. 2 lit. e; KommStG § 9: one payment cannot have two different months.
  let p1 := TaxKernel.K.«atPayrollSpecialPaymentMonth1».int a
  let p2 := TaxKernel.K.«atPayrollSpecialPaymentMonth2».int a
  let payrollDatesOk := !(TaxKernel.K.«atViennaSoleEmployeeFullYear».bool a) ||
    (["atPayrollSpecialPaymentMonth1", "atPayrollSpecialPaymentMonth2"].all (wholeNumberOrAbsent a) &&
      ((p1 == m1 && p2 == m2) || (pay == 14 && p1 == m2 && p2 == m1)))
  let exactFacts := ["age", "wages", "atAvAge63BirthdayMonth", "atAvAge63SpecialMonth1",
    "atAvAge63SpecialMonth2"].all (wholeNumberOrAbsent a) && wholeNumberOrAbsent h "atPayments"
  -- AlVG Art. I § 1 Abs. 2 lit. e; APG § 4 Abs. 2: a historical birthday must be dated to its assessment year.
  let historical := 2022 <= year && year <= 2024 && h.getObjValD TaxKernel.K.«year».name == Lean.toJson year
  (historical || year == 2025 || year == 2026) && exactFacts && 12 <= pay && pay <= 14 && TaxKernel.K.«atPayments».int h == pay &&
    TaxKernel.K.«age».int a == 63 && wages > 0 &&
    (wages % pay == 0 || TaxKernel.K.«atAvAge63RoundedEqualPaymentsConfirmed».bool a) && specialOk && payrollDatesOk &&
    1 <= month && month <= 12 && TaxKernel.K.«atAvAge63BirthdayConfirmed».bool a &&
    !(TaxKernel.K.«atAvAge63FullYearExempt».bool a) && !(TaxKernel.K.«atPensionDeferralFullYear».bool a) &&
    deferralUnmixed a

/-- GSVG §§ 35a, 35b, 48; ASVG §§ 45, 54: the caller confirms simultaneous
full-year compulsory insurance, one unchanged job with twelve equal regular and
two equal special payments, and coverage for the separate accident contribution. -/
def combinedSocialCeilingEligible (year : Nat) (payments : Option Int) (h a : Lean.Json) : Bool :=
  let wages := TaxKernel.K.«wages».int a
  -- GSVG §§ 35a, 35b: count confirmed special payments; do not infer them from a clamped or default schedule.
  let scheduleOk := if (h.getObjVal? TaxKernel.K.«atPayments».name).isOk then
    wholeNumberOrAbsent h "atPayments" && TaxKernel.K.«atPayments».int h == 14 && payments.getD 14 == 14
    else payments == some 14
  (year == 2025 || year == 2026) && scheduleOk && ["age", "wages", "selfEmployment"].all (wholeNumberOrAbsent a) &&
    -- GSVG § 2 Abs. 1 Z 1, §§ 35a, 35b: confirmed compulsory cover is not a profit test.
    -- GSVG § 26(3),(4): the regular ASVG wage alone covers the monthly minimum.
    TaxKernel.K.«age».int a > 0 && 100 * wages > 14 * geringfuegig &&
    TaxKernel.K.«atCombinedSocialCeilingConfirmed».bool a && !(TaxKernel.K.«atPensionDeferralFullYear».bool a) &&
    TaxKernel.K.«pension».int a == 0 && TaxKernel.K.«farmIncome».int a == 0 &&
    (deferralUnmixed a || (wholeNumberOrAbsent h "year" && additionalPensionFacts a &&
      ["pension", "farmIncome", "companyCarListPrice", "employeeShareBenefit", "terminationPayment",
       "employerHousingValue", "wagesForWorkAbroad", "socialContributionAssessmentBase"].all (wholeNumberOrAbsent a)))

/-- Confirmed annual single-operator farm at its unchanged standard assessed value, not operating profit. -/
def farmOverlapUv? (year : Nat) (payments : Option Int) (home adult : Lean.Json) (monthlyMaximum : Int) : Option Int := do
  let valuation ← (adult.getObjValD TaxKernel.K.«atFarmEinheitswert».name).getInt?.toOption
  let wages ← (adult.getObjValD TaxKernel.K.«wages».name).getInt?.toOption
  let trade ← (adult.getObjValD TaxKernel.K.«selfEmployment».name).getInt?.toOption
  let farm ← (adult.getObjValD TaxKernel.K.«farmIncome».name).getInt?.toOption
  let age ← (adult.getObjValD TaxKernel.K.«age».name).getInt?.toOption
  let fields ← adult.getObj?.toOption
  guard ((year == 2025 || year == 2026) && home.getObjValD TaxKernel.K.«year».name == Lean.toJson year &&
    adult.getObjValD TaxKernel.K.«atFarmSoleStandardYear».name == Lean.toJson year &&
    adult.getObjValD TaxKernel.K.«atCombinedSocialCeilingConfirmed».name == Lean.Json.bool true &&
    home.getObjValD TaxKernel.K.«atPayments».name == Lean.toJson (14 : Int) && payments.getD 14 == 14 &&
    18 ≤ age && age < 60 && 100 * wages > 14 * geringfuegig && farm > 0 && trade > 0 &&
    fields.toList.all (fun field => ["age", "wages", "selfEmployment", "farmIncome", "atCombinedSocialCeilingConfirmed",
      "atFarmSoleStandardYear", "atFarmEinheitswert", "atFarmPitAmount"].contains field.1 ||
      (field.1 == "pension" && field.2 == Lean.toJson (0 : Int))))
  -- BSVG §§ 33a, 33b: full-year ASVG and confirmed GSVG bases exhaust both ceilings before the farm.
  guard (100 * trade ≥ max 0 (14 * monthlyMaximum - 100 * wages))
  -- BSVG §§ 2, 23(2),(10), 30(1); BGBl. II 417/2024 and 263/2025 §§ 5–6: standard first valuation band, sole operator.
  guard (1500 ≤ valuation && valuation ≤ 5000 && valuation % 100 == 0)
  let coefficient := if year == 2026 then 2663301 else 2482107
  let minimum := if year == 2026 then 109121 else 101697
  let monthlyBase := max minimum (divR .halfUp (valuation * coefficient) 100000)
  return 12 * r2 (190 * monthlyBase)

/-- GSVG §§ 35a, 35b, 48; ASVG §§ 45, 49, 54: count insured wages, not uncapped gross remuneration. -/
def combinedEmploymentBase? (year : Nat) (payments : Option Int) (home adult : Lean.Json)
    (monthlyMaximum : Int) : Option Int := do
  let wages := 100 * TaxKernel.K.«wages».int adult
  if combinedSocialCeilingEligible year payments home adult || (farmOverlapUv? year payments home adult monthlyMaximum).isSome then
    return min wages (14 * monthlyMaximum)
  let rawPay? := (home.getObjValD TaxKernel.K.«atPayments».name).getInt?.toOption
  let count := match payments, rawPay? with
    | some p, _ => p
    | none, some p => p
    | none, none => 14
  let homeYearOk := wholeNumberOrAbsent home "year" &&
    ((home.getObjValD TaxKernel.K.«year».name).getInt?.toOption.map (· == (year : Int)) |>.getD true)
  guard ((year == 2025 || year == 2026) && wholeNumberOrAbsent home "atPayments" &&
    (count == 12 || count == 14) && payments.getD count == count && homeYearOk &&
    TaxKernel.K.«selfEmployment».int adult > 0 &&
    adult.getObjValD TaxKernel.K.«atCombinedSocialCeilingConfirmed».name != Lean.Json.bool false)
  let share := TaxKernel.K.«employeeShareBenefit».int adult
  let zeroOrMissing := fun key => wholeNumberOrAbsent adult key && intField adult key == 0
  let falseOrMissing := fun key => [Lean.Json.null, Lean.Json.bool false].contains (adult.getObjValD key)
  guard (["age", "wages", "selfEmployment", "employeeShareBenefit"].all (wholeNumberOrAbsent adult) &&
    TaxKernel.K.«age».int adult ≥ 0 && wages > count * geringfuegig && share ≥ 0 &&
    ["pension", "farmIncome", "terminationPayment", "employerPensionContribution", "atPensionConvertedWages",
      "companyCarListPrice", "employerHousingValue", "wagesForWorkAbroad", "socialContributionAssessmentBase"].all zeroOrMissing &&
    ["atPensionDeferralFullYear", "inboundRegimeElected", "atShareSpecialConfirmed", "atShareSpecialViennaConfirmed",
      "employeeShareScheme"].all falseOrMissing)
  -- ASVG §§ 45, 54; GSVG §§ 35a, 35b, 48: coordinate combined ASVG + GSVG ceiling up to 12 * gsvgMaxMonth.
  guard (share == 0 || wages ≥ count * monthlyMaximum)
  return min wages (count * monthlyMaximum)

/-- EStG §§ 2, 28; ABGB § 1237: the caller confirms all net rent is received by one of two adults. -/
def rentalSoleRecipientValid (h : Lean.Json) : Bool :=
  let recipient := TaxKernel.K.«atRentalRecipient».int h
  ((TaxKernel.K.«adults».arr h).toList).length == 2 && TaxKernel.K.«atRentalSoleRecipientConfirmed».bool h &&
    !(TaxKernel.K.«atRentalEqualSharesConfirmed».bool h) && wholeNumberOrAbsent h "atRentalRecipient" &&
    (recipient == 1 || recipient == 2)

/-- EStG §§ 2, 28: the caller confirms the two adults receive equal shares. -/
def rentalEqualSharesValid (h : Lean.Json) : Bool :=
  ((TaxKernel.K.«adults».arr h).toList).length == 2 && TaxKernel.K.«atRentalEqualSharesConfirmed».bool h &&
    !(TaxKernel.K.«atRentalSoleRecipientConfirmed».bool h) && wholeNumberOrAbsent h "atRentalRecipient" &&
    TaxKernel.K.«atRentalRecipient».int h == 0

/-- EStG §§ 2, 16, 28: confirmed paid interest producing an unrestricted current-year rental loss. -/
def rentalLossInterest (year : Nat) (household : Lean.Json) : Int :=
  if !TaxKernel.K.«atRentalCurrentLossOffsetConfirmed».bool household then 0 else
  let rent := TaxKernel.K.«rentalIncome».int household
  let interest := TaxKernel.K.«investmentLoanInterest».int household
  let validFlag := fun key => match household.getObjVal? key with
    | .error _ | .ok (.bool _) => true
    | _ => false
  let ownerKnown := if (TaxKernel.K.«adults».arr household).size == 1 then
    !TaxKernel.K.«atRentalEqualSharesConfirmed».bool household &&
    (if TaxKernel.K.«atRentalSoleRecipientConfirmed».bool household then TaxKernel.K.«atRentalRecipient».int household == 1
     else TaxKernel.K.«atRentalRecipient».int household == 0)
    else rentalSoleRecipientValid household || rentalEqualSharesValid household
  -- EStG §§ 2 Abs. 2, 2a; 16 Abs. 1 Z 1; 28 Abs. 1 Z 1: unrestricted current loss of the identified owner(s).
  if (year == 2025 || year == 2026) &&
      TaxKernel.K.«atRentalLoanInterestConfirmed».bool household && ownerKnown &&
      ["atRentalSoleRecipientConfirmed", "atRentalEqualSharesConfirmed"].all validFlag &&
      ["rentalIncome", "investmentLoanInterest", "atRentalRecipient"].all (wholeNumberOrAbsent household) &&
      0 < rent && rent < interest then interest else 0

/-- EStG §§ 2, 28; ABGB §§ 1237, 839: marriage does not split rental property or income (ABGB § 1237);
allocate 100% to the identified recipient (adult 1 by default in 2025–2026), or 50/50 when equal
co-ownership is confirmed (ABGB § 839). -/
def rentalShareCents (c : HouseholdLine) (index : Nat) (defaultShare : Int) : Int :=
  let expense := rentalLossInterest c.year c.raw
  let rent := c.rentalIncome - expense
  if rentalSoleRecipientValid c.raw then
    if TaxKernel.K.«atRentalRecipient».int c.raw == Int.ofNat (index + 1) then 100 * rent else 0
  else if (c.year == 2025 || c.year == 2026) && rentalEqualSharesValid c.raw &&
      wholeNumberOrAbsent c.raw "rentalIncome" then 50 * rent
  else if c.year == 2025 || c.year == 2026 then
    if index == 0 then 100 * rent else 0
  else 100 * (defaultShare - expense)

/-- Klimabonusgesetz § 8 Abs. 1–4: the adult confirms eligibility and actual receipt in 2022 of the adult supplement, not the basic bonus. -/
def adultInflationReceived2022 (c : HouseholdLine) (adult : Lean.Json) : Bool :=
  c.year == 2022 && c.raw.getObjValD TaxKernel.K.«year».name == Lean.toJson (2022 : Nat) &&
    !(c.bool? "atClimate2022AllMembersEligible").getD false &&
    (adult.getObjValD TaxKernel.K.«age».name).getInt?.toOption.any (· ≥ 18) &&
    adult.getObjValD TaxKernel.K.«atAdultInflationSupplementReceivedIn2022».name == Lean.Json.bool true

/-- Klimabonusgesetz §§ 2, 3 Abs. 1, 4 Abs. 1, 6 Abs. 2: the adult's final award for
2024, paid in 2024, in whole euros. The award establishes eligibility and category;
no entitlement or address is inferred. Convert the documented amount to cents. -/
def adultRegionalAward2024 (c : HouseholdLine) (adult : Lean.Json) : Int :=
  if c.year != 2024 || c.raw.getObjValD TaxKernel.K.«year».name != Lean.toJson (2024 : Nat) ||
      !(adult.getObjValD TaxKernel.K.«age».name).getInt?.toOption.any (· ≥ 18) then 0 else
  let amount := (adult.getObjValD TaxKernel.K.«atAdultRegionalBonusPaidForAndIn2024».name).getInt?.toOption.getD 0
  -- § 3(1) „Sockelbetrag in Höhe von 145 Euro“, „auf volle fünf Euro aufzurunden“; § 4(1) „0“, „33“, „66“, „100 Prozent des Sockelbetrags“.
  if [145, 195, 245, 290].contains amount then 100 * amount else 0

def personsOf (c : HouseholdLine) (o : Opts) : List PersonIn :=
  let pay := (o.payments.getD ((c.int? "atPayments").getD 14))
  let pay := clamp 12 14 pay
  let n := c.adults.length
  let inv1 := fun (x : Int) => if n ≥ 2 then half1 x else x
  let inv2 := fun (x : Int) => if n ≥ 2 then half2 x else 0
  c.adults.zipIdx.map fun (a, i) =>
    let sel := fun (x : Int) => if i = 0 then inv1 x else if i = 1 then inv2 x else 0
    { age := a.age, wagePay := divR .halfUp (100 * a.wages) pay, payments := pay,
      adultInflationReceipt2022 := !o.withholding && adultInflationReceived2022 c ((TaxKernel.K.«adults».arr c.raw).toList.getD i Lean.Json.null),
      adultRegionalAward2024 := if o.withholding then 0 else adultRegionalAward2024 c ((TaxKernel.K.«adults».arr c.raw).toList.getD i Lean.Json.null),
      avAge63FullYear :=
        let raw := ((TaxKernel.K.«adults».arr c.raw).toList).getD i Lean.Json.null
        -- AlVG Art. I § 1(2)(e), APG § 4(2): all wage months follow the applicable birthday.
        let historical := 2022 <= c.year && c.year <= 2024 &&
          c.raw.getObjValD TaxKernel.K.«year».name == Lean.toJson c.year &&
          ["age", "wages", "atAvAge63BirthdayMonth"].all (wholeNumberOrAbsent raw) &&
          !TaxKernel.K.«atAvAge63BirthdayConfirmed».bool raw
        (historical || c.year == 2025 || c.year == 2026) && a.age == 63 &&
          TaxKernel.K.«atAvAge63FullYearExempt».bool raw && TaxKernel.K.«atAvAge63BirthdayMonth».int raw == 0,
      avAge63BirthdayMonth :=
        let raw := ((TaxKernel.K.«adults».arr c.raw).toList).getD i Lean.Json.null
        if AtTax.avAge63BirthdayEligible c.year pay c.raw raw then TaxKernel.K.«atAvAge63BirthdayMonth».int raw else 0,
      avAge63SpecialMonth1 := intField (((TaxKernel.K.«adults».arr c.raw).toList).getD i Lean.Json.null) "atAvAge63SpecialMonth1",
      avAge63SpecialMonth2 := intField (((TaxKernel.K.«adults».arr c.raw).toList).getD i Lean.Json.null) "atAvAge63SpecialMonth2",
      combinedAnnualWages :=
        let raw := ((TaxKernel.K.«adults».arr c.raw).toList).getD i Lean.Json.null
        combinedEmploymentBase? c.year o.payments c.raw raw (ypOf c.year).hbglMonth,
      -- § 51 Abs. 7: the person explicitly confirms every regular payment month qualifies.
      deferredPensionYear := boolField (((TaxKernel.K.«adults».arr c.raw).toList).getD i Lean.Json.null) "atPensionDeferralFullYear" &&
        AtTax.deferralUnmixed (((TaxKernel.K.«adults».arr c.raw).toList).getD i Lean.Json.null) &&
        (c.int? "atPayments").isSome && (c.int? "atPayments").getD 14 == pay &&
        (pay == 12 || boolField (((TaxKernel.K.«adults».arr c.raw).toList).getD i Lean.Json.null)
          "atPensionDeferralSpecialPaymentsConfirmed") && -- ASVG § 54 Abs. 3
        (100 * a.wages ≤ pay * (ypOf c.year).hbglMonth ||
          boolField (((TaxKernel.K.«adults».arr c.raw).toList).getD i Lean.Json.null)
            "atPensionDeferralSingleEmploymentConfirmed"), -- ASVG §§ 45, 54
      pensionPay := divR .halfUp (100 * a.pension) 14, self := 100 * a.selfEmployment,
      -- Internal farm-PIT base populated by the global household-concept layer (EStG § 21).
      farm :=
        let raw := ((TaxKernel.K.«adults».arr c.raw).toList).getD i Lean.Json.null
        let gross := 100 * TaxKernel.K.«atFarmPitAmount».int raw
        if gross == 0 then 0 else gross - (farmOverlapUv? c.year o.payments c.raw raw (ypOf c.year).hbglMonth).getD 0,
      rental := rentalShareCents c i (sel c.rentalIncome), interest := 100 * sel c.interest,
      other27 := 100 * sel (max 0 (c.dividends + c.capitalGains)), charitable := 100 * sel c.charitable,
      aprilAt6 := o.aprilAt6, noGfb := o.noGfb, noVfb := o.noVfb,
      -- EStG § 27a Abs. 5: a person must apply; otherwise use § 27a Abs. 1 rates.
      noRegel := o.noRegel || !(o.regel || boolField (((TaxKernel.K.«adults».arr c.raw).toList).getD i Lean.Json.null) "atRegelbesteuerung"), year := c.year }

/-- Has income from § 2 Abs. 3 Z 1-4 (the 30-day condition of § 33 Abs. 7; assumed met when there is any). -/
def active (p : PersonIn) : Bool := p.wagePay > 0 ∨ p.pensionPay > 0 ∨ p.self ≠ 0 ∨ p.farm ≠ 0

/-- § 33 Abs. 7: who receives the Kindermehrbetrag (at most one taxpayer). Eligibility threshold: "unter 700 Euro"
(`literal`) or 700 € per child (BMF: "Einkommensteuer unter 1.400 Euro" for two children). Lit. a: the taxpayer with
the AVAB/AEAB; lit. b: both partners below the threshold, then "nur der Familienbeihilfeberechtigte" (the second
adult, assumption). -/
def kmbRecipient (literal : Bool) (nKids : Nat) (couple av1 av2 : Bool) (t1a t1b : Int) (act1 act2 : Bool)
    (y : YP := yp2025) : Option Nat :=
  let thr := if literal then y.kmbPerChild else y.kmbPerChild * (nKids : Int)
  if nKids = 0 then none
  else if av1 ∧ t1a < thr ∧ act1 then some 0
  else if av2 ∧ t1b < thr ∧ act2 then some 1
  else if couple ∧ t1a < thr ∧ t1b < thr then (if act2 then some 1 else if act1 then some 0 else none)
  else none

def unconfirmedEmployeeAv (year age : Nat) (fullYear : Bool) (month regular special : Int) : Int :=
  if 2022 <= year && year <= 2026 && age == 63 && !fullYear && month == 0 then
    regular + special -- AlVG Art. I § 1 Abs. 2 lit. e: exemption begins the following month.
  else 0

def avTimingNotice := "AlVG Art. I § 1 Abs. 2 lit. e: the first exempt wage month is not established for an employee aged 63. unconfirmedEmployeeAvCents is the employee unemployment contribution included for such employees, not a confirmed liability."

structure HhResult where
  taxes : List PTax
  bases : List Base
  unconfirmedAvCents : Int
  regel : List Bool
  fbpAlloc : Int × Int
  benefits : Int
  deriving Inhabited

/-- EStG § 33 Abs. 3a and Abs. 4 Z 2: this explicit fact attests that
adult 2 is the eligible sole parent and claimant for all represented children. -/
def secondAdultSoleClaimant (c : HouseholdLine) (o : Opts) (couple : Bool) : Bool :=
  !couple && c.adults.length == 2 &&
    (c.bool? "atSecondAdultSoleParentClaimant").getD false &&
    (o.fbp == FbpAlloc.auto || o.fbp == FbpAlloc.a2)

/-- EStG § 33 Abs. 3a Z 3 lit. b: adult 2's eligibility for the maintenance
credit and the selected Familienbonus allocation must be explicitly attested. -/
def secondAdultMaintenanceEligible (c : HouseholdLine) (couple : Bool) : Bool :=
  !couple && c.adults.length == 2 &&
    (c.bool? "atSecondAdultMaintenanceEligible").getD false &&
    !((c.bool? "atSecondAdultSoleParentClaimant").getD false)

/-- EStG § 33 Abs. 4 Z 3: 12 months for one explicitly confirmed first and
only maintained child. Other years, children and periods remain uncomputed. -/
def requestedMaintenanceCredit (c : HouseholdLine) (couple : Bool) : Int :=
  if (c.year == 2025 || c.year == 2026) && secondAdultMaintenanceEligible c couple &&
      (c.bool? "atMaintenanceFirstChildOnly").getD false &&
      c.children.length == 1 && (fbChildren c).length == 1 then
    if c.year == 2025 then 44400 else 45600
  else 0

/-- Taxes of all adults for one Familienbonus allocation. -/
def evalAlloc (c : HouseholdLine) (o : Opts) (ps : List PersonIn) (couple : Bool) (nKids : Nat) (alloc : Int × Int) :
    List (PTax × Base × Bool) :=
  let y := ypOf c.year
  -- § 27a Abs. 5: use each person's applied method when computing related income limits.
  let b0s := ps.map fun p => base p (!p.noRegel)
  let eink := b0s.map (·.einkuenfte)
  let t1s := b0s.map fun b => tariffTax b.assessmentIncome y
  let e1 := eink.headD 0
  let e2 := eink[1]?.getD 0
  -- § 33 Abs. 4 Z 1: Alleinverdiener (couple, ≥ 1 child, partner's Einkünfte ≤ 7 284 €; both → the higher earner)
  let q1 := couple ∧ nKids > 0 ∧ e2 ≤ y.avabPartnerLimit
  let q2 := couple ∧ nKids > 0 ∧ e1 ≤ y.avabPartnerLimit
  let av1 := q1 ∧ (¬ q2 ∨ e1 ≥ e2)
  let av2 := q2 ∧ ¬ av1
  -- EStG § 33 Abs. 4 Z 2: an attested sole-parent claimant may be adult 2.
  let ae2 := ¬ couple ∧ nKids > 0 ∧ secondAdultSoleClaimant c o couple
  let ae1 := ¬ couple ∧ nKids > 0 ∧ ¬ ae2
  let avab := fun (i : Nat) =>
    if (i = 0 ∧ (av1 ∨ ae1)) ∨ (i = 1 ∧ (av2 ∨ ae2)) then avabAmountY y nKids else 0
  -- § 33 Abs. 6 Z 1: erhöhter PAB (married, partner's Einkünfte ≤ 2 673 €, no AVAB)
  let pabH := fun (i : Nat) =>
    c.married ∧ c.adults.length = 2 ∧ avab i = 0 ∧ (if i = 0 then e2 else e1) ≤ y.pabPartnerLimit
  -- § 33 Abs. 7: Kindermehrbetrag, to one taxpayer
  let t1a := t1s.headD 0
  let t1b := t1s[1]?.getD 0
  let p1 := ps.headD {}
  let p2 := ps[1]?.getD {}
  let kmbTo := kmbRecipient o.kmbLiteral nKids couple (avab 0 > 0) (avab 1 > 0) t1a t1b (active p1) (active p2) y
  ps.zipIdx.map fun (p, i) =>
    let fbp := if i = 0 then alloc.1 else if i = 1 then alloc.2 else 0
    let kmb := if kmbTo = some i then kmbAmount nKids (t1s[i]?.getD 0) (!o.kmbLiteral) y else 0
    let maintenance := if i == 1 then requestedMaintenanceCredit c couple else 0
    bestTax p { fbp, avab := avab i, maintenance, pabHigh := pabH i, kmb := if o.withholding then 0 else kmb, wh := o.withholding }

/-- Klimabonusgesetz §§ 2, 3 and 8: the caller attests each represented
person's 2022 residence and lawful-stay conditions, child payment recipient,
and no taxable adult inflation surcharge. Children have not turned 18 in 2022. -/
def climate2022Eligible (c : HouseholdLine) : Bool :=
  c.year == 2022 && (c.bool? "atClimate2022AllMembersEligible").getD false &&
    !c.adults.isEmpty && c.adults.all (fun a => a.age ≥ 18) &&
    c.children.all (fun ch => ch.age < 18) &&
    (TaxKernel.K.«adults».arr c.raw).toList.all (fun a => TaxKernel.K.«age».int a (-1) ≥ 18) &&
    (TaxKernel.K.«children».arr c.raw).toList.all (fun ch =>
      0 ≤ TaxKernel.K.«age».int ch (-1) && TaxKernel.K.«age».int ch (-1) < 18) -- Klimabonusgesetz §§ 3, 8

/-- Klimabonusgesetz § 3 and § 8: 2022 EUR 500 per adult and EUR 250 per
eligible under-18 child, including the untaxed inflation supplement. -/
def climate2022Benefits (c : HouseholdLine) : Int :=
  if climate2022Eligible c then 50000 * (c.adults.length : Int) + 25000 * (c.children.length : Int)
  else 25000 * ((TaxKernel.K.«adults».arr c.raw).toList.countP (adultInflationReceived2022 c) : Int) -- Klimabonusgesetz § 8 Abs. 2 Z 1: „250 Euro“.

/-- FLAG § 9a Abs. 1: the supplied amount is the legally relevant preceding-year
taxable income of the eligible parent and any partner counted by that provision. -/
def mkzPriorConfirmed (c : HouseholdLine) : Bool :=
  (c.year == 2025 || c.year == 2026) &&
    (c.bool? "atMehrkindzuschlagPriorIncomeConfirmed").getD false &&
    (c.int? "atMehrkindzuschlagPriorIncome").isSome

def mkzIncome (c : HouseholdLine) (current : Int) : Int :=
  if mkzPriorConfirmed c then 100 * ((c.int? "atMehrkindzuschlagPriorIncome").getD 0) else current

def household (c : HouseholdLine) (o : Opts) : HhResult :=
  let y := ypOf c.year
  let ps := personsOf c o
  let couple := c.adults.length = 2 ∧ (c.married ∨ (c.bool? "cohabiting").getD false)
  let kids := fbChildren c
  let nKids := kids.length
  let fbps := kids.map (fbpYear · y)
  let total := sumInts fbps
  let allocs : List (Int × Int) :=
    if ¬ couple then
      if secondAdultSoleClaimant c o couple then [(0, total)]
      else if secondAdultMaintenanceEligible c couple && o.fbp == FbpAlloc.a2 then [(0, total)]
      else if secondAdultMaintenanceEligible c couple && o.fbp == FbpAlloc.half then [(total - total / 2, total / 2)]
      else [(total, 0)]
    else if o.fbp == FbpAlloc.a1 then [(total, 0)]
    else if o.fbp == FbpAlloc.a2 then [(0, total)]
    else if o.fbp == FbpAlloc.half then [(total - total / 2, total / 2)]
    else if nKids ≤ 6 then fbpAllocations fbps else [(total - total / 2, total / 2)]
  let scored := allocs.map fun al =>
    let r := evalAlloc c o ps couple nKids al
    (sumInts (r.map (·.1.total)), al, r)
  let best := scored.foldl (fun acc x => if x.1 < acc.1 then x else acc) (scored.headD (0, (0, 0), []))
  let r := best.2.2
  let famE := sumInts (r.map fun x => x.2.1.einkommen)
  -- FLAG § 9a: use the confirmed preceding-year statutory income when supplied.
  { taxes := r.map (·.1), bases := r.map (·.2.1), regel := r.map (·.2.2), fbpAlloc := best.2.1,
    unconfirmedAvCents := sumInts ((ps.zip r).map fun (person, assessment) =>
      let assessed := assessment.2.1
      AtTax.unconfirmedEmployeeAv c.year person.age person.avAge63FullYear person.avAge63BirthdayMonth
        assessed.sv.av assessed.svSZ.av),
    benefits := familyBenefits kids o.oecd (mkzIncome c famE) y o.eurostat + climate2022Benefits c +
      sumInts ((TaxKernel.K.«adults».arr c.raw).toList.map (adultRegionalAward2024 c)) }

def toEur (cents : Int) : Int := divR .halfUp cents 100

def out (o : Opts) (c : HouseholdLine) : Out :=
  let h := household c o
  let it := sumInts (h.taxes.map (·.total))
  let ss := sumInts (h.bases.map fun b => b.sv.total + b.svSZ.total + b.kvPenL + b.kvPenSZ + b.gsvgC)
    + sumInts ((TaxKernel.K.«adults».arr c.raw).toList.filterMap fun adult => farmOverlapUv? c.year o.payments c.raw adult (ypOf c.year).hbglMonth)
  let cgtc := sumInts (h.bases.map fun b => b.assessmentIncome + b.szB)
  let cgitletc := sumInts (h.taxes.map fun t => t.t1 + t.sz)
  let un : List String :=
    ["Pendlerpauschale/Pendlereuro, Unterhaltsabsetzbetrag outside the confirmed single-child full-year scope, Kirchenbeitrag, außergewöhnliche Belastungen, investment-related Gewinnfreibetrag, Selbständigenvorsorge (BMSVG 1,53 %) not modelled",
     "pensionContributions: no deduction in Austrian law since 2021 for private pension saving (ignored)"] ++
    (match o.fbp with
      | .other s => [s!"--fbp={s} is not one of auto / a1 / a2 / half: no allocation fixed (every allocation tried)"]
      | _ => []) ++
    (if h.unconfirmedAvCents > 0 then [AtTax.avTimingNotice] else []) ++
    (if (c.bool? "atSecondAdultSoleParentClaimant").getD false &&
        !(secondAdultSoleClaimant c o (c.adults.length == 2 && (c.married || (c.bool? "cohabiting").getD false))) then
      ["EStG § 33: supplied adult-2 sole-parent claimant outside the two-adult, unpartnered, non-conflicting allocation scope is not computed"] else []) ++
    (if (c.bool? "atSecondAdultMaintenanceEligible").getD false then
      if secondAdultMaintenanceEligible c (c.adults.length == 2 && (c.married || (c.bool? "cohabiting").getD false)) then
        if (h.taxes[1]?.getD default).maintenance > 0 then [] else
          ["EStG § 33 Abs. 4 Z 3: maintenance credit outside the confirmed one-child, full-year, sufficient ordinary-tax assessment scope is not computed"]
      else ["EStG § 33 Abs. 3a Z 3: supplied adult-2 maintenance eligibility outside the two-adult, unpartnered, non-conflicting scope is not computed"]
      else []) ++
    (if c.adults.length == 2 && !(c.married || (c.bool? "cohabiting").getD false) &&
        (o.fbp == FbpAlloc.a2 || o.fbp == FbpAlloc.half) &&
        !(secondAdultSoleClaimant c o false) && !(secondAdultMaintenanceEligible c false) then
      ["EStG § 33 Abs. 3a Z 3: requested second-adult allocation needs eligibility facts and is not computed"] else []) ++
    (if c.year == 2022 && !(climate2022Eligible c) then
      if (TaxKernel.K.«adults».arr c.raw).toList.any (adultInflationReceived2022 c) then
        ["Klimabonusgesetz §§ 2, 3, 8: only the confirmed adult inflation supplement is included; the basic bonus and other unconfirmed payments are not computed"]
      else ["Klimabonusgesetz §§ 2, 3, 8: 2022 climate and inflation payments need per-person residence, eligibility and nontaxability facts and are not computed"] else []) ++
    (if c.year == 2022 && (TaxKernel.K.«adults».arr c.raw).toList.any (fun adult =>
        adult.getObjValD TaxKernel.K.«atAdultInflationSupplementReceivedIn2022».name == Lean.Json.bool true && !adultInflationReceived2022 c adult) then
      ["Klimabonusgesetz § 8: individual receipt requires a confirmed adult age and cannot be combined with the all-members declaration; no separate payment is added"] else []) ++
    (if (c.bool? "atClimate2022AllMembersEligible").getD false && !(climate2022Eligible c) then
      ["Klimabonusgesetz §§ 2, 3, 8: confirmed 2022 all-members payment is outside the supported year or adult/child age scope"] else []) ++
    (if (fbChildren c).length ≥ 3 && !(mkzPriorConfirmed c) then
      ["FLAG § 9a: preceding-year eligible-parent and qualifying-partner income is absent; current-year household income is an approximation"] else []) ++
    (if (c.bool? "atMehrkindzuschlagPriorIncomeConfirmed").getD false && !(mkzPriorConfirmed c) then
      ["FLAG § 9a: confirmed prior income is missing or outside the supported 2025/2026 years"] else []) ++
    (if o.eurostat then ["--eurostat (Eurostat earn_net ESMS 3.4): a child aged 6-11 gets the most generous Familienbeihilfe of ages 6-11 (the amount from age 10); the Schulstartgeld is the same for ages 6-15; no 2025 EStG/ASVG/AMPFG parameter changes within the year, so the start-of-year rule changes nothing in 2025" ++ (if c.year < 2025 then "; for tax years before 2025 within-year changes (e.g. the 2022 tariff of § 124b Z 390) are not re-timed to 1 January" else "")] else []) ++
    (if c.year < 2025 then
      ["tax year " ++ toString c.year ++ ": EStG, ASVG/AMPFG and FLAG amounts of that year (improve-central round 4); GSVG § 27 KV 6,8 % / PV 18,5 %, AKG § 61 Abs. 2 (at most 0,5 %), EStG § 27a Abs. 1 KESt 25 % / 27,5 % and the § 18 Abs. 1 Z 7 Spenden cap (10 %) read in the RIS versions of 2022-09-01, 2023-07-01 and 2024-07-01: the same as 2025 (round 5); the Wohnbauförderung rate is Land law (WBFG 2018 § 2 Abs. 2), taken as 0,5 % as for 2025"] ++
      (if c.year = 2022 then
       ["2022: the Teuerungsabsetzbetrag for pensioners (§ 124b Z 407 lit. b) is 0 for every statutory pensioner the contract represents: it is excluded for those who received the § 772a ASVG Einmalzahlung (monthly Gesamtpensionseinkommen up to 2 250 EUR) and ends at 25 500 EUR of annual laufende Pensionseinkünfte (12 x 2 250 = 27 000 is above it); Klimabonus and other transfers outside EStG/FLAG not in the contract"] else [])
     else [])
  Out.make c "AT" "EUR" (toEur it) (employeeSocial := toEur ss) (benefits := toEur h.benefits)
    (detail := [Out.d "CGTC" (toEur cgtc), Out.d "CGITLETC" (toEur cgitletc),
      Out.d "taxCents" it, Out.d "socialCents" ss, Out.d "benefitsCents" h.benefits,
      Out.d "taxableIncome" (toEur (sumInts (h.bases.map (·.assessmentIncome)))),
      Out.d "tariffTax" (toEur (sumInts (h.taxes.map (·.t1)))),
      Out.d "sonstigeBezuegeTax" (toEur (sumInts (h.taxes.map (·.sz)))),
      Out.d "familienbonusUsed" (toEur (sumInts (h.taxes.map (·.fbpUsed)))),
      Out.d "fbpOnAdult1" (toEur h.fbpAlloc.1), Out.d "fbpOnAdult2" (toEur h.fbpAlloc.2),
      Out.d "verkehrsabsetzbetrag" (toEur (sumInts (h.taxes.map (·.vabC)))),
      Out.d "pensionistenabsetzbetrag" (toEur (sumInts (h.taxes.map (·.pabC)))),
      Out.d "teuerungsabsetzbetrag" (toEur (sumInts (h.taxes.map (·.tab)))),
      Out.d "alleinverdienerErzieher" (toEur (sumInts (h.taxes.map (·.avab)))),
      Out.d "unterhaltsabsetzbetrag" (toEur (sumInts (h.taxes.map (·.maintenance)))),
      Out.d "kindermehrbetrag" (toEur (sumInts (h.taxes.map (·.kmb)))),
      Out.d "kest" (toEur (sumInts (h.taxes.map (·.kest)))),
      Out.d "t1Adult1" (toEur ((h.taxes.headD default).t1)),
      Out.d "taxAdult1" (toEur ((h.taxes.headD default).total)),
      Out.d "taxAdult2" (toEur ((h.taxes[1]?.getD default).total)),
      Out.dBool "regelbesteuerung" (h.regel.any id)] ++
      (if h.unconfirmedAvCents > 0 then [Out.d "unconfirmedEmployeeAvCents" h.unconfirmedAvCents] else []))
    (unsupported := un)

def country : Country :=
  { code := "AT", name := "Austria (federal; no local income tax)", currency := "EUR", year := "2025",
    compute := out {}, computeWith := fun args => out (parseOpts args) }

end AtTax
