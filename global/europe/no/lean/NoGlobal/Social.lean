import NoGlobal.Pit
import NoGlobal.InboundPosting
import NoGlobal.RepresentativeExpenses
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# NO 2025: employer social contributions (2200) and payroll taxes (3000)

Source: the dated statute quotes carried by the 1.x model's parameters (`lean/NOTax/Params.lean`, vendored, sha256 in VENDORED.sha256).
* NOTax.Params `agaRate`: "TA 2025 § 3: \"Sone I: 14,1 pst.\" (arbeidsgiveravgift, Oslo)"
-/

namespace NoGlobal.Social
open TaxKernel TaxKernel.Global

def c0 : Contribution := { name := "Arbeidsgiveravgift (sone I)", sched := Schedule.flat 1410, ceiling := -1 }

-- provenance: property (well-formedness of the parameter record)
theorem c0_valid : TaxKernel.Contribution.wf c0 = true := by decide

def contribs : List (Contribution × Oecd × String) :=
  [(c0, .sscEmployer, "Stortingets vedtak om arbeidsgiveravgift 2025 § 3: Sone I 14,1 pst.")]

/-- The input declares the effective zone for ordinary reportable wages, after applying
the location and employer eligibility conditions. The 2025 and 2026 decisions each say
in § 3 (1): «Sone I: 14,1 pst.», «Sone II: 10,6 pst.», «Sone III: 6,4 pst.»,
«Sone IV: 5,1 pst.», «Sone IVa: 7,9 pst.», «Sone V: 0 pst.»
Zone Ia uses a separate declared aid amount; other special regimes are outside this input. -/
private def declaredEmployerZone (g : CanonGlobal) : Option (String × Int) := do
  if g.year != 2025 && g.year != 2026 then none else
  let zone ← (g.raw.getObjValAs? String "noOrdinaryEmployerZone").toOption
  let rateBp ← match zone with
    | "I" => some 1410
    | "II" => some 1060
    | "III" => some 640
    | "IV" => some 510
    | "IVa" => some 790
    | "V" => some 0
    | _ => none
  some (zone, rateBp)

private def employerDecision (year : Int) : String :=
  if year == 2025 then "Stortingets vedtak 13. desember 2024 nr. 117" else "FOR-2025-12-18-2748"

private def contribsFor (g : CanonGlobal) : List (Contribution × Oecd × String) :=
  match declaredEmployerZone g with
  | none => contribs
  | some (zone, rateBp) =>
    [({ c0 with name := s!"Arbeidsgiveravgift (sone {zone})", sched := Schedule.flat rateBp },
      .sscEmployer, s!"Folketrygdloven § 23-2; {employerDecision g.year} §§ 1–3 (ordinær sats, sone {zone})")]

/-- Both years' § 4(5): «ikke overstige 850 000 kroner». The declared amount has
already been limited for all other aid, group and eligibility conditions. Zero
declares that no reduction is available; neither eligibility nor the aid history is inferred. -/
private def zoneIaAid (g : CanonGlobal) : Option Int := do
  if g.year != 2025 && g.year != 2026 then none else
  let zone ← (g.raw.getObjValAs? String "noOrdinaryEmployerZone").toOption
  if zone != "Ia" then none else
  let remaining ← (g.raw.getObjValAs? Int "noZoneIaRemainingAid").toOption
  if remaining < 0 || remaining > 850000 then none else some remaining

def hasDeclaredEmployerScope (g : CanonGlobal) : Bool :=
  (declaredEmployerZone g).isSome || (zoneIaAid g).isSome

private def baseStatute (hasPension hasRefund : Bool) : String :=
  (if hasPension then "Folketrygdloven § 23-2 fjerde ledd; " else "") ++
  (if hasRefund then "Folketrygdloven § 23-2 femte ledd; " else "")

/-- Section 23-2 fifth paragraph: «så langt arbeidsgiveren får lønnen eller
feriepengene refundert». The input declares just the qualifying refund under
§ 8-20 third paragraph, § 8-21 third paragraph or § 22-3 included in these wages. -/
private def qualifyingPayRefund (year : Nat) (adult : Lean.Json) (wages : Int) : Int :=
  if year != 2025 && year != 2026 then 0 else
  let refund := TaxKernel.K.«noEmployerQualifyingPayRefund».int adult
  if refund < 0 || refund > wages then 0 else refund

private def privateChildcarePay (year : Nat) (adult : Lean.Json) (wages : Int) : Int :=
  if year != 2025 && year != 2026 then 0 else
  let pay := TaxKernel.K.«noPrivateChildcarePay».int adult
  let age := (adult.getObjValAs? Int "noPrivateChildcareChildAgeAtYearEnd").toOption.getD (-1)
  let specialCare := (adult.getObjValAs? Bool "noPrivateChildcareSpecialCare").toOption.getD false
  if 0 < pay && pay <= wages && qualifyingPayRefund year adult wages == 0 &&
      (decide (0 <= age && age < 12) || specialCare) then pay else 0

/-- Folketrygdloven § 23-2 seventh paragraph, both years: «slik lønn fra
husholdningen ikke overstiger 60.000 kroner i inntektsåret». This input asserts
that the cash wages are for qualifying non-deductible work in a private home
or holiday home outside the worker's business, and gives the payer household's
total such pay across all workers. Above the limit the ordinary base applies. -/
private def privateHomePayExempt (g : CanonGlobal) (adults : Array Lean.Json) : Bool :=
  if g.year != 2025 && g.year != 2026 then false else
  match (g.raw.getObjValAs? Int "noPrivateHomeEmployerAnnualPay").toOption with
  | none => false
  | some annual =>
    let represented := (g.household.adults.zipIdx.map fun (adult, idx) =>
      let wages := pos adult.wages
      wages - privateChildcarePay g.year (adults[idx]?.getD Lean.Json.null) wages).foldl (· + ·) 0
    0 < annual && represented <= annual && annual <= 60000

private def charitableEmployeeAnnualPay (adult : Lean.Json) : Int :=
  TaxKernel.K.«noCharitableEmployeeAnnualPay».int adult

private def charitableEmployerEligible (g : CanonGlobal) (adults : Array Lean.Json) : Bool :=
  if (g.year != 2025 && g.year != 2026) ||
      (g.raw.getObjValAs? Int "noPrivateHomeEmployerAnnualPay").toOption.isSome then false else
  let annual := TaxKernel.K.«noCharitableEmployerAnnualPayroll».int g.raw
  let represented := (g.household.adults.zipIdx.map fun (adult, idx) =>
    max (pos adult.wages) (charitableEmployeeAnnualPay (adults[idx]?.getD Lean.Json.null))).foldl (· + ·) 0
  0 < annual && represented <= annual && annual <= 800000

private def nonmemberForeignWagesExempt (year : Nat) (adult : Lean.Json) : Bool :=
  (year == 2025 || year == 2026) && (adult.getObjValAs? Bool "noNonmemberForeignWork").toOption.getD false

private def qualifyingPostingWagesExempt (year : Nat) (adult : Lean.Json) : Bool :=
  (year == 2025 || year == 2026) &&
    decide (2 <= (adult.getObjValAs? Int "noQualifiedForeignPostingYears").toOption.getD 0)

def inboundPostingApplies (year : Nat) (adult : Lean.Json) : Bool :=
  InboundPosting.applies year adult

private def inboundPostingStatute (year : Nat) : String :=
  if year == 2025 then "FOR-2024-12-20-3471 §§ 1, 3" else "FOR-2025-12-19-2786 §§ 1, 3"

/-- Both years' § 3(1): «Sone Ia: 14,1 pst., men likevel 10,6 pst. så lenge
differansen … ikke overstiger grensene». On a single employer's declared base,
subtract the rate difference up to the aid left, then round once to whole NOK. -/
private def zoneIaCharge (year base remaining : Int) (hasPension hasRefund : Bool := false) : Charge :=
  charge .sscEmployer "Arbeidsgiveravgift (sone Ia)" base id
    (fun amount => divR .down (1410 * amount - min (350 * amount) (10000 * remaining)) 10000)
    (event := "payroll") (level := .social) (bearer := .employer)
    (statute := baseStatute hasPension hasRefund ++ s!"Folketrygdloven § 23-2; {employerDecision year} §§ 3(1), 4(4)–(5) (sone Ia)")

private def verifiedFishingCrewHire (year : Nat) (raw : Lean.Json) (payroll : Int) : Int :=
  if year != 2025 && year != 2026 then 0 else
  let hire := TaxKernel.K.«noFishingCrewHire».int raw
  if 0 < hire && hire ≤ payroll then hire else 0

private def fishingCrewStatute (year : Nat) (excluded : Bool) : String :=
  if !excluded then "" else
  if year == 2025 then "Folketrygdloven § 23-5; Stortingsvedtak 13. desember 2024 nr. 120 VI bokstav b; "
  else "Folketrygdloven § 23-5; FOR-2025-12-18-2751 bokstav b; "

/-- Treatment of a reported employer pension contribution exceeding the statutory
ceiling under Tjenestepensjonsloven §§ 4-3 (1), 4-5 (1) and 4-7 (1):
* `none`: within ceiling or statutory scope not verified;
* `unresolved`: exceeds the 7 % ceiling (or zero-salary ceiling) and disposition is not established;
* `paidOrAvailable`: excess paid or made available to the employee (skatteloven §§ 5-10 a, 14-3 (1); folketrygdloven § 23-2 (1));
* `rejectedOrReturned`: excess rejected or returned to the employer (not pensionable deposit or wages). -/
inductive EmployerPensionExcessOutcome where
  | none
  | unresolved
  | paidOrAvailable
  | rejectedOrReturned
  deriving BEq, DecidableEq

structure EmployerPensionAssessment where
  reported : Int
  qualifying : Int
  excess : Int
  wages : Int
  verified : Bool
  exceeds : Bool
  outcome : EmployerPensionExcessOutcome

/-- Tjenestepensjonsloven §§ 4-3 (1), 4-5 (1), 4-7 (1):
«Foretakets innskudd etter § 4-5 første ledd kan i pensjonsplanen ikke settes høyere
enn 7 prosent av medlemmets samlede lønn inntil 12 G i det enkelte år.»
Uses the annual basic amount (G) floor: 124,028 NOK (2025) and 130,160 NOK (2026)
for the ordinary band up to 7.1 G. -/
def assessEmployerPension (year : Nat) (adult : Lean.Json) : Option EmployerPensionAssessment := do
  let contribution ← (adult.getObjValAs? Int "employerPensionContribution").toOption
  if contribution <= 0 then none else
    let minimumG : Int := if year == 2025 then 124028 else if year == 2026 then 130160 else 0
    let wages := TaxKernel.K.«wages».int adult
    let hasIntWages := (adult.getObjValAs? Int "wages").toOption == some wages
    let flagBool (k : String) : Bool := (adult.getObjValAs? Bool k).toOption.getD false
    let verifiedOrdinary := flagBool "noVerifiedOrdinaryCurrentHybridSaving" && hasIntWages
    let treatment := match adult.getObjValAs? String "noEmployerPensionExcessTreatment" with
      | .ok t => t
      | _ => ""
    let outcomeOf (exceeds : Bool) : EmployerPensionExcessOutcome :=
      if !exceeds then .none
      else if treatment == "paidOrAvailable" then .paidOrAvailable
      else if treatment == "rejectedOrReturned" then .rejectedOrReturned
      else .unresolved
    -- model review, 2 Dec 2026 (key request NO employerPensionScheme): the scheme and the member's pensionable salary stated.
    -- Tjenestepensjonsloven § 4-7 (1) (hybrid) and forskrift til innskuddspensjonsloven § 3-2 (2) (innskudd; lovens
    -- § 5-4, § 5-5 (1) «Det skal ses bort fra lønn over 12 G»): at most 7 prosent of pay up to 12 G plus 18,1 prosent
    -- of pay between 7,1 G and 12 G. G is «det til enhver tid gjeldende grunnbeløpet» (§ 1-2): the amount from 1 May
    -- of the year is used (2025: 130 160; 2026: 136 549, nav.no/grunnbelopet), the higher of the year's two, so the
    -- excess is never overstated. What exceeds the ceiling is not a pension deposit; its treatment follows
    -- `noEmployerPensionExcessTreatment` as below (paidOrAvailable: pay, skatteloven § 5-10 a).
    let scheme := match adult.getObjValAs? String "employerPensionScheme" with
      | .ok t => t
      | _ => ""
    let mayG : Int := if year == 2025 then 130160 else if year == 2026 then 136549 else 0
    if (scheme == "hybrid" || scheme == "innskudd") && mayG > 0 then
      let salary := match (adult.getObjValAs? Int "pensionableSalary").toOption with
        | some s => s
        | none => wages
      let capped := min (max salary 0) (12 * mayG)
      let cap := (70 * capped + 181 * max (capped - (71 * mayG) / 10) 0) / 1000
      let exceeds := decide (contribution > cap)
      let qualifying := if exceeds then cap else contribution
      let excess := if exceeds then contribution - cap else 0
      some { reported := contribution, qualifying, excess, wages, verified := true, exceeds, outcome := outcomeOf exceeds }
    else
    if wages == 0 then
      let verified := verifiedOrdinary || flagBool "noVerifiedCurrentHybridSavingWithoutPensionableSalary"
      let exceeds := verified
      let qualifying := if verified then 0 else contribution
      let excess := if verified then contribution else 0
      some { reported := contribution, qualifying, excess, wages, verified, exceeds, outcome := outcomeOf exceeds }
    else if verifiedOrdinary && minimumG > 0 && wages > 0 && 10 * wages <= 71 * minimumG then
      let exceeds := 100 * contribution > 7 * wages
      let cap := (7 * wages) / 100
      let qualifying := if exceeds then cap else contribution
      let excess := if exceeds then contribution - cap else 0
      some { reported := contribution, qualifying, excess, wages, verified := true, exceeds, outcome := outcomeOf exceeds }
    else none

/-- Section 23-2 fourth paragraph: «Det skal betales arbeidsgiveravgift av
arbeidsgiveres … tilskott til livrente- og pensjonsordninger». A declared
ordinary zone applies to both wages and the employer's separately given
reportable pension contribution; neither is allocated to a second employer.
When a verified ordinary hybrid pension contribution exceeds the statutory ceiling
under Tjenestepensjonsloven § 4-7 (1):
* if disposition is unresolved, employer contribution for that adult is withheld as unresolved;
* if the excess is paid or made available to the employee, the excess is included in
  reportable wages under folketrygdloven § 23-2 (1) and only the qualifying deposit
  remains under § 23-2 (4);
* if rejected or returned, only the qualifying deposit remains under § 23-2 (4). -/
def householdCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  let declared := hasDeclaredEmployerScope g
  let adults := TaxKernel.K.«adults».arr g.household.raw
  let homePayExempt := privateHomePayExempt g adults
  let charitableEmployer := charitableEmployerEligible g adults
  let entries := g.household.adults.zipIdx.map fun (adult, idx) =>
    let rawAdult := adults[idx]?.getD Lean.Json.null
    let inbound := inboundPostingApplies g.year rawAdult
    let ep := assessEmployerPension g.year rawAdult
    let unresolvedEp := match ep with | some a => a.outcome == EmployerPensionExcessOutcome.unresolved | none => false
    let excessWages := match ep with
      | some a => if a.outcome == EmployerPensionExcessOutcome.paidOrAvailable then a.excess else 0
      | none => 0
    let wages := pos (RepresentativeExpenses.netOfVerifiedRefund g.year adult.wages rawAdult) + excessWages
    let refund := qualifyingPayRefund g.year rawAdult wages
    let childcare := privateChildcarePay g.year rawAdult wages
    let pension := if declared || inbound then
      match ep with
      | some a => if a.outcome == EmployerPensionExcessOutcome.unresolved then 0 else pos a.qualifying
      | none => pos (TaxKernel.K.«employerPensionContribution».int rawAdult)
      else 0
    let annual := charitableEmployeeAnnualPay rawAdult
    let cashExempt : Bool := homePayExempt || nonmemberForeignWagesExempt g.year rawAdult ||
      qualifyingPostingWagesExempt g.year rawAdult ||
      (charitableEmployer && decide (0 < annual && wages <= annual && annual <= 80000))
    let cashBeforeHire := if cashExempt then 0 else wages - refund - childcare
    let crewHire := if inbound then 0 else verifiedFishingCrewHire g.year rawAdult cashBeforeHire
    let totalBase := if unresolvedEp then 0 else cashBeforeHire - crewHire + pension
    (totalBase, idx, decide (!unresolvedEp && pension > 0), decide (!unresolvedEp && refund > 0 && !cashExempt),
      inbound, decide (!unresolvedEp && crewHire > 0))
  let (inbound, ordinary) := entries.partition fun (_, _, _, _, applies, _) => applies
  let inboundCharges := (inbound.filter fun (base, _, _, _, _, _) => base > 0).map fun (base, idx, pension, refund, _, _) =>
    charge .sscEmployer "Arbeidsgiveravgift (særskilt sats)" base id (fun amount => divR .down (700 * amount) BP)
      (event := s!"adult {idx + 1}") (level := .social) (bearer := .employer)
      (statute := baseStatute pension refund ++ inboundPostingStatute g.year)
  let bases := ordinary.map fun (base, idx, pension, refund, _, crew) => (base, idx, pension, refund, crew)
  let ordinaryCharges :=
    if let some remaining := zoneIaAid g then
      let base := (bases.map fun (base, _, _, _, _) => base).foldl (· + ·) 0
      if base > 0 then
        let assessed := zoneIaCharge g.year base remaining (bases.any fun (_, _, pension, _, _) => pension)
          (bases.any fun (_, _, _, refund, _) => refund)
        [{ assessed with statute := fishingCrewStatute g.year (bases.any fun (_, _, _, _, crew) => crew) ++ assessed.statute }]
      else []
    else
      (bases.filter fun (base, _, _, _, _) => base > 0).flatMap fun (base, idx, pension, refund, crew) =>
        (contribsFor g).map fun (contrib, heading, statute) =>
          charge heading contrib.name base id contrib.amount (event := s!"adult {idx + 1}") (level := .social)
            (bearer := .employer) (statute := fishingCrewStatute g.year crew ++ baseStatute pension refund ++ statute)
  inboundCharges ++ ordinaryCharges

/-- Charge an explicitly scoped company's reportable payroll at its declared flat rate.
Preserve the previous per-employee approximation when no supported zone is declared. -/
def companyCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let verifiedHire := verifiedFishingCrewHire g.year (g.raw.getObjValD TaxKernel.K.«company».name) g.company.payroll
  let ordinaryPayroll := g.company.payroll - verifiedHire
  if ordinaryPayroll ≤ 0 then [] else
  let fishingStatute := fishingCrewStatute g.year (0 < verifiedHire)
  if let some remaining := zoneIaAid g then
    let assessed := zoneIaCharge g.year ordinaryPayroll remaining
    [{ assessed with statute := fishingStatute ++ assessed.statute }]
  else
  let n : Int := max 1 (g.company.employees : Int)
  let avg := ordinaryPayroll / n
  let declared := (declaredEmployerZone g).isSome || 0 < verifiedHire
  (contribsFor g).map fun (c, o, st) =>
    charge o c.name ordinaryPayroll id (fun x => if declared then c.amount x else n * c.amount avg)
      (event := "payroll") (level := .social) (statute := fishingStatute ++ st)

/-- Folketrygdloven23-2a, introduced2016 and unchanged in the official
consolidation read26November2026, imports reportable remuneration and the
applicable23-2base rules, including employer pension contributions.
https://lovdata.no/dokument/NL/lov/1997-02-28-19/§23-2a
2025decree FOR2024-12-13-3205 §§1-3: sectionK financial activity;
exempt below30% financial payroll, or above70% VAT-liable financial payroll
within financial payroll; otherwise5% on the employer's entire liable base.
https://lovdata.no/dokument/STV/forskrift/2024-12-13-3205
Shares below are declared for the elected statutory reference period under
§2(2)/(3), not inferred from current annual wages. Absent/zero financial share
is no declared financial activity. Excluded payroll is the clearly separated
non-economic portion under§2(4), with applicable23-2exemptions already removed.
Additional base is reportable non-wage remuneration/pension contributions.
All household wages are attributed to one employer with the declared profile. -/
private def financialPayrollBase (year : Int) (g : CanonGlobal) : Int :=
  if g.year != year then 0 else
  let share := (g.raw.getObjValAs? Int "noFinancialPayrollShareBp").toOption.getD 0
  let vatShare := (g.raw.getObjValAs? Int "noFinancialVatPayrollShareBp").toOption.getD
    (if year == 2025 then 0 else -1)
  if share < 3000 || share > 10000 || vatShare < 0 || vatShare > 7000 then 0 else
  let wages := if g.entity == .company then pos g.company.payroll else
    let adults := TaxKernel.K.«adults».arr g.household.raw
    (g.household.adults.zipIdx.map fun (adult, idx) =>
      pos (RepresentativeExpenses.netOfVerifiedRefund g.year adult.wages (adults[idx]?.getD Lean.Json.null))).foldl (· + ·) 0
  let additional := pos ((g.raw.getObjValAs? Int "noFinancialAdditionalBase").toOption.getD 0)
  let excluded := pos ((g.raw.getObjValAs? Int "noFinancialExcludedPayroll").toOption.getD 0)
  pos (wages + additional - excluded)

def hasVerifiedFinancialPayrollLiability (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) &&
    (g.raw.getObjValAs? Int "noFinancialVatPayrollShareBp").toOption.isSome &&
    0 < financialPayrollBase g.year g

def financialCharges (year rateBp : Int) (statute : String) (g : CanonGlobal) : List Charge :=
  let base := financialPayrollBase year g
  if base <= 0 then [] else
  [charge .payroll "Finansskatt på lønn" base id
    (fun amount => divR .down (rateBp * amount) BP) (event := "payroll")
    (bearer := if g.entity == .company then .entity else .employer)
    (statute := statute)]

def financialFamily (year rateBp : Int) (statute : String) : Family :=
  { name := "3000 Finansskatt på lønn", covers := [.payroll],
    run := fun _ g _ => financialCharges year rateBp statute g }

def financialFamily2025 : Family :=
  financialFamily 2025 500
    "Folketrygdloven23-2a; FOR2024-12-13-3205§§1-3:5%; sectionK share>=30%, VAT-financial share<=70%; declared separated non-economic base"

def financialFamily2026 : Family :=
  financialFamily 2026 500
    "Folketrygdloven § 23-2 a; FOR-2025-12-18-2749 §§ 1–3, § 1 amended by FOR-2026-06-19-1245 from 19 June 2026: 5%; declared financial share ≥30%, VAT-liable financial share ≤70%"

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "2200/3000 employer contributions", covers := [.sscEmployer],
     run := fun args g prev =>
       householdCharges g ++ companyCharges g }, financialFamily2025]

def absent : List Absent :=
  []

def notes : List String := ["NO 2200/3000: Stortingsvedtak 2025 (via the 1.x model)"]

/- Annual AGA decision scope. For income year 2025, Storting decision no. 117 (official record 40033948, 2024-12-13; https://data.stortinget.no/eksport/stortingsvedtak?sesjonid=2024-2025; held record SHA-256 864451708668a505fdc7a45827f71000fed8f396039684215404db72c39f5d85) states in § 3 (1): “Satsene for arbeidsgiveravgift for inntektsåret 2025 er”, including “Sone I: 14,1 pst.” Its § 3 has no separate employee-benefit threshold charge at 5% of excess. Section 4 (4) applies “så lenge differansen mellom den avgift som ville følge av satsen i lokaliseringssonen, og satsen i sone I ikke overstiger 850 000 kroner for arbeidsgiveren i 2025”; § 4 (5) limits “den samlede fordelen av bagatellmessig støtte i form av redusert avgift og annen bagatellmessig støtte til arbeidsgiveren” so it shall “ikke overstige 850 000 kroner i 2025”. These limits concern zone-rate aid and de minimis aid, not employee remuneration. Compare the 2024 income-year decision no. 168 (record 40032732, 2023-12-14; https://data.stortinget.no/eksport/stortingsvedtak?sesjonid=2023-2024; held record SHA-256 d074c89d00495e11bac02804f3ad99a9013170a3c9d9c6b1513643b6d2458c3f): § 3 (5) said “Når arbeidstaker fra samme arbeidsgiver mottar ytelser på mer enn 850 000 kroner, skal det i tillegg til satsene nevnt over regnes en ekstra avgift etter en sats på 5 pst. av det overskytende.” For 2026, Stortingets vedtak FOR-2025-12-18-2748 applies to income year 2026. Section 1 (1) says “Arbeidsgiveravgift beregnes som hovedregel etter satsen som gjelder i den sonen hvor arbeidsgiver anses å drive virksomhet.” Section 3 (1) gives the 2026 zone schedule; the complete annual decision has no separate 5% wage-threshold clause. Official Lovdata https://lovdata.no/dokument/STV/forskrift/2025-12-18-2748, captured 2026-11-26, SHA-256 408e71ffc9e3adb9b1615cb1e6f8e36d63999e1a67a8a200bf34d0488751e75d. Zone I/Oslo remains the model default; employer locality and the statutory underunit/mobile-work and special-activity conditions are not household inputs. -/
set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if (zoneIaAid g).isSome then
    ["Zone Ia uses one employer's reportable payroll and declared noZoneIaRemainingAid in NOK, after location, activity, other aid and the applicable entity or group limits. Special activities and periodic rounding are not inferred."]
  else if (declaredEmployerZone g).isSome then
    ["The declared ordinary employer zone must apply to all reportable wages supplied. Location, allocation across zones or employers, special activity and aid conditions, and periodic rounding are not inferred."]
  else
    (if (g.raw.getObjVal? TaxKernel.K.«noOrdinaryEmployerZone».name).toOption.isSome then
      ["The declared employer zone or year is not supported; the existing Zone I assumption is used."] else [])
    ++ (if g.entity == .household then ["zone I (Oslo) taken; other zones lower"] else [])
    ++ (if g.entity == .company && g.company.payroll > 0 then ["company payroll spread evenly over its employees (per-employee ceilings applied to the average wage)"] else []))
  ++ (if g.year == 2025 then ["Financial payroll5% uses declared noFinancialPayrollShareBp (sectionK/total wages) and noFinancialVatPayrollShareBp (VAT-liable financial/all financial wages). Ratios refer to the elected prior-year/January/first-full-month period under2025decree2, not current annual wages. Defaults represent no declared financial activity. noFinancialAdditionalBase supplies positive reportable base beyond wages; noFinancialExcludedPayroll supplies the legally excluded amount, including clearly separated non-economic payroll. Ordinary insured employment only; special23-2exemptions need final base facts. Household wages share one employer/profile. Whole-NOK annual down-rounding is an interface approximation. Financial-sector25%CIT remains outside this payroll family."] else [])
  ++ (if g.year == 2026 && 0 < (g.raw.getObjValAs? Int "noFinancialPayrollShareBp").toOption.getD 0 then
    ["Financial payroll requires both declared statutory shares for the employer's § 2 reference period (preceding year, January 2026 or the first full reportable month). Classify the activity under section K before 19 June 2026 and section L from that date; the model does not classify or split activities by date. noFinancialAdditionalBase and noFinancialExcludedPayroll declare the reportable addition and lawful exclusions, including separately accounted non-economic payroll. Household wages use one employer profile; whole-NOK annual down-rounding is approximate."] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard c0.amount 50000 == 7050
#guard c0.amount 200000 == 28200

end NoGlobal.Social
