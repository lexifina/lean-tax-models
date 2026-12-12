import TaxKernel.Global2
import DeTax.CapitalProof
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Capital-income assessment application

EStG §32d(6), current official 2026 page (consolidation 15 October 2026):
"Auf Antrag des Steuerpflichtigen ... wenn dies zu einer niedrigeren
Einkommensteuer einschließlich Zuschlagsteuern führt (Günstigerprüfung)."
"Der Antrag kann ... nur einheitlich für sämtliche Kapitalerträge gestellt
werden." Joint assessment includes both spouses' capital income.
https://www.gesetze-im-internet.de/estg/__32d.html
Official ELSTER instructions for the 2025 income-tax return, Anlage KAP:
"Wenn Sie die Günstigerprüfung beantragen möchten, haken Sie bitte das Feld
in der Zeile 4 an." "Für die Günstigerprüfung müssen Sie sämtliche
Kapitalerträge angeben." The 2025 archive copy with mismatched index hash
is excluded as year evidence. Held URLs/version dates/hashes/conditions:
owner CAPITAL_ELECTION26_LAW_READY.json.
Official annual ELSTER instructions for 2022, 2023 and 2024, Anlage KAP
Zeile 4, contain the same application and all-income requirements quoted
above. URLs: https://www.elster.de/eportal/helpGlobal?themaGlobal=help_est_ufa_10_2022
https://www.elster.de/eportal/helpGlobal?themaGlobal=help_est_ufa_10_2023
https://www.elster.de/eportal/helpGlobal?themaGlobal=help_est_ufa_10_2024
Owner ELECTION_HISTORY27_LAW_READY.json records each annual body hash.

The native and legacy 2022–2026 default uses the ordinary existing assessment. --32d6
states an application for all capital income in the assessment; the existing
lower-tax comparison remains unchanged. --no-32d6 and the existing GETTSIM
compatibility setting retain precedence. No figure or calculation for years outside 2022–2026 changes.
Every family receives the same setting as the full PIT, including families
that capture an earlier model for assessment increments.
-/
namespace DeGlobal.CapitalElection
open TaxKernel TaxKernel.Global

def argsFor (year : Nat) (args : List String) : List String :=
  if (year < 2022 || year > 2026) || args.contains "--32d6" ||
      args.contains "--no-32d6" || args.contains "--gettsim-compat" then args
  else args ++ ["--no-32d6"]

def family (f : Family) : Family :=
  { f with run := fun args g prev => f.run (argsFor g.year args) g prev }

/-- SGB V §10(1): "der Ehegatte, der Lebenspartner und die Kinder von Mitgliedern";
GKV Selbstzahler §§2(1),3(3), version 1 January 2025: "Für versicherte
Familienangehörige (§10 SGB V) werden Beiträge nicht erhoben". Income alone
cannot establish membership. The existing confirmed voluntary inputs retain
§240(4)'s minimum base; unconfirmed coverage is not a statutory zero. -/
def membershipUnsupported (g : CanonGlobal) : List String :=
  let h := g.household.raw
  let adults := (TaxKernel.K.«adults».arr h).toList
  if g.entity != .company && (g.year == 2025 || g.year == 2026) && adults.any (fun a =>
        TaxKernel.K.«selfEmployment».int a > 0 &&
        TaxKernel.K.«wages».int a == 0 && TaxKernel.K.«pension».int a == 0 &&
        a.getObjValD TaxKernel.K.«voluntaryGkvNoSickPay».name != Lean.Json.bool true) then
    ["Health and care insurance not determined: business income alone does not establish family insurance or voluntary membership; confirmed coverage and fund rate are required"]
  else []

/-- SGB V §5(5): income equality is not a principal-occupation test. -/
def principalUnsupported (g : CanonGlobal) : List String :=
  if g.entity != .company && (g.year == 2025 || g.year == 2026) &&
      (TaxKernel.K.«adults».arr g.household.raw).toList.any (fun a =>
        TaxKernel.K.«wages».int a > 0 && TaxKernel.K.«selfEmployment».int a > 0 &&
        (match a.getObjVal? TaxKernel.K.«voluntaryGkvMainSelfEmployment».name with
         | .ok (.bool _) => false | _ => true)) then
    ["Principal self-employment status not determined from relative income; supply confirmed voluntaryGkvMainSelfEmployment status"]
  else []

/-- Selbstzahler §5(2) S.4: do not present an unassessed contribution as a statutory zero. -/
def capitalProofUnsupported (g : CanonGlobal) : List String :=
  let home := g.household.raw
  let capital := TaxKernel.K.«interest».int home + TaxKernel.K.«dividends».int home + TaxKernel.K.«capitalGains».int home
  -- SGB V §240(4), Selbstzahler §§2,3,5: missing assessment facts are not a contribution exemption.
  if g.entity == .household && (g.year == 2025 || g.year == 2026) && TaxKernel.K.«rentalIncome».int home > 0 &&
      (TaxKernel.K.«adults».arr home).size == 1 && (TaxKernel.K.«adults».arr home).any (fun person =>
        person.getObjValD TaxKernel.K.«voluntaryGkvNoSickPay».name == Lean.Json.bool true &&
        (person.getObjValD TaxKernel.K.«voluntaryGkvAssessedIncomeComplete».name != Lean.Json.bool true ||
         person.getObjValD TaxKernel.K.«voluntaryGkvEvenMonthlyIncome».name != Lean.Json.bool true ||
         person.getObjValD TaxKernel.K.«voluntaryGkvFundSupplementKnown».name != Lean.Json.bool true ||
         TaxKernel.K.«voluntaryGkvHealthBp».int person ≤ TaxKernel.K.«voluntaryGkvFundSupplementBp».int person)) then
    ["Voluntary health and care contributions on rental income undetermined, not zero: the continuing member's minimum applies; supply the assessed income, applicable months and actual fund rate"]
  else if g.entity == .household && (g.year == 2025 || g.year == 2026) && TaxKernel.K.«rentalIncome».int home == 0 &&
      (TaxKernel.K.«adults».arr home).size == 1 && (TaxKernel.K.«adults».arr home).any (fun person =>
        let verified := GermanCapitalProof.amount person
        let full := person.getObjValD TaxKernel.K.«voluntaryGkvCapitalProofFullYear».name == Lean.Json.bool true
        let net := max 0 (capital - max 51 (TaxKernel.K.«voluntaryGkvCapitalExpenses».int person))
        (capital > 0 || verified.isSome || full) && TaxKernel.K.«selfEmployment».int person == 0 &&
        TaxKernel.K.«pension».int person == 0 && person.getObjValD TaxKernel.K.«voluntaryGkvNoSickPay».name == Lean.Json.bool true &&
        (GermanCapitalProof.assessed net (capital > 0)
          (person.getObjValD TaxKernel.K.«voluntaryGkvPriorCapitalEqualsCurrent».name == Lean.Json.bool true) full verified).isNone) then
    ["Voluntary health and care contributions undetermined, not zero: standalone capital requires the last verified annual assessment and its period of application; the statutory minimum applies to continuing membership"]
  else []

def wrap (m : GlobalModel) : GlobalModel :=
  { m with pit := fun args c => m.pit (argsFor c.year args) c, families := m.families.map family, unsupported := fun args g => m.unsupported (argsFor g.year args) g ++ membershipUnsupported g ++ principalUnsupported g ++ capitalProofUnsupported g }

def dated (d : DatedModel) : DatedModel :=
  { base := wrap d.base, years := d.years.map wrap }

end DeGlobal.CapitalElection
