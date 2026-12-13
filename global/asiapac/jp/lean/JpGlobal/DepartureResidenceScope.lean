import JpGlobal.DepartureTaxPrecision
import TaxKernel.Global.LineGuard
import TaxKernel.Keys
import TaxKernel.KeyRead
import JpGlobal.FamilyIds
import JpGlobal.ChargeIds

/-!
Japan, national income tax: verified prescribed residence disqualification.
Income Tax Act60-2(5): 「当該国外転出をする日前十年以内に国内に住所若しくは
居所を有していた期間として政令で定める期間の合計が五年以下である居住者
については、適用しない」. This paragraph is identical across all19catalogued
2025/2026revisions; official originals, URLs, dates and hashes are recorded in
cover/SG1/JP_departure_act_scope_20261127_1900/ARTICLE60_2_5_SOURCES.json.
https://laws.e-gov.go.jp/law/340AC0000000033
Enforcement Order170(3): 「別表第一…の上欄の在留資格をもつて在留していた
期間を除く」; prescribed previous deferral periods can also count. Its complete
paragraph matches across all13catalogued2025/2026revisions, recorded in
cover/SG1/JP_departure_early_sources_20261127_1855/REGULATION170_3_YEAR_CHECK.json.
https://laws.e-gov.go.jp/law/340CO0000000096
Both actual year modules are wrapped. The optional evidence record verifies the
whole prescribed prior-window criterion, not integer tax years since arrival.
Only one adult with complete history/status facts and no relevant prior deferral
periods is supported. No periods are calculated from a date or citizenship.
Unknown/malformed/mismatched evidence preserves the existing computation;
ordinary sales, rate precision, other taxes, valuation, loss/credit and deferral
administration are unchanged. This layer removes only the existing national
deemed-departure charge for an independently established disqualification.
-/
namespace JpGlobal.DepartureResidenceScope
open Lean TaxKernel TaxKernel.Global

def integer (j : Json) (k : String) (missing : Option Int := some 0) : Option Int :=
  match j.getObjVal? k with
  | .error _ => missing
  | .ok (.num n) =>
    let den : Int := (10 : Int) ^ n.exponent
    if n.mantissa % den == 0 then some (n.mantissa / den) else none
  | _ => none
def verified (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok (.bool true) => true
  | _ => false
def matchingDate (j : Json) (key date : String) : Bool :=
  match j.getObjVal? key with
  | .error _ => true
  | .ok (.str s) => s == date
  | _ => false
def matchingPeriod (j : Json) (year : Int) (date : String) : Bool :=
  (integer j "year" == some 0 || integer j "year" == some year) &&
  matchingDate j "date" date
def event (g : CanonGlobal) : Option String :=
  let t := g.raw.getObjValD TaxKernel.K.«jpDepartureResidence».name
  let h := g.raw.getObjValD TaxKernel.K.«household».name
  let adults := TaxKernel.K.«adults».arr h
  let a := adults.getD 0 Json.null
  let y := (integer g.raw "year" none).getD 0
  let date := TaxKernel.K.«date».str t
  if g.entity != .household || (y != 2025 && y != 2026) || g.year != y ||
      integer t "taxYear" none != some y || integer t "person" none != some 0 ||
      g.household.adults.length != 1 || adults.size != 1 ||
      !validDate date || (date.take 4).toString != toString y ||
      TaxKernel.K.«departureDate».str a != date ||
      !matchingDate g.raw "date" date || !matchingPeriod h y date ||
      !matchingPeriod a y date || !matchingPeriod g.household.raw y date ||
      TaxKernel.K.«criterion».str t != "atMostFiveYearsInPriorTenYears" ||
      !["prescribedResidenceNotSatisfiedVerified", "completePrescribedPeriodHistoryVerified",
        "immigrationStatusesVerified", "noRelevantPriorDeferralPeriodsVerified"].all
        (verified t)
  then none else some date
def wrapFamily (f : Family) : Family :=
  if f.id != some JpGlobal.FamilyIds.crossBorderAndTimeConceptsCxx then f else
  { f with run := fun args g p =>
      match event g with
      | none => f.run args g p
      | some date => (f.run args g p).filter (fun c =>
          !(c.isId JpGlobal.ChargeIds.DepartureTax && c.event == s!"departure {date}")) }
def wrap (m : GlobalModel) : GlobalModel :=
  if m.year != 2025 && m.year != 2026 then m else
  { m with
    families := m.families.map wrapFamily
    unsupported := fun args g => m.unsupported args g ++
      (if (event g).isSome then
        ["JP national deemed-departure charge omitted under IncomeTaxAct60-2(5): complete prescribed prior-ten-year history/status facts verified as five years or less, with no relevant previous deferral periods. This does not compute ordinary sale tax, other income, valuation, losses, credits or collection; tax years since arrival are not the prescribed residence measure."]
       else []) }
def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }
end JpGlobal.DepartureResidenceScope
