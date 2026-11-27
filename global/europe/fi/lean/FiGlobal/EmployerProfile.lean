import FiGlobal.Y2026.Model

/-!
Published employer contribution profile, separately selected by
`--euromod-employer`. This reports the JRC FI_2025 convention and changes no
ordinary tax or benefit. National level, Finland; no municipal tariff.

JRC EUROMOD J2.0+ February 2026, FI_2025, tscer_fi; official download
https://euromod-web.jrc.ec.europa.eu/download-euromod . Held FI.xml SHA256
89dba6d82782d608c0bdce1d88a35c80ab49b6626da7c8407c22cab43320be2f.
Country report Y16_CR_FI.pdf section2.6.2.4/Table2.33: weighted average
contributions, not ordinary statutory tariffs. Salary-only twelve-month
profile: DefIl il_tsceebs = yem + kfb, with kfb zero. No old-age pension.
2026 publication not read: no corresponding amount is emitted.
-/
namespace FiGlobal.EmployerProfile
open TaxKernel TaxKernel.Global Lean

def enabled (args : List String) : Bool := args.contains "--euromod-employer"

def adultsRaw (c : Canon) : List Json :=
  match c.raw.getObjVal? "adults" with
  | .ok (.arr xs) => xs.toList
  | _ => []

def fullYear (j : Json) : Bool :=
  match j.getObjVal? "employmentMonths" with
  | .error _ => true
  | .ok v => v == toJson (12 : Nat)

def zeroOrAbsent (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .error _ => true
  | .ok v => v == toJson (0 : Int)

def salaryScope (c : Canon) : Bool :=
  !c.adults.isEmpty && c.adults.all (fun a => a.wages >= 0 && a.selfEmployment == 0 && a.pension == 0) &&
  (c.adults.zipIdx).all (fun (a, i) => FiTax.adultCents c i "wages" a.wages >= 0) &&
  (adultsRaw c).all (fun j => fullYear j &&
    zeroOrAbsent j "selfEmployment" && zeroOrAbsent j "pension" &&
    zeroOrAbsent j "poa00" && zeroOrAbsent j "kfb" && zeroOrAbsent j "benefitsInKind" &&
    zeroOrAbsent j "socialContributionAssessmentBase")

/-- FI_2025 DefConst:1776/187/61/54/6bp. The XML words by each figure are
`$tscer_rate1 0.1776`, `$tscer_health_rate 0.0187`, `$tscer_unemp_rate 0.0061`,
`$tscer_accident_rate 0.0054`, `$tscer_grouplife_rate 0.00060`.
`$tscee_pen_thres 70.08#m`:84096annual cents, inclusive. Source predicates:
`dag >=17 & dag <=67 & il_tsceebs >=threshold`; unemployment `18..64`;
health `16..67`; accident positive base; group life `dag <=67 & poa00=0`.
All are published2025 profile predicates, not substituted statutory rules. -/
def rateBp (age : Nat) (wagesCents : Int) : Int :=
  (if age >= 17 && age <= 67 && wagesCents >= 84096 then 1776 else 0) +
  (if age >= 16 && age <= 67 then 187 else 0) +
  (if age >= 18 && age <= 64 then 61 else 0) + 54 +
  (if age <= 67 then 6 else 0)

def numerator (c : Canon) : Int :=
  (c.adults.zipIdx).foldl (fun n (a, i) =>
    let w := FiTax.adultCents c i "wages" a.wages
    n + max w 0 * rateBp a.age w) 0

def fields (c : Canon) : List (String × Json) :=
  if c.year == 2026 then
    [("euromodEmployerStatus", toJson "2026 employer profile source unread; amount not computed")]
  else if c.year != 2025 then
    [("euromodEmployerStatus", toJson "Employer comparison profile implemented only for FI_2025")]
  else if !salaryScope c then
    [("euromodEmployerStatus", toJson "Outside the twelve-month salary-only profile; amount not computed")]
  else
    [("euromodEmployerCents", toJson ((numerator c + 5000) / 10000)),
     ("euromodEmployerStatus", toJson "JRC FI_2025 weighted-average salary profile; ordinary charges retained")]

def attach (args : List String) (c : Canon) (j : Json) : Json :=
  if !enabled args || c.raw == Json.null then j
  else
    match j with
    | .obj _ =>
      let detail := match j.getObjValD "detail" with
        | .obj xs => Json.obj xs
        | _ => Json.mkObj []
      let detail' := (fields c).foldl (fun d (k, v) => d.setObjVal! k v) detail
      j.setObjVal! "detail" detail'
    | _ => j

def wrap (m : GlobalModel) : GlobalModel :=
  { m with pit := fun args c => attach args c (m.pit args c) }

def dated (d : DatedModel) : DatedModel :=
  { base := wrap d.base, years := d.years.map wrap }

def legacy (args : List String) : IO UInt32 :=
  let original := FiTax.country (args.contains "--euromod")
  let country : Country := { original with computeWith := fun options c =>
    let o := original.computeWith options c
    if (enabled options) then { o with detail := o.detail ++ fields c } else o }
  TaxKernel.countryMain country args

end FiGlobal.EmployerProfile
