import FiGlobal.Y2026.Model
import FiGlobal.Social
import FiGlobal.Y2026.Pit.Legacy
import TaxKernel.Keys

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

def adultsRaw (c : HouseholdLine) : List Json :=
  match c.raw.getObjVal? TaxKernel.K.«adults».name with
  | .ok (.arr xs) => xs.toList
  | _ => []

def fullYear (j : Json) : Bool :=
  match j.getObjVal? TaxKernel.K.«employmentMonths».name with
  | .error _ => true
  | .ok v => v == toJson (12 : Nat)

def zeroOrAbsent (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .error _ => true
  | .ok v => v == toJson (0 : Int)

def salaryScope (c : HouseholdLine) : Bool :=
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

def numerator (c : HouseholdLine) : Int :=
  (c.adults.zipIdx).foldl (fun n (a, i) =>
    let w := FiTax.adultCents c i "wages" a.wages
    n + max w 0 * rateBp a.age w) 0

def fields (c : HouseholdLine) : List (String × Json) :=
  if c.year == 2026 then
    [("euromodEmployerStatus", toJson "2026 employer profile source unread; amount not computed")]
  else if c.year != 2025 then
    [("euromodEmployerStatus", toJson "Employer comparison profile implemented only for FI_2025")]
  else if !salaryScope c then
    [("euromodEmployerStatus", toJson "Outside the twelve-month salary-only profile; amount not computed")]
  else
    [("euromodEmployerCents", toJson ((numerator c + 5000) / 10000)),
     ("euromodEmployerStatus", toJson "JRC FI_2025 weighted-average salary profile; ordinary charges retained")]

def attach (args : List String) (c : HouseholdLine) (j : Json) : Json :=
  if !enabled args || c.raw == Json.null then j
  else
    match j with
    | .obj _ =>
      let detail := match j.getObjValD TaxKernel.K.«detail».name with
        | .obj xs => Json.obj xs
        | _ => Json.mkObj []
      let detail' := (fields c).foldl (fun d (k, v) => d.setObjVal! k v) detail
      j.setObjVal! TaxKernel.K.«detail».name detail'
    | _ => j

def wrap (m : GlobalModel) : GlobalModel :=
  { m with pit := fun args c => attach args c (m.pit args c) }

def dated (d : DatedModel) : DatedModel :=
  { base := wrap d.base, years := d.years.map wrap }

/-- National Finland, YEL1272/2006 sections4,109,112,114-115.
Official Finlex https://www.finlex.fi/fi/lainsaadanto/2006/1272,
fetched2026-11-27, SHA2560865ae832755df3924ed04c6b7cdfc109cbb93e18cd9cba4f3ed6102d34fd7ce.
109: "Yrittäjä on velvollinen ottamaan 1 §:ssä tarkoitetun vakuutuksen
kuuden kuukauden kuluessa ... yrittäjätoiminnan alkamisesta."
114: "työtulon perusteella lasketun työeläkevakuutusmaksun".
The existing Social.yelCharges eligibility certifies insured work, confirmed
annual work value (not profit), months, and any section115 starter entitlement.
ETK official Työeläkemaksut notice, held2026-11-19,
https://www.etk.fi/suomen-elakejarjestelma/rahoitus-ja-sijoitustoiminta/tyoelakemaksut/,
SHA256f0c7958f686150e150a1dccfdea74b43eb6c7f14f7d67a5d4fbaa81001934eb0:
2025 "24,1" (age40);2026 "24,4"; shared yelRateBp also handles2025 age53-62.
Legacy household social cash includes this covered premium, with its own
cent detail. Global mode continues to emit its separate OECD2300 charge;
this legacy-only bridge does not add a second global charge. Payment-date
adjustments and deduction of paid YEL contributions are outside this bridge. -/
def withYelCash (c : HouseholdLine) (o : TaxKernel.Out) : TaxKernel.Out :=
  let charges := FiGlobal.Social.yelCharges (CanonGlobal.ofCanon c)
  if charges.isEmpty then o else
    let workIncome := (c.raw.getObjValAs? Int "fiYelWorkIncome").toOption.getD 0
    let months := (c.raw.getObjValAs? Int "fiYelInsuredMonths").toOption.getD 12
    let factor := if (c.bool? "fiYelStarterDiscount").getD false then 78 else 100
    let cents := match c.adults.head? with
      | none => 0
      | some a => divR .halfUp (100 * workIncome * FiGlobal.Social.yelRateBp c.year a.age * months * factor)
          (BP * 12 * 100)
    { o with
      employeeSocial := FiTax.toEur (100 * o.employeeSocial + cents)
      detail := o.detail ++ [TaxKernel.Out.d "yelContributionCents" cents]
      unsupported := o.unsupported.map (fun message =>
        if message == "selfEmployment: taxed as earned income from work; YEL contributions and the business-income split are not modelled"
        then "selfEmployment: taxed as earned income from work; business-income split, paid YEL deduction and payment-date adjustments are not modelled"
        else message) }

def legacy (args : List String) : IO UInt32 :=
  let original := FiTax.country (args.contains "--euromod")
  let country : Country := { original with computeWith := fun options c =>
    -- TVL125's2026 policy is already implemented by the dated country; keep
    -- the canonical year in legacy calls as well. Current§125(2) in force1.1.2026;
    -- official source2b8528fbcddad595, full proof in ownfi/Xf554_conditions.md.
    let assessment := if c.year == 2026 then
      (FiTax26.country (args.contains "--euromod")).computeWith options c
      else original.computeWith options c
    let o := withYelCash c assessment
    if (enabled options) then { o with detail := o.detail ++ fields c } else o }
  TaxKernel.countryMain country args

end FiGlobal.EmployerProfile
