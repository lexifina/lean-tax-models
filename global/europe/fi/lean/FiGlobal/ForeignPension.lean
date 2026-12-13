import FiGlobal.Pit
import FiGlobal.Model
import FiGlobal.Y2026.Model
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! National Finland,2025/2026. TyEL395/2006 sections5,72,153:
"sitä palkkaa, jota vastaavasta työstä Suomessa olisi maksettava";
applicable Finnish insurance and other coverage conditions are input facts.
Official https://www.finlex.fi/fi/lainsaadanto/2006/395,
version2026-06-16, fetched2026-11-27, SHA256
7a49871af7e9aaa7304c46ec7cbe7be34918231c2df39a28b79380f1dc69d443.
TVL1535/1992 section96(1), wording22December2005/1115,2025/2026:
"Verovelvollisella on oikeus vähentää puhtaasta ansiotulostaan lakisääteinen
 työntekijän eläkemaksu". Official
https://www.finlex.fi/fi/lainsaadanto/1992/1535, fetched2026-11-27,
SHA2562b8528fbcddad5955f23140d22334d98baaf3e0ae47514f0241872317fbcd257;
held2025-07-03 text SHA256
2e5d61fc5b0780dabb846bfaf2113eb03ee3b5ff2f78bb5a69b8e66d28d0b591,
same operative96(1) words checked.

For a household adult, fiForeignPensionInsuranceWages supplies a confirmed
annual EUR foreign-only TyEL insurance salary not already in wages. Existing
ordinary wages remain subject to their existing insurance assumptions.
A supplied positive socialContributionAssessmentBase is the common aggregate
assessment and takes precedence. A positive fiEmployeePensionInsuranceAssessmentBase
is an employee-only eligible aggregate assessment. Otherwise set the employee-only
assessment to ordinary wages plus the confirmed foreign-only base. The common
assessment also reprices employer charges, so it is not generated here. Existing employee TyEL
cash, statutory deduction, rates and age/YEL gates use this one assessment.
The assessment is fixed before routed PIT and each family; taxable-income
stacking changes wages but retains the original pension assessment.
Employee unemployment uses the independent confirmed foreign-only
fiForeignUnemploymentInsuranceWages and employee-only aggregate
fiEmployeeUnemploymentInsuranceAssessmentBase.555/1998 section19(3):
"Ulkomaan työstä työansiona ... sitä palkkaa, jota vastaavasta työstä Suomessa
olisi maksettava." Official https://www.finlex.fi/fi/lainsaadanto/1998/555,
version2026-01-16, fetched2026-11-27, SHA256
ba3ac70a41efb283ae23a9b4a5a9cf0ff1bf260e3cd353a8578b4cda1edd0b8a.
Positive common assessments take precedence.
Employee health insurance (daily-allowance and medical contributions) uses the
independent confirmed foreign-only fiForeignHealthInsuranceWages and employee-only
aggregate fiEmployeeHealthInsuranceAssessmentBase.
Sairausvakuutuslaki (1224/2004) 18:14-15, 17-18 (22.12.2005/1113, 22.12.2006/1264,
20.8.2010/700, 12.4.2019/535):
- 18:14: "Sairausvakuutuksen sairaanhoitomaksu määrätään vakuutetun kunnallisverotuksen
  verotettavan tulon perusteella, ellei tässä laissa toisin säädetä."
- 18:15: "Sairausvakuutuksen päivärahamaksu määrätään vakuutetun veronalaisen palkkatulon
  ja yrittäjätulon perusteella, ellei tässä laissa toisin säädetä."
- 18:17: "Tuloverolain 77 §:ssä tarkoitetusta ulkomaantyöskentelystä saatu
  ennakkoperintälain 13 §:ssä tarkoitettu ennakonpidätyksen alainen palkka otetaan
  huomioon sairausvakuutuksen sairaanhoito- ja päivärahamaksun perusteeksi pantavaa
  tulon yhteismäärää vahvistettaessa, jollei tämän luvun 18 §:n 1 momentista muuta johdu."
- 18:18: "käytetään ulkomaantyötulon sijasta työeläkelaeissa tarkoitettua vakuutuspalkkaa".
Official https://www.finlex.fi/fi/lainsaadanto/2004/1224, fetched 2026-11-30,
SHA256 ff0bc051871889a0250600462a46a8ecf5135ddb90aaf1c0c3761fa25f82f7b1.
Applicable-legislation determination (Reg. 883/2004) is an input fact, not modelled here.
-/
namespace FiGlobal.ForeignPension
open TaxKernel TaxKernel.Global Lean

def eligibleAdult (j : Json) : Bool :=
  FiTax.centsField j "fiForeignPensionInsuranceWages" 0 > 0 &&
  FiTax.centsField j "socialContributionAssessmentBase" 0 <= 0 &&
  FiTax.centsField j "fiEmployeePensionInsuranceAssessmentBase" 0 <= 0

def unemploymentEligibleAdult (j : Json) : Bool :=
  FiTax.centsField j "fiForeignUnemploymentInsuranceWages" 0 > 0 &&
  FiTax.centsField j "socialContributionAssessmentBase" 0 <= 0 &&
  FiTax.centsField j "fiEmployeeUnemploymentInsuranceAssessmentBase" 0 <= 0

def healthEligibleAdult (j : Json) : Bool :=
  FiTax.centsField j "fiForeignHealthInsuranceWages" 0 > 0 &&
  FiTax.centsField j "socialContributionAssessmentBase" 0 <= 0 &&
  FiTax.centsField j "fiEmployeeHealthInsuranceAssessmentBase" 0 <= 0

def markCanon (c : HouseholdLine) : HouseholdLine :=
  if c.year != 2025 && c.year != 2026 then c else
  let js := (TaxKernel.K.«adults».arr c.raw).toList
  if !js.any (fun j => eligibleAdult j || unemploymentEligibleAdult j || healthEligibleAdult j) then c else
  let marked := js.zipIdx.map fun (j, i) =>
    let fallback := 100 * ((c.adults[i]?).map (fun a => a.wages)).getD 0
    let wages := pos (FiTax.centsField j "wages" fallback)
    let pensionMarked := if !eligibleAdult j then j else
      let foreign := pos (FiTax.centsField j "fiForeignPensionInsuranceWages" 0)
      j.setObjVal! TaxKernel.K.«fiEmployeePensionInsuranceAssessmentBase».name
        (.num { mantissa := wages + foreign, exponent := 2 }) -- TyEL72;TVL96(1).
    let unempMarked := if !unemploymentEligibleAdult j then pensionMarked else
      let foreign := pos (FiTax.centsField j "fiForeignUnemploymentInsuranceWages" 0)
      pensionMarked.setObjVal! TaxKernel.K.«fiEmployeeUnemploymentInsuranceAssessmentBase».name
        (.num { mantissa := wages + foreign, exponent := 2 }) --555/1998 section19(3);TVL96(1).
    if !healthEligibleAdult j then unempMarked else
      let foreign := pos (FiTax.centsField j "fiForeignHealthInsuranceWages" 0)
      unempMarked.setObjVal! TaxKernel.K.«fiEmployeeHealthInsuranceAssessmentBase».name
        (.num { mantissa := wages + foreign, exponent := 2 }) -- SVL 1224/2004 18:15,17-18; TVL 96(1).
  { c with raw := c.raw.setObjVal! TaxKernel.K.«adults».name (.arr marked.toArray) }

def markGlobal (g : CanonGlobal) : CanonGlobal :=
  if g.entity == .company || (g.year != 2025 && g.year != 2026) then g else
  let c := markCanon g.household
  let raw := match g.raw.getObjVal? TaxKernel.K.«household».name with
    | .ok (.obj _) => g.raw.setObjVal! TaxKernel.K.«household».name c.raw
    | _ => g.raw
  { g with household := c, raw := raw }

def wrapFamily (f : Family) : Family :=
  { f with run := fun args g previous => f.run args (markGlobal g) previous }

def wrap (m : GlobalModel) : GlobalModel :=
  { m with route := fun g => m.route (markGlobal g), families := m.families.map wrapFamily }

def dated (d : DatedModel) : DatedModel :=
  { base := wrap d.base, years := d.years.map wrap }
end FiGlobal.ForeignPension
