import CoTax.Basic
import CoGlobal.Y2026.Pit.Basic
import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! # Actual mandatory pension health payment income exclusion, 2025 and 2026

ET56/Law1819/2016art14: "aportes obligatorios que efectúen ... afiliados al
Sistema General de Seguridad Social en Salud ... ingreso no constitutivo".
ET337: "del total de ingresos se restarán los ingresos no constitutivos de renta
y las rentas exentas". ET206(5): "parte del pago mensual que exceda de 1.000 UVT";
par3 requires statutory pension eligibility. Res193/2024art1 and238/2025art1
give2025/2026UVT49799/52374. Law100/1993art204par5 and MinSalud1271/2023art1(5)
govern the existing ordinary health assessment. National Colombia.
Official original Spanish, URLs/dates/hashes and conditions: FIXES.md candidate17,
work/paid_pension_health_source_review.json and SOURCES.json in owners/CO.

household.coPensionHealthPaidScopeConfirmed and the existing
coOrdinaryPensionTwelveMonths jointly affirm ONE resident, eligible ordinary
pension, twelve equal actual monthly receipts and health payments, entitlement
under ET206(5)/par3, cash recognition as a non-accounting taxpayer under ET27,
actual current-year SGSSS mandatory payments attributable
only to this pension, proof/remittance and no reimbursement or duplicate claim.
coPensionMandatoryHealthActuallyPaid is the exact actual annual payment, required
including explicit zero. It is bounded by the existing statutory health
assessment, not inferred from employeeSocial. Pension receipts/payments must
divide into twelve whole-COP months; variable/additional/special/foreign and
retroactive periods need other facts. General-income INCR and labour ceilings
are preserved. Pensioner FSP, voluntary contributions and assessed unpaid
liabilities do not enter this actual-health-only amount. Their classification
requires separate review. OECD convention remains the existing path.

The pension cédula is computed from gross less the actual eligible payment and
monthly1000UVTexemption, followed by the existing corrected ET241/dividend
discount functions. Assessment, general-income detail, gross and other taxes
remain unchanged. Declaration/PILA/payment rounding requires separate facts.
-/
namespace CoGlobal.PaidPensionHealth
open TaxKernel TaxKernel.Global Lean

def integerField (j : Json) (key : String) : Option Int :=
  match j.getObjVal? key with
  | .ok (.num n) =>
    let denominator : Int := (10 : Int) ^ n.exponent
    if n.mantissa >= 0 && n.mantissa % denominator == 0
    then some (n.mantissa / denominator) else none
  | _ => none

def selected (c : HouseholdLine) : Bool :=
  (c.year == 2025 || c.year == 2026) &&
    (c.bool? "coPensionHealthPaidScopeConfirmed").getD false

def paid (c : HouseholdLine) : Option Int := integerField c.raw "coPensionMandatoryHealthActuallyPaid"

def qualified (c : HouseholdLine) (minimumAnnual healthAssessment : Int) : Bool :=
  selected c && (c.bool? "coOrdinaryPensionTwelveMonths").getD false &&
    (paid c).isSome && (paid c).getD 0 % 12 == 0 &&
    (paid c).getD 0 <= healthAssessment &&
    match c.adults with
    | [a] =>
      let j := ((TaxKernel.K.«adults».arr c.raw)[0]?).getD Json.null
      a.pension >= minimumAnnual && a.pension % 12 == 0 &&
        integerField j "pension" == some a.pension
    | _ => false

def uvt (year : Nat) : Int := if year == 2026 then 52374 else 49799

def revise (c : HouseholdLine) (minimumAnnual healthAssessment : Int) (p : CoTax.Person)
    (tariff : Int → Int) : CoTax.Person :=
  if !qualified c minimumAnnual healthAssessment then p else
  let pension := pos (c.adult1.pension - (paid c).getD 0 - 12 * 1000 * uvt c.year)
  let grossTax := tariff (p.general + pension + p.dividends)
  let discount := divR .halfUp
    (pos (p.dividends - uvt c.year * CoTax.divDiscountFromUVT) * CoTax.divDiscountRate) BP
  let tax := pos (grossTax - min discount grossTax)
  let divDiscount := min discount grossTax
  { p with pension, tax, divDiscount }

def notes (c : HouseholdLine) (minimumAnnual healthAssessment : Int) : List String :=
  if !selected c then [] else if !qualified c minimumAnnual healthAssessment then
    ["Pension health paid INCR uncomputed: one resident ordinary eligible pension, twelve equal whole-COP monthly receipts/payments, current-year actual mandatory SGSSS remittance proof and no duplicate reimbursement/claim required. Explicit nonnegative integer actual payment must not exceed the health assessment. Prior PIT and contributions retained; actual payment not inferred."]
  else
    ["Pension health paid INCR: confirmed actual mandatory SGSSS health payments attributable to one eligible ordinary pension, twelve equal months, current-year remittance and no duplicate claim. ET56/337 exclusion precedes monthly ET206(5)1000UVT exemption; general-income INCR/labour limits and assessed contributions preserved. Pensioner FSP/voluntary/unpaid assessments are outside this actual health input. Declaration/PILA/payment precision requires separate facts."]
end CoGlobal.PaidPensionHealth
