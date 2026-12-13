import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import UkGlobal.ChargeIds

/-!
# Augmented profits for corporation tax (2025 and 2026)
CTA 2010 ss. 18A, 18B, 18L, 18M, point-in-time 2025-07-01 and 2026-07-01.
Official XML and hashes: global/loopholes/cover/XK1/sources/manifest.jsonl.
s. 18L(1): "taxable total profits ... plus ... any exempt distributions of a
qualifying kind ... that are not excluded". s. 18B(2): F * (U - A) * N / A.
FA 2021 s. 7: "standard small profits rate is 19%"; "3/200ths".
s. 18D: "lower limit is £50,000"; "upper limit is £250,000".
Ordinary exempt distributions in company.dividendsReceived and explicitly exempt
dividend income records are qualifying receipts. Exclusions under ss. 18L(3), 18M
are represented by augmentedDistributionsExcluded (aggregate) or
excludedFromAugmentedProfits (income record), including common-parent and
quasi-subsidiary cases. An explicit augmentedExemptDistributions is the net
qualifying, non-excluded amount and overrides the inferred amount.
This layer reads the original receipts before the existing participation layers
remove them from taxable profit. N is the existing charge's relieved base.
Residence, close investment-holding and ring-fence conditions are input facts;
accountingPeriodMonths prorates limits (default full twelve-month period).
Direct aggregate-payer ownership is beneficial ordinary share capital. The two
s18M(2) economic entitlements are separate numeric inputs; neither is inferred
from participationBp. They are statutory equity-holder results under s18M(9),
not ordinary voting rights. Unknown facts do not establish the exclusion.
Annual rate sources: Finance (No.2) Act2024 ss12-13 (FY2025) and Finance Act2025
ss13-14 (FY2026): "25%", "standard small profits rate is 19%", "3/200ths".
The rate and existing monetary rounding function are unchanged.
Source register: global/loopholes/cover/Y26D/sources/uk_rights_20261127.json.
-/
namespace UkGlobal.AugmentedProfits
open TaxKernel TaxKernel.Global Lean

def coJ (g : CanonGlobal) : Json := g.raw.getObjValD TaxKernel.K.«company».name

/-- Actual statutory entitlement in basis points; absence and invalid values are unknown. -/
def entitlementBp? (co : Json) (key : String) : Option Int :=
  match co.getObjVal? key >>= Json.getInt? with
  | .ok n => if 0 ≤ n && n ≤ 10000 then some n else none
  | .error _ => none

/-- CTA 2010 s18M(2): capital plus both beneficial economic rights. -/
def directSubsidiary? (g : CanonGlobal) : Option Bool :=
  if g.company.participationBp ≤ 5000 then some false
  else if g.company.participationBp > 10000 then none
  else
    let co := coJ g
    let p := entitlementBp? co "augmentedDividendProfitRightsBp"
    let a := entitlementBp? co "augmentedDividendWindingUpRightsBp"
    if p.any (· ≤ 5000) || a.any (· ≤ 5000) then some false
    else match p, a with
      | some _, some _ => some true
      | _, _ => none

/-- Bounds differ only when the aggregate payer's direct-subsidiary status is unknown.
Explicit net or excluded distributions are already determined statutory amounts.
Indirect/common-parent/consortium cases retain those explicit input routes. -/
def receiptBounds (g : CanonGlobal) : Int × Int :=
  let co := coJ g
  match co.getObjVal? TaxKernel.K.«augmentedExemptDistributions».name with
  | .ok _ =>
    let n := pos (TaxKernel.K.«augmentedExemptDistributions».int co)
    (n, n)
  | _ =>
    let records := (TaxKernel.K.«incomes».arr g.raw).toList.foldl (fun n r =>
      n + (if TaxKernel.K.«kind».str r == "dividend" && TaxKernel.K.«exempt».bool r
        && !TaxKernel.K.«excludedFromAugmentedProfits».bool r then pos (TaxKernel.K.«amount».int r) else 0)) 0
    let gross := pos g.company.dividendsReceived + records
    if g.year != 2025 && g.year != 2026 then
      -- Preserve the preceding wrapper for other year keys; this change reads2025/2026law only.
      let n := pos ((if g.company.participationBp > 5000 then 0 else g.company.dividendsReceived)
        + records - pos (TaxKernel.K.«augmentedDistributionsExcluded».int co))
      (n, n)
    else match co.getObjVal? TaxKernel.K.«augmentedDistributionsExcluded».name with
    | .ok _ =>
      let n := pos (gross - pos (TaxKernel.K.«augmentedDistributionsExcluded».int co))
      (n, n)
    | _ =>
      match directSubsidiary? g with
      | some true => (records, records)
      | some false => (gross, gross)
      | none => (records, gross)

def receipts (g : CanonGlobal) : Int := (receiptBounds g).2

def tax (n d associates months : Int) : Int :=
  let a := n + d
  let k := 1 + max 0 associates
  let lo := 50000 * min 12 (max 1 months) / (12 * k)
  let hi := 250000 * min 12 (max 1 months) / (12 * k)
  let main := divR .down (n * 25) 100
  if a ≤ lo then divR .down (n * 19) 100
  else if a > hi || a ≤ 0 then main
  else main - divR .halfUp (3 * (hi - a) * n) (200 * a)

def applicable (g : CanonGlobal) : Bool :=
  g.entity == .company && receipts g > 0
    && !((coJ g).getObjValD TaxKernel.K.«taxResident».name == Json.bool false)
    && !((coJ g).getObjValD TaxKernel.K.«resident».name == Json.bool false)
    && !TaxKernel.K.«closeInvestmentHoldingCompany».bool (coJ g)
    && !g.company.flags.contains "closeInvestmentHoldingCompany"
    && TaxKernel.K.«ringFenceProfits».int (coJ g) == 0

def wrapF (f : Family) : Family :=
  { f with run := fun args g prev =>
    let cs := f.run args g prev
    if !applicable g then cs else
    (cs.filter (fun c => !c.isId UkGlobal.ChargeIds.AssociatedCompaniesSharedLimits)).filterMap fun c =>
      if !c.isId UkGlobal.ChargeIds.CorporationTax || c.oecd != .cit || c.bearer != .entity then some c else
      let bounds := receiptBounds g
      let lo := tax c.relieved bounds.1 (TaxKernel.K.«associatedCompanies@count».int (coJ g))
        (TaxKernel.K.«accountingPeriodMonths».int (coJ g) 12)
      let hi := tax c.relieved bounds.2 (TaxKernel.K.«associatedCompanies@count».int (coJ g))
        (TaxKernel.K.«accountingPeriodMonths».int (coJ g) 12)
      let updated : Charge :=
        { c with
          gross := hi
          due := hi - c.credit
          statute := c.statute ++ "; CTA 2010 ss. 18A, 18B, 18L, 18M (augmented profits)" }
      if lo != hi then none else some updated }

def rightsNotes (g : CanonGlobal) : List String :=
  let b := receiptBounds g
  if applicable g && b.1 != b.2 then
    ["1200 Corporation tax: CTA 2010 s18M(2) direct-subsidiary classification requires company.augmentedDividendProfitRightsBp and company.augmentedDividendWindingUpRightsBp (statutory beneficial entitlements, integer0..10000); absent or invalid rights are unknown. Corporation tax is not computed where that uncertainty changes its amount. An amount is retained only where both receipt alternatives give the same tax. Explicit augmentedExemptDistributions or augmentedDistributionsExcluded supplies the determined result; indirect/common-parent/consortium ownership needs that explicit route."]
  else []

def wrapModel (m : GlobalModel) : GlobalModel :=
  { m with families := m.families.map wrapF,
           unsupported := fun args g => m.unsupported args g ++ rightsNotes g }
def dated (d : DatedModel) : DatedModel := { d with base := wrapModel d.base, years := d.years.map wrapModel }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard tax 90000 8000 0 12 == 20406
#guard tax 90000 0 0 12 == 20100
#guard tax 50000 0 0 12 == 9500
#guard tax 50000 1 0 12 == 9500
#guard tax 250000 0 0 12 == 62500
#guard tax 250000 1 0 12 == 62500
#guard tax 0 8000 0 12 == 0
end UkGlobal.AugmentedProfits
