import TaxKernel.Global2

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
-/
namespace UkGlobal.AugmentedProfits
open TaxKernel TaxKernel.Global Lean

def coJ (g : CanonGlobal) : Json := g.raw.getObjValD "company"

def receipts (g : CanonGlobal) : Int :=
  let co := coJ g
  match co.getObjVal? "augmentedExemptDistributions" with
  | .ok _ => pos (intField co "augmentedExemptDistributions")
  | _ =>
    let records := (arrField g.raw "incomes").toList.foldl (fun n r =>
      n + (if strField r "kind" == "dividend" && boolField r "exempt"
        && !boolField r "excludedFromAugmentedProfits" then pos (intField r "amount") else 0)) 0
    -- f35 (2026-11-26): CTA 2010 s. 18L (3) (a) (legislation.gov.uk, read 26.11.2026): a distribution R receives from
    -- C "is excluded if (a) C is a 51% subsidiary of R or of a company of which R is a 51% subsidiary". The line's
    -- `participationBp` is R's holding in the payer of `dividendsReceived`: over 50 % (s. 1154 (2): more than 50 % of
    -- the ordinary share capital) the dividend is excluded without `augmentedDistributionsExcluded` (the composer's
    -- parent-subsidiary dividend lines carry the stake and nothing else). Common-parent and quasi-subsidiary cases
    -- still need the explicit keys.
    let fromSub51 := decide (g.company.participationBp > 5000)
    pos ((if fromSub51 then 0 else g.company.dividendsReceived) + records - pos (intField co "augmentedDistributionsExcluded"))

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
    && !((coJ g).getObjValD "taxResident" == Json.bool false)
    && !((coJ g).getObjValD "resident" == Json.bool false)
    && !boolField (coJ g) "closeInvestmentHoldingCompany"
    && !g.company.flags.contains "closeInvestmentHoldingCompany"
    && intField (coJ g) "ringFenceProfits" == 0

def wrapF (f : Family) : Family :=
  { f with run := fun args g prev =>
    let cs := f.run args g prev
    if !applicable g then cs else
    (cs.filter (fun c => c.tax != "Small profits limits shared with associated companies")).map fun c =>
      if c.tax != "Corporation tax" || c.oecd != .cit || c.bearer != .entity then c else
      let t := tax c.relieved (receipts g) (intField (coJ g) "associatedCompanies")
        (intField (coJ g) "accountingPeriodMonths" 12)
      { c with gross := t, due := t - c.credit,
               statute := c.statute ++ "; CTA 2010 ss. 18A, 18B, 18L, 18M (augmented profits)" } }

def wrapModel (m : GlobalModel) : GlobalModel := { m with families := m.families.map wrapF }
def dated (d : DatedModel) : DatedModel := { d with base := wrapModel d.base, years := d.years.map wrapModel }

#guard tax 90000 8000 0 12 == 20406
#guard tax 90000 0 0 12 == 20100
#guard tax 50000 0 0 12 == 9500
#guard tax 50000 1 0 12 == 9500
#guard tax 250000 0 0 12 == 62500
#guard tax 250000 1 0 12 == 62500
#guard tax 0 8000 0 12 == 0
end UkGlobal.AugmentedProfits
