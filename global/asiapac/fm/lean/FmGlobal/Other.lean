import FmGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Micronesia: unresolved tax scope, 2025 and 2026
Country input: asiapac/tools/specs/FM_other.py. Prior R3 registry negatives explicitly had no statute text
read for payroll, wealth, inheritance/gift or transfers. Their absence is therefore unverified; no tax rule
or new charge is introduced by reporting these headings as unresolved. See owners/FM/SCOPE_REVIEW.md.
Additional domestic wages: 54FSMC112(3),(13),121,122; 53FSMC603,901,902,904.
Income items are additional per-person remuneration; charge only the increment on annual aggregates.
Original words, source hashes, both-year versions and all conditions: owners/FM/INCOME_ITEMS_REVIEW.md.

Household self-employment/pension scope warnings are also exposed globally; unmapped businessRevenue/businessCosts are explicit. No monetary rule changes. Source and both-year contract: owners/FM/HOUSEHOLD_SCOPE_REVIEW.md.
-/

namespace FmGlobal.Other
open TaxKernel TaxKernel.Global

def extraWages (g : CanonGlobal) (k : Nat) : Int :=
  sumInts ((g.incomes.filter fun i => i.kind == .wages && !i.foreign && i.person == k && i.amount > 0).map (·.amount))

def wageItems : Family :=
  { name := "1100 additional domestic wage items", covers := [.pit, .sscEmployee, .sscEmployer],
    run := fun _ g _ => if g.entity == .company then [] else
      let n := (g.household.int? "fmEmployers").getD 1
      g.household.adults.zipIdx.flatMap fun (a, k) =>
        let extra := extraWages g k
        if extra ≤ 0 then [] else
        let w := pos a.wages
        let sw := FmTax.ssRemuneration g.household k a
        let covered := FmTax.ssCovered g.household k
        let event := s!"additional wages adult {k + 1}"
        [charge .pit "Additional domestic wage tax" extra id
          (fun x => FmTax.wageTax (w + x) - FmTax.wageTax w)
          (event := event) (statute := "54 FSMC 112(3),(13),121,122; PL21-250"),
         charge .sscEmployee "Additional domestic wages employee contribution" extra id
          (fun x => if covered then FmTax.ssEmployee n (sw + x) - FmTax.ssEmployee n sw else 0)
          (event := event) (level := .social) (statute := "53 FSMC 603,901,904"),
         charge .sscEmployer "Additional domestic wages employer contribution" extra id
          (fun x => if covered then divR .down (FmTax.ssRate * FmTax.ssAssessable n (sw + x)) BP - divR .down (FmTax.ssRate * FmTax.ssAssessable n sw) BP else 0)
          (event := event) (level := .social) (bearer := .employer) (statute := "53 FSMC 603,902,904")] }

def families : List Family := [wageItems]

def absent : List Absent :=
  []

def notes : List String := ["FM: unresolved tax scope is reported as unmodelled, not as a proven absence"]

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if true then ["payroll, wealth, inheritance/gift and transfer-tax scope is unread for this jurisdiction/year; previous registry-only absence claims are not verified; no charge modelled"] else [])
  ++ (if g.incomes.any (fun i => i.kind == .wages && i.amount != 0 && (g.entity == .company || i.foreign || i.amount < 0 || i.person >= g.household.adults.length)) then ["additional wage item unresolved: company recipient, foreign source/coverage, negative adjustment or missing household adult; no charge computed for that item"] else [])
  ++ (if g.entity != .company && g.incomes.any (fun i => [.selfEmployment, .services, .other].contains i.kind && i.amount != 0) then ["additional business/service/other income: employee/business classification, gross receipts and qualifying deduction facts under 54 FSMC 112/141 are unresolved; net profit is not gross receipts; no tax computed for these items"] else [])
  ++ (if g.entity != .company && g.incomes.any (fun i => i.kind == .pension && i.amount != 0) then ["additional pension income: payer and source unresolved; the specific 54 FSMC 112(13)(e) trust/annuity exclusion does not establish a general exemption; no tax computed for these items"] else [])
  ++ (if g.entity != .company && g.incomes.any (fun i => i.kind == .wages && i.amount > 0 && !i.foreign && i.person < g.household.adults.length) then ["additional domestic wages use per-adult annual bands and combined cash/housing contribution caps; fmEmployers counts all employers; legacy pit shows household aggregates and additional liabilities are separate global tax lines"] else [])
  ++ (if g.incomes.any (fun i => i.kind == .wages && i.amount != 0 && i.withheld > 0) then ["additional wages: annual gross liability is computed where supported; settlement of supplied withholding/prepayments is not modelled"] else [])
  ++ (if g.entity != .company && g.household.adults.any (fun a => a.selfEmployment != 0) then ["self-employment: the input is net profit, not gross receipts; gross revenue tax under 54 F.S.M.C. 112(5),(8),141 cannot be assessed without gross receipts and qualifying deduction facts, so no GRT is computed from this amount; this is not an exemption; self-employed social security under 53 F.S.M.C. 603 requires prior-year gross revenue and employee-quarter facts and is not modelled"] else [])
  ++ (if g.entity != .company && g.household.adults.any (fun a => a.pension != 0) then ["pension income: payer and source are unidentified; payments from a trust/annuity to or on behalf of an employee or beneficiary are excluded under 54 F.S.M.C. 112(13)(e) (PL21-250), but other pension classes are not modelled"] else [])
  ++ (if g.entity != .company && (TaxKernel.K.«adults».arr g.household.raw).any (fun a => TaxKernel.K.«businessRevenue».int a != 0 || TaxKernel.K.«businessCosts».int a != 0) then ["adult businessRevenue/businessCosts: these fields are not yet mapped to the FM statutory receipt exclusions and qualifying expense deductions; no household GRT is computed from them; selfEmployment remains net profit, not gross receipts; prior-year gross revenue and employee-quarter facts are also needed for self-employed contributions"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard absent.isEmpty

end FmGlobal.Other
