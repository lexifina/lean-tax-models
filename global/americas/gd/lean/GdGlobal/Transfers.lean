import GdGlobal.Pit

/-!
# GD 2025: transfer and annual-stamp diagnostics

Annual Stamp Tax Act Cap. 16A ss. 3, 5, 15, 19 and First/Second Schedules, amended by Acts 22/2015, 40/2015, 7/2017 and 4/2019: the charge depends on the prior-year taxable gross receipts, the qualifying exemptions and the registered business class. Current-year turnover is not that base. The source quotations, URL, date and hash are in owners/GD/FIXES.md.
-/

namespace GdGlobal.Transfers
open TaxKernel TaxKernel.Global AmerCommon GdGlobal

def families : List Family := []

def absent : List Absent :=
  []

def notes : List String := []

def annualStampUnsupported (g : CanonGlobal) : List String :=
  when ((g.entity == .company && (g.company.turnover > 0 || g.company.profit > 0)) ||
    (g.entity == .household && g.household.adults.any (fun a => a.selfEmployment > 0)))
    "Annual stamp tax: not computed; Cap. 16A s. 5 uses preceding-year taxable gross receipts and s. 19 exemptions, which are not established by current-year business income or turnover"

def unsupported (_ : List String) (g : CanonGlobal) : List String := annualStampUnsupported g


end GdGlobal.Transfers
