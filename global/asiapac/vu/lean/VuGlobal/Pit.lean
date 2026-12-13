import VuTax.Legacy
import TaxKernel.Global
import TaxKernel.WellFormed

/-! 2025 fix VU 2025-FIX-B17 (builder B17; research R20, errata "vu pit, 12"): the employee VNPF contribution is 4 % of
remuneration up to the December 2025 contribution; 6 % applies from the January 2026 contribution (VNPF Act Cap. 189 s. 25
(1A) inserted by Act No. 25 of 2025, Extraordinary Gazette No. 11 of 15.12.2025; VNPF press release: 8 % = 4 % + 4 % to
December 2025). The vendored 1.x code (VuTax/Basic.lean) read the 2026 consolidation and charges 6 %; it is not edited:
`out25` is its `out` (copied) with `vnpf25` (4 %). Legacy mode (no `--global`) is the 1.x program. -/
namespace VuGlobal
open TaxKernel VuTax

/-- 4 % employee share in 2025 (s. 25 (1) before Act 25 of 2025), floor VT 3,000 a month (s. 25 (2)). -/
def vnpf25 : Contribution := { name := "vnpf", sched := Schedule.flat 400, floor := vnpfFloor }

-- provenance: property (well-formedness of the parameter record)
theorem vnpf25_valid : TaxKernel.Contribution.wf vnpf25 = true := by decide

def out25 (c : HouseholdLine) : Out :=
  let s := sumInts (c.adults.map fun a => vnpf25.amount a.wages)
  Out.make c "VU" "VUV" 0 (employeeSocial := s)
    (detail := [Out.d "vnpf" s,
      Out.dStr "note" "no income tax act; VNPF Act Cap. 189 s. 25: 4 % employee share in 2025 (6 % from the January 2026 contribution, Act 25 of 2025), none in a month under VT 3,000"])

/-- The 1.x country with the 2025 employee rate of 4 % (2025 fix). -/
def country25 : Country := { VuTax.country with compute := out25, computeWith := fun _ c => out25 c }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vnpf25.amount 60000 == 2400
#guard VuTax.vnpf.amount 60000 == 3600
#guard vnpf25.amount 35999 == 0
#guard vnpf25.amount 36000 == 1440
end VuGlobal

namespace VuGlobal
open TaxKernel TaxKernel.Global Lean

/-- The 1.x model with the 2025 employee VNPF rate of 4 % (`ofCountry`; 2025 fix). -/
def base : GlobalModel := GlobalModel.ofCountry country25

/-- The 1.x income tax (income tax + surtaxes + local income tax) of a household: for stacking (`stackedTax`). -/
def pitOf (args : List String) (c : HouseholdLine) : Int := jsonIncomeTax (base.pit args c)

end VuGlobal
