import TrGlobal.MF
import TrGlobal.CxeConcepts
import TrTax.Historical
import TaxKernel.Global2

/-! Historical Turkey plan extension for the nc2 wage-line year gap. The composed 2025/2026 models are used as the
source of the 2025 family inventory and routed household; each family other than the historical 1.x wage line is
unknown (grade C) for 2022–2024. -/

namespace TrGlobal.Historical
open TaxKernel TaxKernel.Global

def pitEvidence (year : Nat) : String :=
  s!"GVK arts. 23(18), 63, 103 and 104; 5510 arts. 4(1)(a), 80–82; 4447 arts. 46, 49. Year-specific GİB and CSGB official sources, operative Turkish quotations, held-copy hashes, and conditions are recorded in global/household/nc2/FIXES.md."

def plan (year : Nat) : YearPlan :=
  { year := year,
    pit := .line (fun _ c => (TrTax.Historical.out year c).toJson) (pitEvidence year),
    families := fun _ => .unknown,
    absent := [],
    notes := [s!"Türkiye {year}: ordinary adult wages and employee social premiums are modelled from the year's wage tariff and monthly minimum-wage periods; non-wage PIT and unrelated global families remain grade C."],
    keepUnsupported := false,
    unsupported := fun _ g => TrTax.Historical.unsupported g.household }

def current : DatedModel :=
  TrGlobal.MF.householdConcepts (TrGlobal.CxeConcepts.wrapD TrGlobal.MF.dated)

def addHistorical (d : DatedModel) : DatedModel :=
  { d with years := d.years ++ [d.base.forYear (plan 2022), d.base.forYear (plan 2023), d.base.forYear (plan 2024)] }

def dated : DatedModel := addHistorical current

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard modelledYears dated.forYear == [2022, 2023, 2024, 2025, 2026]
#guard (dated.forYear 2025).map (·.year) == some "2025"
#guard (dated.forYear 2026).map (·.year) == some "2026"

end TrGlobal.Historical
