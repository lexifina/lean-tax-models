import SyGlobal.Model
import TaxKernel.Global2

/-! # SY: 2026 year key
PIT, employee social insurance, and employer social insurance updated for 2026:
* Law 24/2003 arts. 66-73 as amended by LD 30/2023 arts. 4, 8, 17, 19-20 (canonical SYP = 100 x new SYP under
  Presidential Decree 293/2025 arts. 1, 3, 8);
* monthly exempt minimum 837,000 SYP (8,370 new SYP) Jan-Apr 2026 (Finance Decision 835/و of 24 Jun 2025; MoF Circular,
  SANA 20 Jul 2025) and 1,256,000 SYP (12,560 new SYP) May-Dec 2026 (Presidential Decree 67/2026 of 18 Mar 2026,
  effective 1 May 2026, CB Syria 2026 Q1 Legislation Guide p. 4);
* employee social insurance at 7 % with Jun-Dec 2026 insurable wage floor 1,256,000 SYP (12,560 new SYP) and ceiling
  21,140,000 SYP (211,400 new SYP) under Social Insurance Circular & Decision No. 1394 of 2026 (eff. 1 June 2026,
  SANA 16 May 2026);
* employer social insurance (OECD 2200) at 17.1 % total — 14 % old-age, invalidity and death (art. 53(1)(أ)),
  3 % work-injury (art. 19(آ)), and 0.1 % monthly reserve fee (art. 76) — under Social Insurance Law No. 92 of 1959
  as amended by Law No. 28 of 2014 (arts. 2(أولاً)(ب), 3(ج), 19(آ), 53(1)(أ), 72(ج), 73(أ), 76; official `taminat.gov.sy`
  consolidated text; in force in 2026 per Presidential Decree 29/2026) with Jun-Dec 2026 insurable wage floor
  1,256,000 SYP and ceiling 21,140,000 SYP (Decision 1394/2026).
Other families remain carried forward pending verification.
-/
namespace SyGlobal.Y2026
open TaxKernel TaxKernel.Global
def baseline : GlobalModel := SyGlobal.model
def pitEvidence2026 : String :=
  "Law 24/2003 arts. 66-73 & LD 30/2023 arts. 4, 8, 17, 19-20; Presidential Decree 293/2025 arts. 1, 3, 8 (100:1 unit); " ++
  "Finance Decision 835/و (24 Jun 2025) & Presidential Decree 67/2026 (eff. 1 May 2026, exempt minimum 837,000 Jan-Apr / 1,256,000 May-Dec SYP); " ++
  "Social Insurance Decision 1394/2026 (eff. 1 Jun 2026, insurable wage floor 1,256,000 and ceiling 21,140,000 SYP)"
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => (SyTax.country2026.computeWith args c).toJson) pitEvidence2026,
    families := fun _ => .same "carried forward, 2026 unverified (Y26 y26b): the 2025 rule is applied on the 2026 key; no 2026 official rule was read",
    extra := [SyGlobal.social2026],
    notes := ["SY 2026: PIT, employee SI (7 %), and employer SI (17.1 % = 14 % pension + 3 % work injury + 0.1 % reserve fee, Law 92/1959 as amended by Law 28/2014) updated (Presidential Decree 67/2026, SI Decision 1394/2026, canonical SYP = 100 x new SYP per Presidential Decree 293/2025); other families carried forward"],
    keepUnsupported := false,
    unsupported := fun _ g =>
      SyGlobal.consumptionUnsupported g ++ SyGlobal.corporateUnsupported g ++
      SyGlobal.capitalUnsupported g ++ SyGlobal.socialUnsupported2026 g ++ SyGlobal.payrollUnsupported g }
def model : GlobalModel := baseline.forYear plan
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard model.year == "2026"
#guard (baseline.families.filter plan.isUnknown).isEmpty
end SyGlobal.Y2026

namespace SyGlobal
open TaxKernel TaxKernel.Global
def dated : DatedModel := { base := Y2026.baseline, years := [Y2026.model] }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
theorem dated_base : dated.base = Y2026.baseline := rfl
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 Y2026.baseline args line :=
  DatedModel.line_2025 dated args line h
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard modelledYears dated.forYear == [2025, 2026]
end SyGlobal
