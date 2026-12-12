import CzGlobal.Y2026.PitLine
import TaxKernel.Keys

/-! # CZ 2026: guards of the values the tax-law monitor read (global/monitor, M1, 2026-11-23)

Each 2026 value is checked in 2026 and against its 2025 value (PATTERN.md section 7); each household guard is a
probe whose expected amount was computed by hand from the legal text (monitor/probes/cz.jsonl). -/

namespace CzGlobal.Y2026.Monitor
open TaxKernel TaxKernel.Global Lean

/-- An integer field of the first person of a PIT line's detail (0 when absent: no `get!` on line data). -/
def personInt (j : Json) (k : String) : Int :=
  match j.getObjValD TaxKernel.K.«detail».name |>.getObjValD TaxKernel.K.«persons».name with
  | .arr xs => match xs.toList.head? with
    | some p => match p.getObjValD k with
      | .num n => n.mantissa / (10 : Int) ^ n.exponent
      | _ => 0
    | none => 0
  | _ => 0

def adult (fields : List (String × Json)) : Json :=
  Json.mkObj [("id", "m1"), ("adults", Json.arr #[Json.mkObj (("age", toJson (40 : Nat)) :: fields)])]

-- cz.min_wage: 2026 22400, 2025 20800
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (CzTax26.yearP 2026).minWage == 22400 && (CzTax26.yearP 2025).minWage == 20800
-- cz.avg_wage: 2026 48967, 2025 46557
#guard (CzTax26.yearP 2026).avgWage == 48967 && (CzTax26.yearP 2025).avgWage == 46557
-- cz.dpp_limit: 2026 12000, 2025 11500
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard CzTax26.dppLimitY 2026 == 12000 && CzTax26.dppLimitY 2025 == 11500
-- cz.se_min_base_main: 2026 17139, 2025 16295
#guard CzTax26.seMinBaseMainY 2026 == 17139 && CzTax26.seMinBaseMainY 2025 == 16295
-- cz.se_min_base_side: 2026 5387, 2025 5122
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard CzTax26.seMinBaseSideY 2026 == 5387 && CzTax26.seMinBaseSideY 2025 == 5122
-- cz.se_health_min: 2026 24484, 2025 23279
#guard CzTax26.seHealthMinMonthlyY 2026 == 24484 && CzTax26.seHealthMinMonthlyY 2025 == 23279
-- cz.se_side_threshold: 2026 117521, 2025 111736
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard CzTax26.seSideThresholdY 2026 == 117521 && CzTax26.seSideThresholdY 2025 == 111736
-- cz.se_ss_ceiling: 2026 2350416, 2025 2234736
#guard CzTax26.seCeilingY 2026 == 2350416 && CzTax26.seCeilingY 2025 == 2234736
-- cz-avg-thr: ZDP § 16 odst. 1: 15 % × 36 × 48 967 = 15 % × 1 762 812 + 23 % × (2 000 000 − 1 762 812) = 318 975.04 → 318 976 (rounded up)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard personInt (pitLine26 [] (adult [("wages", (2000000 : Nat))])) "tax16" == 318976
#guard personInt (origLine [] (adult [("wages", (2000000 : Nat))])) "tax16" == 325916
-- cz-avg-ceiling-osvc: ZPSZ § 5b odst. 1, § 15a odst. 1, § 7 odst. 1 písm. e): min(55 % × 5 000 000, 48 × 48 967 = 2 350 416) × 29,2 % = 686 321.47 → 686 322
#guard personInt (pitLine26 [] (adult [("selfEmployment", (5000000 : Nat))])) "social_socialniPojisteni" == 686322
#guard personInt (origLine [] (adult [("selfEmployment", (5000000 : Nat))])) "social_socialniPojisteni" == 652543
-- cz-minwage-health: ZPVZP § 2, § 3 odst. 6 and 10, ZVZP § 9 odst. 2: a month of 10 000 pays ⅓ of 13,5 % (450) + 13,5 % × (22 400 − 10 000) = 1 674; × 12 = 25 488
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard personInt (pitLine26 [] (adult [("wages", (120000 : Nat))])) "health_zdravotniPojisteni" == 25488
#guard personInt (origLine [] (adult [("wages", (120000 : Nat))])) "health_zdravotniPojisteni" == 22896
-- cz-osvc-min-main: ZPSZ § 5b odst. 1, § 14 odst. 5, § 7 odst. 1 písm. e): max(55 % × 100 000 = 55 000, 12 × 17 139 = 205 668) × 29,2 % = 60 055.06 → 60 056
#guard personInt (pitLine26 [] (adult [("selfEmployment", (100000 : Nat))])) "social_socialniPojisteni" == 60056
#guard personInt (origLine [] (adult [("selfEmployment", (100000 : Nat))])) "social_socialniPojisteni" == 57098
-- cz-osvc-health-min: ZPVZP § 3a odst. 1, 2, § 2 odst. 1, 2: max(50 % × 100 000, 6 × 48 967 = 293 802) × 13,5 % = 39 663.27 → 39 664
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard personInt (pitLine26 [] (adult [("selfEmployment", (100000 : Nat))])) "health_zdravotniPojisteni" == 39664
#guard personInt (origLine [] (adult [("selfEmployment", (100000 : Nat))])) "health_zdravotniPojisteni" == 37712
-- cz-osvc-side-threshold: employee 7,1 % × 25 000 × 12 = 21 300; vedlejší OSVČ profit 115 000 < rozhodná částka 117 521 (zákon 155/1995 § 10 odst. 2) → OSVČ premium 0; total 21 300
#guard personInt (pitLine26 [] (adult [("wages", (300000 : Nat)), ("selfEmployment", (115000 : Nat))])) "social_socialniPojisteni" == 21300
#guard personInt (origLine [] (adult [("wages", (300000 : Nat)), ("selfEmployment", (115000 : Nat))])) "social_socialniPojisteni" == 39769

end CzGlobal.Y2026.Monitor
