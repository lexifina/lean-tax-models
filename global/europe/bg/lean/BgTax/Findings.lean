import BgTax.Theorems

/-!
# The findings of `FINDINGS.md`, each proved on concrete households (`decide +kernel`: Lean's kernel evaluates the model, no compiler in the trusted base)

Amounts in stotinki. `hh` builds a canonical household; `burden` = income tax + employee contributions − benefits.
-/

namespace BgTax.Findings
open TaxKernel BgTax

def hh (ws : List Int) (kids : List Nat := []) (se : Int := 0) (married := true) : HouseholdLine :=
  { id := "f", adults := ws.map fun w => { wages := w, selfEmployment := se }, married := married && ws.length == 2,
    children := kids.map fun a => { age := a } }

def burden (c : HouseholdLine) : Int := let o := out c; o.incomeTax + o.employeeSocial - o.benefits

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- F5 (notch): single parent, two children: 10 лв. more gross wage at 30 960 лв. costs 784.29 лв. of net income
(the whole 80 % allowance for April-December, 9 × 88 лв., less the 10 лв.'s own taxes).
Rests on model parameters `pitRate`, `eeHealth`, not yet anchored in the in-force text (ЗДДФЛ чл. 48 / чл. 29 and the ЗЗО чл. 40 health split: no official consolidated text reachable; Global law bulgaria-law holds ЗДДФЛ only as enacted in 2006 and no ЗЗО; nap.bg answers a bot challenge, not bypassed); anchored: `anchor_BgTax_eePension1960_2025`, `anchor_BgTax_pensionIncrease_2025`, `anchor_BgTax_eeGim_2025`, `anchor_BgTax_eeUnemployment_2025`, `anchor_BgTax_eeUpf_2025` (КСО чл. 6 ал. 1 т. 4-6, ал. 3 т. 7 и 9 а), чл. 157 ал. 3 т. 1: NSSI consolidated text via Global law bulgaria-law; reviewer A20, 2026-12-12), `anchor_BgTax_insurable_2025`, `anchor_BgTax_allowance_2025`, `anchor_BgTax_allowancePartRate_2025`, `anchor_BgTax_childRelief_2025`, `anchor_BgTax_minWage_2025`. (the 2025 budget acts are anchored) -/
theorem F5_single_parent_notch :
    (30970 * LEV - burden (hh [30970] [6, 11])) - (30960 * LEV - burden (hh [30960] [6, 11])) = -78429 := by
  decide +kernel

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- F6 (ceiling): above 48 420 лв. a year, 1 000 лв. more wage costs exactly 100 лв. (10 %); below, 223.98 лв. (13.78 % + 10 % of the rest, per-month rounding)
Rests on model parameters `pitRate`, `eeHealth`, not yet anchored in the in-force text (ЗДДФЛ чл. 48 / чл. 29 and the ЗЗО чл. 40 health split: no official consolidated text reachable; Global law bulgaria-law holds ЗДДФЛ only as enacted in 2006 and no ЗЗО; nap.bg answers a bot challenge, not bypassed); anchored: `anchor_BgTax_eePension1960_2025`, `anchor_BgTax_pensionIncrease_2025`, `anchor_BgTax_eeGim_2025`, `anchor_BgTax_eeUnemployment_2025`, `anchor_BgTax_eeUpf_2025` (КСО чл. 6 ал. 1 т. 4-6, ал. 3 т. 7 и 9 а), чл. 157 ал. 3 т. 1: NSSI consolidated text via Global law bulgaria-law; reviewer A20, 2026-12-12), `anchor_BgTax_insurable_2025`. (the 2025 budget acts are anchored) -/
theorem F6_above_ceiling : burden (hh [61000]) - burden (hh [60000]) = 100 * LEV := by decide +kernel
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- Rests on model parameters `pitRate`, `eeHealth`, not yet anchored in the in-force text (ЗДДФЛ чл. 48 / чл. 29 and the ЗЗО чл. 40 health split: no official consolidated text reachable; Global law bulgaria-law holds ЗДДФЛ only as enacted in 2006 and no ЗЗО; nap.bg answers a bot challenge, not bypassed); anchored: `anchor_BgTax_eePension1960_2025`, `anchor_BgTax_pensionIncrease_2025`, `anchor_BgTax_eeGim_2025`, `anchor_BgTax_eeUnemployment_2025`, `anchor_BgTax_eeUpf_2025` (КСО чл. 6 ал. 1 т. 4-6, ал. 3 т. 7 и 9 а), чл. 157 ал. 3 т. 1: NSSI consolidated text via Global law bulgaria-law; reviewer A20, 2026-12-12), `anchor_BgTax_insurable_2025`. (the 2025 budget acts are anchored) -/
theorem F6_below_ceiling : burden (hh [21000]) - burden (hh [20000]) = 22398 := by decide +kernel

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- F8 (anti-splitting): a couple with 120 000 лв. of wages pays 6 005.02 лв. less when one spouse earns the whole amount
than when each earns 60 000 лв. (each has its own contribution ceiling; the 10 % tax is indifferent).
Rests on model parameters `pitRate`, `eeHealth`, not yet anchored in the in-force text (ЗДДФЛ чл. 48 / чл. 29 and the ЗЗО чл. 40 health split: no official consolidated text reachable; Global law bulgaria-law holds ЗДДФЛ only as enacted in 2006 and no ЗЗО; nap.bg answers a bot challenge, not bypassed); anchored: `anchor_BgTax_eePension1960_2025`, `anchor_BgTax_pensionIncrease_2025`, `anchor_BgTax_eeGim_2025`, `anchor_BgTax_eeUnemployment_2025`, `anchor_BgTax_eeUpf_2025` (КСО чл. 6 ал. 1 т. 4-6, ал. 3 т. 7 и 9 а), чл. 157 ал. 3 т. 1: NSSI consolidated text via Global law bulgaria-law; reviewer A20, 2026-12-12), `anchor_BgTax_insurable_2025`. (the 2025 budget acts are anchored) -/
theorem F8_concentrate : burden (hh [60000, 60000]) - burden (hh [120000, 0]) = 600502 := by decide +kernel

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- F9 (second income above the ceiling): 12 000 лв. more as a civil contract / free profession (25 % statutory
expenses, no contribution room left) costs 900 лв.; as employment 1 200 лв.
Rests on model parameters `pitRate`, `eeHealth`, `freelanceExpenseRate`, not yet anchored in the in-force text (ЗДДФЛ чл. 48 / чл. 29 and the ЗЗО чл. 40 health split: no official consolidated text reachable; Global law bulgaria-law holds ЗДДФЛ only as enacted in 2006 and no ЗЗО; nap.bg answers a bot challenge, not bypassed); anchored: `anchor_BgTax_eePension1960_2025`, `anchor_BgTax_pensionIncrease_2025`, `anchor_BgTax_eeGim_2025`, `anchor_BgTax_eeUnemployment_2025`, `anchor_BgTax_eeUpf_2025` (КСО чл. 6 ал. 1 т. 4-6, ал. 3 т. 7 и 9 а), чл. 157 ал. 3 т. 1: NSSI consolidated text via Global law bulgaria-law; reviewer A20, 2026-12-12), `anchor_BgTax_insurable_2025`. (the 2025 budget acts are anchored) -/
theorem F9_civil : burden (hh [60000] (se := 12000)) - burden (hh [60000]) = 900 * LEV := by decide +kernel
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- Rests on model parameters `pitRate`, `eeHealth`, not yet anchored in the in-force text (ЗДДФЛ чл. 48 / чл. 29 and the ЗЗО чл. 40 health split: no official consolidated text reachable; Global law bulgaria-law holds ЗДДФЛ only as enacted in 2006 and no ЗЗО; nap.bg answers a bot challenge, not bypassed); anchored: `anchor_BgTax_eePension1960_2025`, `anchor_BgTax_pensionIncrease_2025`, `anchor_BgTax_eeGim_2025`, `anchor_BgTax_eeUnemployment_2025`, `anchor_BgTax_eeUpf_2025` (КСО чл. 6 ал. 1 т. 4-6, ал. 3 т. 7 и 9 а), чл. 157 ал. 3 т. 1: NSSI consolidated text via Global law bulgaria-law; reviewer A20, 2026-12-12), `anchor_BgTax_insurable_2025`. (the 2025 budget acts are anchored) -/
theorem F9_employment : burden (hh [72000]) - burden (hh [60000]) = 1200 * LEV := by decide +kernel

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- F11 (self-insured minimum): the first lev of registered free-profession income costs 3 472.78 лв. of
contributions (27.8 % of the 12 492 лв. annual minimum base).
Inputs anchored in the in-force text (2025): `anchor_BgTax_sePension1960_2025`, `anchor_BgTax_pensionIncrease_2025` (КСО чл. 6 ал. 3 т. 9 а) 12,8 % + ал. 1 т. 4 two increases of 1 point), `anchor_BgTax_seUpf_2025` (чл. 157 ал. 1 т. 1 в) 5 %, ал. 5) (NSSI consolidated text via Global law bulgaria-law; reviewer A20, 2026-12-12), `anchor_BgTax_insurable_2025`, `anchor_BgTax_seHealth_2025`. -/
theorem F11_first_lev : (out (hh [0] (se := 1))).employeeSocial = 347278 := by decide +kernel

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- F12 (family test by address): unmarried parents earning 22 500 лв. each with two children: registered at one
current address the allowance is the school grant only (300 лв.); the parent at a separate address with the
children receives the full allowance (1 320 лв.) and the grant.
Inputs anchored in the in-force text (2025): `anchor_BgTax_allowance_2025`, `anchor_BgTax_allowancePartRate_2025`, `anchor_BgTax_schoolGrant_2025` (ЗДБРБ 2025 чл. 64; the income test uses gross taxable income, ЗСПД § 1 т. 2 ДР, so no tax or contribution rate enters; the school grant is paid in both cases). Checked by hand, A19. -/
theorem F12_separate_address :
    (out (hh [22500] [8, 12])).benefits - (out (hh [22500, 22500] [8, 12] (married := false))).benefits
      = 1320 * LEV := by decide +kernel

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- F3 (statute): the codified child relief is a thirtieth of the amount actually granted for 2025. -/
theorem F3_relief : childRelief 2 = 30 * childReliefCodified 2 := childRelief_30x 2

end BgTax.Findings
