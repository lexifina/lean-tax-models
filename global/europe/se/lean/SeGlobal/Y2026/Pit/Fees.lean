import SeGlobal.Y2026.Pit.Reductions

-- Copied from the vendored 1.x `SETax/Fees.lean` by y2026/tools/pit_copy.py (namespace SETax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# Fees on the income-tax return: allmän pensionsavgift, public service-avgift, begravningsavgift; egenavgifter

* Lag (1994:1744) om allmän pensionsavgift, 2-4 §§ (see `Params.pensionFee`). Income of employment and of other
  gainful work "var för sig avrundas till närmast lägre hundratal kronor" (3 §).
* Lag (2025:986) om public service, 5 kap. 3-5 §§, for fees from 2026-01-01:
  3 § payable by those who "vid beskattningsårets ingång har fyllt 18 år"; 4 § underlag = beskattningsbar
  förvärvsinkomst, "högst 1,42 gånger det inkomstbasbelopp" (Lag 2025:1448); 5 § "1 procent".
  -- Y2026 source/version/conditions: owners/SE/sources/MEDIA_FEE_YEAR_SCOPE.md.
* Begravningslagen (1990:1144) 9 kap. 1-3 §§: payable by everyone folkbokförd, "beräknas på grundval av den
  avgiftsskyldiges till kommunal inkomstskatt beskattningsbara förvärvsinkomst"; rate set by the huvudman
  (Stockholm: the municipality, 0,07 % in 2025).
* Socialavgiftslagen (2000:980) 3 kap.: egenavgifter on income from self-employment (28,97 % in 2025). Modelled in
  the steady state: the deduction for egenavgifter (IL 16 kap. 29 §) equals the year's egenavgifter, so with profit
  `P` before the deduction, `A = r·(P − A)`, i.e. `A = r·P/(1 + r)`. Lag (2023:748) 3 § provides the 7,5 %
  reduction when eligibility is declared; the schablonavdrag/återföring timing and other reliefs remain approximate or unmodelled.

Rounding of the fees in kronor: öretal dropped (SKV 433 avsnitt 7.6 "Öretal bortfaller efter uträkningen").
-/

namespace SETax26
open TaxKernel

/-- Allmän pensionsavgift on wages `w` and income of other gainful work `n` (each rounded down to hundreds). -/
def pensionFeeOn (p : Params) (w n : Int) : Int :=
  (pensionFee p).amount (toMultiple .down 100 (pos w) + toMultiple .down 100 (pos n))

/-- Public service-avgift, 2026: lag 2025:986, 5 kap. 3-5 §§ (lag 2025:1448). -/
def publicService (p : Params) (adult : Bool) (b : Int) : Int :=
  if adult then p.psRate * min (pos b) (p.psCapIbbMilli * p.ibb / 1000) / BP else 0

/-- Begravningsavgift (begravningslagen 9 kap. 3 §). -/
def begravningsavgift (p : Params) (b : Int) : Int :=
  match p.begravning100k with
  | some r => r * pos b / 100000
  | none => p.begravning * pos b / BP

/-- Egenavgifter in the steady state, `r·P/(1+r)`, öretal dropped. -/
def egenavgifter (age : Nat) (profit : Int) (year : Nat := 2025) (pensionOnlyContribution : Bool := false)
    (reductionEligible : Bool := false) : Int :=
  -- SAL 3:16: full general pension throughout the year, or
  -- "hel sjukersättning eller hel aktivitetsersättning ... någon del av beskattningsåret".
  -- Both-year condition inventory: owners/SE/sources/SICKNESS_STATUS.md.
  -- SKV 2025/2026: "ålderspensionsavgift med 10,21 procent"; sources/FULL_YEAR_PENSION.md.
  let r := if pensionOnlyContribution then 1021 else egenavgiftRate age year
  let p := pos profit
  let ordinary := r * p / (BP + r)
  -- Lag (2023:748) 3 §: 7,5 % of qualifying base above 40 000, at most 15 000;
  -- the full-rate branch remains above the 10,21 % pension floor. IL 16:29 timing is approximated.
  if !reductionEligible || r != 2897 then ordinary else
  let reduced := (r - 750) * p / (BP + r - 750)
  let reducedBase := p - reduced
  if reducedBase ≤ 40000 then ordinary
  else if reducedBase ≤ 200000 then reduced
  else (r * p - 15000 * BP) / (BP + r)

end SETax26

-- B5 statute tests: begin (kronor; expected values by arithmetic from the anchored rates and amounts (Anchors.lean) and the quoted provisions; not the model's output)
-- provenance: statute (socialavgiftslag (2000:980) 3 kap. 13 § "Egenavgifterna är 16,35 procent av avgiftsunderlaget" + lag (1994:1920) om allmän löneavgift 3 § 12,62 % = 28,97 %; 3 kap. 15 § (Lag 2022:889, from 2026-01-01): from 68 (2026, age at the year end; 67 in 2025) only ålderspensionsavgift 10,21 %; the avgifter are on the överskott after the avgift itself (IL 16:29), i.e. r x p / (1 + r), via anchor anchor_SETax26_egenavgiftRate_a): profit 1 000 000 kr at ages 40 / 67 / 68 in 2026, 67 in 2025
#guard SETax26.egenavgifter 40 1000000 2026 == 224625
#guard SETax26.egenavgifter 67 1000000 2026 == 224625
#guard SETax26.egenavgifter 68 1000000 2026 == 92641
#guard SETax26.egenavgifter 67 1000000 2025 == 92641
-- provenance: statute (SFB (2010:110) 15 kap. 3 §: barnbidrag "1 250 kronor i månaden för varje barn", via anchor anchor_SETax26_barnbidragMonth; 15 kap. 8 §: flerbarnstillägg 150 kr for the second child, 580 kr for the third, 1 010 kr for the fourth (in all 150 / 730 / 1 740 kr), via anchor anchor_SETax26_flerbarnstillaggMonth): a year with 1 / 2 / 3 / 4 children
#guard SETax26.barnbidragYear 1 == 15000
#guard SETax26.barnbidragYear 2 == 31800
#guard SETax26.barnbidragYear 3 == 53760
#guard SETax26.barnbidragYear 4 == 80880
-- B5 statute tests: end
