import RoTax.Basic

/-!
# Romania 2025: the findings, each proved on concrete households (see `FINDINGS.md` for the prose)

Monthly figures are lei per month of the art. 78 final monthly wage tax; `netM g base n young` is take-home pay for a
gross monthly wage `g`, contractual base salary `base`, `n` dependants, under 26 or not.
-/

namespace RoTax
open TaxKernel

def netM (g base : Int) (n : Nat) (young : Bool) : Int :=
  wageNet (law2025 1) { gross := g, baseWage := base, deps := n, young, schoolKids := 0 }

/-! ## F1: every one of the 40 steps of the art. 77 alin. (4) table costs more than the leu that crosses it -/

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- For every row boundary `salariul minim + 50 k` (k = 0..39), every number of dependants (0..4+) and under-26 or
not, one leu more gross pay gives less take-home pay: the marginal effective rate exceeds 100 % at 40 points.
Inputs anchored in the in-force text (2025): `anchor_RoTax_minWage2025`, `anchor_RoTax_untaxed_2025`, `anchor_RoTax_casRate`, `anchor_RoTax_cassRate`, `anchor_RoTax_taxRate`, `anchor_RoTax_dedBand`, `anchor_RoTax_deductionTable_2025`, `anchor_RoTax_young` (Codul fiscal as in force in 2025: legislatie.just.ro text of 2 May 2025; OUG nr. 156/2024 art. LXVI; the 2022 deduction table, 2022 and 2026 laws, gains and child-allowance parameters belong to other years or act on zero; school-child deduction 0 here). Checked by hand, A19. -/
theorem F1_step_metr_over_100 :
    (List.range 40).all (fun k => (List.range 5).all fun n => [false, true].all fun y =>
      decide (netM (minWage2025 + 50 * k + 1) (minWage2025 + 50 * k + 1) n y
        < netM (minWage2025 + 50 * k) (minWage2025 + 50 * k) n y)) = true := by decide

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- Inside a row the marginal rate is the ordinary 41,5 % (25 % + 10 % + 10 % of 65 %, up to rounding): e.g. from
4.101 to 4.150 lei, 49 lei more gross give 28 lei more net.
Inputs anchored in the in-force text (2025): `anchor_RoTax_minWage2025`, `anchor_RoTax_untaxed_2025`, `anchor_RoTax_casRate`, `anchor_RoTax_cassRate`, `anchor_RoTax_taxRate`, `anchor_RoTax_dedBand`, `anchor_RoTax_deductionTable_2025`, `anchor_RoTax_young` (Codul fiscal as in force in 2025: legislatie.just.ro text of 2 May 2025; OUG nr. 156/2024 art. LXVI; the 2022 deduction table, 2022 and 2026 laws, gains and child-allowance parameters belong to other years or act on zero; school-child deduction 0 here). Checked by hand, A19. -/
theorem F1_inside_row : netM 4150 4150 0 false - netM 4101 4101 0 false = 28 := by decide

/-! ## F2: the cliff at 2.001 lei above the minimum wage (parents, dependants, under-26s) -/

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- At 6.050 → 6.051 lei a month (minimum wage + 2.000 → + 2.001) the basic deduction disappears for anyone with a
dependant (the table's last row is still 5-25 %) and the 15 % under-26 deduction disappears: take-home pay falls by
19, 39, 60, 100 lei a month for 1, 2, 3, 4+ dependants; by 60 lei for an under-26 without dependants; by 161 lei for
an under-26 with 4 dependants.
Inputs anchored in the in-force text (2025): `anchor_RoTax_minWage2025`, `anchor_RoTax_untaxed_2025`, `anchor_RoTax_casRate`, `anchor_RoTax_cassRate`, `anchor_RoTax_taxRate`, `anchor_RoTax_dedBand`, `anchor_RoTax_deductionTable_2025`, `anchor_RoTax_young` (Codul fiscal as in force in 2025: legislatie.just.ro text of 2 May 2025; OUG nr. 156/2024 art. LXVI; the 2022 deduction table, 2022 and 2026 laws, gains and child-allowance parameters belong to other years or act on zero; school-child deduction 0 here). Checked by hand, A19. -/
theorem F2_cliff :
    (List.range 5).map (fun n => netM 6050 6050 n false - netM 6051 6051 n false) = [-1, 19, 39, 60, 100] ∧
    (List.range 5).map (fun n => netM 6050 6050 n true - netM 6051 6051 n true) = [60, 80, 100, 120, 161] := by
  decide

/-! ## F3: the OUG 156/2024 300 lei: a notch at 4.300 lei and at the first leu above the minimum base salary -/

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- Base salary at the minimum wage, gross 4.300 → 4.301 lei: −126 lei a month (−1.512 a year).
Inputs anchored in the in-force text (2025): `anchor_RoTax_minWage2025`, `anchor_RoTax_untaxed_2025`, `anchor_RoTax_casRate`, `anchor_RoTax_cassRate`, `anchor_RoTax_taxRate`, `anchor_RoTax_dedBand`, `anchor_RoTax_deductionTable_2025`, `anchor_RoTax_young` (Codul fiscal as in force in 2025: legislatie.just.ro text of 2 May 2025; OUG nr. 156/2024 art. LXVI; the 2022 deduction table, 2022 and 2026 laws, gains and child-allowance parameters belong to other years or act on zero; school-child deduction 0 here). Checked by hand, A19. -/
theorem F3_notch_4300 : netM 4300 4050 0 false - netM 4301 4050 0 false = 126 := by decide
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- A raise of the base salary from 4.050 to 4.051 lei: −125 lei a month (the base salary must rise to 4.279 lei, by 229 lei,
to leave the worker as well off).
Inputs anchored in the in-force text (2025): `anchor_RoTax_minWage2025`, `anchor_RoTax_untaxed_2025`, `anchor_RoTax_casRate`, `anchor_RoTax_cassRate`, `anchor_RoTax_taxRate`, `anchor_RoTax_dedBand`, `anchor_RoTax_deductionTable_2025`, `anchor_RoTax_young` (Codul fiscal as in force in 2025: legislatie.just.ro text of 2 May 2025; OUG nr. 156/2024 art. LXVI; the 2022 deduction table, 2022 and 2026 laws, gains and child-allowance parameters belong to other years or act on zero; school-child deduction 0 here). Checked by hand, A19. -/
theorem F3_notch_base : netM 4050 4050 0 false - netM 4051 4051 0 false = 125 := by decide
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- Inputs anchored in the in-force text (2025): `anchor_RoTax_minWage2025`, `anchor_RoTax_untaxed_2025`, `anchor_RoTax_casRate`, `anchor_RoTax_cassRate`, `anchor_RoTax_taxRate`, `anchor_RoTax_dedBand`, `anchor_RoTax_deductionTable_2025`, `anchor_RoTax_young` (Codul fiscal as in force in 2025: legislatie.just.ro text of 2 May 2025; OUG nr. 156/2024 art. LXVI; the 2022 deduction table, 2022 and 2026 laws, gains and child-allowance parameters belong to other years or act on zero; school-child deduction 0 here). Checked by hand, A19. -/
theorem F3_break_even : netM 4278 4278 0 false < netM 4050 4050 0 false ∧ netM 4050 4050 0 false ≤ netM 4279 4279 0 false := by
  decide

/-! ## F4: the dependent spouse test (20 % of the minimum wage) is a cross-person notch -/

def coupleCanon (spouseWages : Int) : HouseholdLine :=
  { id := "F4", adults := [{ wages := 48600 }, { wages := spouseWages }], married := true, children := [{ age := 8 }] }

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- Earner at the minimum wage, one child; the spouse earns 810 lei a month (a dependant) or 811 (not): 12 lei more a
year for the spouse cost the household 252 lei of tax (240 before the model rounded the base half down, i.e. the
combined deduction half up: art. 77 alin. (2), HG 1/2016 titlul IV pct. 4).
Inputs anchored in the in-force text (2025): `anchor_RoTax_minWage2025`, `anchor_RoTax_untaxed_2025`, `anchor_RoTax_casRate`, `anchor_RoTax_cassRate`, `anchor_RoTax_taxRate`, `anchor_RoTax_dedBand`, `anchor_RoTax_deductionTable_2025`, `anchor_RoTax_young`, `anchor_RoTax_dependantPct`, `anchor_RoTax_minorAge` (Codul fiscal as in force in 2025: legislatie.just.ro text of 2 May 2025; OUG nr. 156/2024 art. LXVI; the 2022 deduction table, 2022 and 2026 laws, gains and child-allowance parameters belong to other years or act on zero; school-child deduction 0 here). Checked by hand, A19. -/
theorem F4_spouse_notch :
    (out (coupleCanon 9732)).incomeTax - (out (coupleCanon 9720)).incomeTax = 252 := by decide +kernel

/-! ## F5: CASS on investment income in three bands with a cap (art. 170 alin. (2)-(4)) -/

def divCass (d : Int) : Int := (investment {} { dividends := d }).2.2.2

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- Dividends of 26.999 lei: no CASS; 27.000 lei (24.300 after the 10 % tax = 6 minimum wages): 2.430 lei. Likewise at
54.000 (+2.430) and 108.000 (+4.860).
Inputs anchored in the in-force text: `anchor_RoTax_minWage2025`, `anchor_RoTax_dividendRate2025`, `anchor_RoTax_cassRate`,
`anchor_RoTax_invCassBase_2025`, `anchor_RoTax_interestRate_2025` (texts in force in 2025, the RoTax year: HG 1.506/2024, Codul fiscal
art. 97 (1), (7), 156, 170 (3); `divCass` reads these through the `Opts` defaults; gains and rent are 0, so their rates do not enter). -/
theorem F5_notches : [26999, 27000, 53999, 54000, 107999, 108000].map divCass = [0, 2430, 2430, 4860, 4860, 9720] := by
  decide

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- art. 170 alin. (3) lit. c): at or above 24 minimum wages the base is 24 minimum wages. -/
theorem invCassBase_top (mw inc : Int) (h : 24 * mw ≤ inc) : invCassBase mw inc = 24 * mw := by
  unfold invCassBase; simp [h]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- Above 108.000 lei of dividends the CASS is a fixed 9.720 lei for any amount: the marginal CASS rate is 0, so the
average CASS rate falls towards 0 (regressive cap). Proved for all amounts.
Inputs anchored in the in-force text: `anchor_RoTax_minWage2025`, `anchor_RoTax_dividendRate2025`, `anchor_RoTax_cassRate`,
`anchor_RoTax_invCassBase_2025`, `anchor_RoTax_interestRate_2025` (texts in force in 2025, the RoTax year: HG 1.506/2024, Codul fiscal
art. 97 (1), (7), 156, 170 (3); `divCass` reads these through the `Opts` defaults; gains and rent are 0, so their rates do not enter). -/

theorem F5_cap (d : Int) (h : 108000 ≤ d) : divCass d = 9720 := by
  simp only [divCass, investment]
  rw [invCassBase_top]
  · decide
  · simp only [pctIncomeYear, pctOf, divR, pos, BP, minWage2025, interestRate, dividendRate2025, rentForfeit]; omega

/-! ## F6: splitting dividends with a spouse, or across years, below the 6-minimum-wage threshold -/

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- 53.998 lei of dividends in one hand: 2.430 lei CASS; split 26.999 + 26.999 between spouses (or two years): 0.
Inputs anchored in the in-force text: `anchor_RoTax_minWage2025`, `anchor_RoTax_dividendRate2025`, `anchor_RoTax_cassRate`,
`anchor_RoTax_invCassBase_2025`, `anchor_RoTax_interestRate_2025` (texts in force in 2025, the RoTax year: HG 1.506/2024, Codul fiscal
art. 97 (1), (7), 156, 170 (3); `divCass` reads these through the `Opts` defaults; gains and rent are 0, so their rates do not enter). -/
theorem F6_split : divCass 53998 = 2430 ∧ divCass 26999 + divCass 26999 = 0 := by decide

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- But above the cap splitting doubles the CASS: 400.000 lei in one hand pay 9.720; split, 19.440.
Inputs anchored in the in-force text: `anchor_RoTax_minWage2025`, `anchor_RoTax_dividendRate2025`, `anchor_RoTax_cassRate`,
`anchor_RoTax_invCassBase_2025`, `anchor_RoTax_interestRate_2025` (texts in force in 2025, the RoTax year: HG 1.506/2024, Codul fiscal
art. 97 (1), (7), 156, 170 (3); `divCass` reads these through the `Opts` defaults; gains and rent are 0, so their rates do not enter). -/
theorem F6_split_high : divCass 400000 = 9720 ∧ divCass 200000 + divCass 200000 = 19440 := by decide

/-! ## F7: timing: dividends distributed in 2025 (10 %) instead of 2026 (16 %) -/
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

/-- Inputs anchored in the in-force text: `anchor_RoTax_dividendRate2024`, `anchor_RoTax_dividendRate2025`, `anchor_RoTax_dividendRate2026`
(Codul fiscal art. 97 (7) as in force in 2024, 2025 and 2026; `investment` reads the rate and, through the `Opts` defaults, the
year's rounding; the other inputs are 0 or do not enter the tax `.1`). -/
theorem F7_timing : (investment {} { dividends := 100000 }).1 = 10000 ∧
    (investment { divRate := dividendRate2026 } { dividends := 100000 }).1 = 16000 ∧
    (investment { divRate := dividendRate2024 } { dividends := 100000 }).1 = 8000 := by decide

/-! ## F8: independent activities: the 12-minimum-wage CAS notch (art. 148) -/

def pfaNet (se : Int) (exempt : Bool) : Int := let (a, b, c) := pfa minWage2025 se exempt; se - a - b - c

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- Net income 48.599 → 48.600 lei (12 minimum wages): CAS of 12.150 lei becomes due; take-home falls by 10.934 lei.
At 24 minimum wages (97.200) the CAS base doubles: −12.150 + 1.215 of tax relief.
Inputs anchored in the in-force text: `anchor_RoTax_minWage2025`, `anchor_RoTax_casRate`, `anchor_RoTax_cassRate`, `anchor_RoTax_taxRate`,
`anchor_RoTax_casPfaBands_2025`, `anchor_RoTax_cassPfaCap_2025`, `anchor_RoTax_cassPfaFloor_2025` (Codul fiscal art. 148 (2), 170 (1), 174 (6)
as in force in 2025; the floor is not applied here: `exemptTopUp` is true). -/
theorem F8_cas_notch : pfaNet 48599 true - pfaNet 48600 true = 10934 ∧
    pfaNet 97199 true - pfaNet 97200 true = 10934 := by decide

/-! ## F9: pensions month by month in 2025 (CASS from August, art. 157^6) -/

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- A pension of 5.000 lei a month: January-July 200 lei tax a month; August-December 200 lei CASS and 180 lei tax:
2025 totals CASS 1.000, tax 2.300 (a full year under the new rule would be 2.400 + 2.160).
Inputs anchored in the in-force text: `anchor_RoTax_pensionAllow`, `anchor_RoTax_pensionCassBase_2025`, `anchor_RoTax_pensionCassFirstMonth_2025`,
`anchor_RoTax_cassRate`, `anchor_RoTax_taxRate` (Codul fiscal art. 100 (1), 157^6 and Legea nr. 141/2025 art. VII (1) e) as in force in 2025). -/
theorem F9_pension_2025 : pensionYear 60000 = (1000, 2300) := by decide

/-! ## F10: owner-manager: PFA (sistem real) overtakes micro-enterprise + minimum salary + dividends -/

/-- Micro-enterprise with revenue = profit `p` (art. 51: 1 % up to 60.000 EUR = 298.446 lei at the BNR rate of
31.12.2024, 3 % above), the owner employed at the minimum wage (art. 47 alin. (1) lit. g); CAM 2,25 %, art. 220^3, not
on the 300 lei), the rest paid out as 2025 dividends (10 % + CASS bands). Owner's take-home. -/
def microRoute (p : Int) : Int :=
  let wage := 12 * minWage2025
  let cam := pctOf camRate2025 (wage - 12 * untaxed2025)
  let rate := if p ≤ microThresholdLei2025 then microLow else microHigh
  let d := p - wage - cam - pctOf rate p
  let w := wageYear law2025 wage (fun _ => minWage2025) 0 false 0
  let (it, _, _, cc) := investment {} { dividends := d }
  wage + d - w.cas - w.cass - w.tax - it - cc

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- At 400.000 lei of profit the micro route leaves more; at 1.000.000 lei the PFA does (CAS capped at 24 and CASS at 60
minimum wages, art. 148 and 170 alin. (1), against 3 % of revenue + 10 % of dividends).
Inputs anchored in the in-force text (2025): `anchor_RoTax_camRate2025` (CAM 2,25 %, Codul fiscal art. 220^3), `anchor_RoTax_microThresholdLei2025` (the 1 % / 3 % switch at 60 000 EUR, art. 51 (1) b) pct. 1, converted by art. 52 (5) at the BNR rate of 31.12.2024, 4,9741 lei: 298 446 lei), and `anchor_RoTax_micro_2025`, `anchor_RoTax_minWage2025`, `anchor_RoTax_untaxed_2025`, `anchor_RoTax_casRate`, `anchor_RoTax_cassRate`, `anchor_RoTax_taxRate`, `anchor_RoTax_dividendRate2025`, `anchor_RoTax_invCassBase_2025`, `anchor_RoTax_casPfaBands_2025`, `anchor_RoTax_casPfaHigh_2025`, `anchor_RoTax_cassPfaCap_2025`, `anchor_RoTax_cassPfaFloor_2025`, `anchor_RoTax_deductionTable_2025`.
2025 law. Under the 2026 text the 3 % micro rate is repealed (Codul fiscal art. 51 (1) as amended by OUG 89/2025, in force 1.1.2026: 1 % only; art. 47 (1) c): revenue up to 100 000 EUR), so the micro route as modelled here (3 % above 60 000 EUR, a micro at 1 000 000 lei) does not exist in 2026; not re-evaluated on 2026 law (A3, 2026-12-11). -/
theorem F10_crossover : pfaNet 400000 false < microRoute 400000 ∧ microRoute 1000000 < pfaNet 1000000 false := by
  decide

end RoTax
