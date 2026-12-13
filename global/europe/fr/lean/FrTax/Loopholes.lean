import FrTax.Liquidation

/-!
# Loopholes: surprising outcomes of the rules as written (LOOPHOLES.md)

Each theorem states a finding of the loophole hunt about the model's own functions (`tableTax`, `cdhr`,
`compute`). Three kinds of proof:

* **`decide`** (kernel evaluation, no extra axiom) for statements about the scale functions on concrete numbers,
  including statements over every integer of a short range (`allIn`, kernel-checked with `decide +kernel`).
* **`omega`** for the general statements: the CDHR (every household, every amount) and the attachment band of
  section 5 (every taxable income of the band, `attach_costs_more_band_2025`).
* **`decide +kernel`** for statements about whole returns (`compute` on a `Decl`): a `Decl` holds its boxes in an
  association list, so the kernel evaluates `compute` itself; no compiler axiom (`#print axioms` below).

"Burden" is what the household pays on the return: net income tax (refunds negative), CEHR, CDHR, social levies
assessed on the return and the micro-entrepreneurs' flat levy (as harness/loop_lib.py).
Every concrete household here was also run through Mlang (the DGFiP's M code) and the DGFiP's production
simulator (runs/loop/sim.jsonl): same amounts paid or refunded.
-/

namespace FrTax.Loophole

open FrTax

/-- `f R` holds for every integer `R` in `[lo, lo + n)`. -/
def allIn (lo : Int) : Nat → (Int → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f lo && allIn (lo + 1) n f

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- `allIn` from a statement about every integer of the range. -/
theorem allIn_of_forall (lo : Int) (n : Nat) (f : Int → Bool)
    (h : ∀ R, lo ≤ R → R < lo + n → f R = true) : allIn lo n f = true := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih =>
    simp only [allIn, Bool.and_eq_true]
    exact ⟨h lo (Int.le_refl _) (by omega), ih (lo + 1) (fun R h1 h2 => h R (by omega) (by omega))⟩

/-- A return from its boxes. -/
def mk (y : Nat) (l : List (String × Int)) : Decl := Decl.ofPairs y l

/-- What the household pays on the return (refunds negative). -/
def burden (p : Params) (d : Decl) : Int :=
  let r := compute p d
  r.net + r.cehr + r.cdhr + r.social + flatLevyPaid d

/-! ## 1. A gift that pays for itself (art. 200 with the 61 € threshold of art. 1657, 1 bis)

Reductions come off before the 61 € test (BOI-IR-LIQ-20-20-40 § 60), so a household whose tax after the décote is
`t` between 61 € and 239 € can give `giftNeeded t` euros to an aid organisation (75 %, art. 200, 1 ter), bring the
tax under 61 € and pay nothing: the gift is always smaller than the tax it removes. -/

/-- The smallest gift at 75 % that brings a tax of `t` under 61 €. -/
def giftNeeded (t : Int) : Int := (4 * (t - 60)) / 3
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

/-- Inputs anchored in the in-force text: no model parameter; the statement's 61 € is CGI art. 1657, 1 bis (LEGIARTI000051219510, in force from 2025-02-16: "est inférieur à 61 €") and its 75 % art. 200, 1 ter (LEGIARTI000051200406: "porté à 75 %"), both saved in law/legi/ (DILA LEGI); `giftNeeded` and `pct` hold no legal figure. Checked by hand, A17. -/
theorem gift_cheaper_than_tax :
    allIn 61 179 (fun t => decide (giftNeeded t < t) && decide (t - pct 7500 (giftNeeded t) < 61)) = true := by
  decide +kernel

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- The 2025 case: a single person with a 19 600 € salary (taxable income 17 640 €) owes 67 €; a 9 € gift gives a
7 € reduction, the tax falls to 60 € and is not collected. Scale part.
Inputs anchored in the in-force text: `tableTax p2025` reads only `b1`-`b4`, `qfHalf`, `qfFirstChildSingle`, `qfCaseL`, `qfWidow`, `decSingle`, `decCouple` of `p2025` (`anchor_FrTax_p2025_bareme`, `anchor_FrTax_p2025_qf`, `anchor_FrTax_p2025_decote`) and the 11/30/41/45 % and 45,25 % written into `scaleTax`/`tableTax` (`anchor_FrTax_scaleTax_rates_2025`, `anchor_FrTax_tableTax_decote_2025`), CGI art. 197 as in force for income 2025; not `giftsAidMax` (the earlier line named it, but `tableTax` does not read it). The 75 % and 61 €: the statement's 61 € is CGI art. 1657, 1 bis (LEGIARTI000051219510, in force from 2025-02-16: "est inférieur à 61 €") and its 75 % art. 200, 1 ter (LEGIARTI000051200406: "porté à 75 %"), both saved in law/legi/ (DILA LEGI). Checked by hand, A17. -/
theorem gift_pays_2025_scale : tableTax p2025 0 4 17640 = 67 ∧ pct 7500 9 = 7 ∧ 67 - 7 < 61 := by decide

-- provenance: official-example (cited, unverified)
/-- The same household, whole return. Production simulator: 67 € to pay; with the gift "Impôt sur le revenu net
60 €", nothing to pay.
Inputs anchored in the in-force text (income 2025): `anchor_FrTax_p2025_bareme`, `anchor_FrTax_p2025_qf`, `anchor_FrTax_p2025_decote`, `anchor_FrTax_p2025_art83`, `anchor_FrTax_p2025_art158`, `anchor_FrTax_p2025_art157bis`, `anchor_FrTax_p2025_art196B`, `anchor_FrTax_scaleTax_rates_2025`, `anchor_FrTax_tableTax_decote_2025`, `anchor_FrTax_collect61_2025`, `anchor_FrTax_cehr_2025`, `anchor_FrTax_cdhr_2025`, `anchor_FrTax_socialLevies_2025`, `anchor_FrTax_giftsAid75_2025` (the 9 € gift is below either reading of the aid limit, so `giftsAidMax` does not bind) (`burden` = income tax + CEHR + CDHR + social levies; CGI as applicable to income 2025, DILA LEGI versions in fr/law/legi; the other reductions and credits of `compute` act on zero amounts here). Checked by hand, A19. -/
theorem gift_pays_2025 :
    burden p2025 (mk 2025 [("0AC", 1), ("0DA", 1980), ("1AJ", 19600)]) = 67 ∧
    burden p2025 (mk 2025 [("0AC", 1), ("0DA", 1980), ("1AJ", 19600), ("7UD", 9)]) = 0 := by
  decide +kernel

/-! ## 2. Refundable credits pay the uncollected tax (art. 199 sexdecies with art. 1657, 1 bis)

A tax under 61 € is not collected, but a credit is first imputed on it and only the excess is refunded
(BOI-IR-LIQ-20-20-40 § 90). A single person with a 19 500 € salary owes 54 €, not collected; 2 000 € of home help
earns a 1 000 € credit but a refund of 946 €. With a 15 000 € salary (no tax) the refund is 1 000 €. -/
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- Inputs anchored in the in-force text (income 2025): `anchor_FrTax_p2025_bareme`, `anchor_FrTax_p2025_qf`, `anchor_FrTax_p2025_decote`, `anchor_FrTax_p2025_art83`, `anchor_FrTax_p2025_art158`, `anchor_FrTax_p2025_art157bis`, `anchor_FrTax_p2025_art196B`, `anchor_FrTax_scaleTax_rates_2025`, `anchor_FrTax_tableTax_decote_2025`, `anchor_FrTax_collect61_2025`, `anchor_FrTax_cehr_2025`, `anchor_FrTax_cdhr_2025`, `anchor_FrTax_socialLevies_2025`, `anchor_FrTax_homeHelpCredit_2025` (art. 199 sexdecies, 4: the credit is imputed and the excess refunded) (`burden` = income tax + CEHR + CDHR + social levies; CGI as applicable to income 2025, DILA LEGI versions in fr/law/legi; the other reductions and credits of `compute` act on zero amounts here). Checked by hand, A19. -/
theorem credit_pays_uncollected_tax_2025 :
    burden p2025 (mk 2025 [("0AC", 1), ("0DA", 1980), ("1AJ", 19500)]) = 0 ∧
    burden p2025 (mk 2025 [("0AC", 1), ("0DA", 1980), ("1AJ", 19500), ("7DB", 2000)]) = -946 ∧
    burden p2025 (mk 2025 [("0AC", 1), ("0DA", 1980), ("1AJ", 15000), ("7DB", 2000)]) = -1000 := by
  decide +kernel

/-! ## 3. The 2025 CDHR takes back every reduction and credit it does not list (art. 224, III and IV, A, 2°)

The CDHR is `20 %` of the revenue (smoothed under 330 000 € / 660 000 €) less the income tax, the CEHR and fixed
amounts. Any reduction or credit that lowers the income tax used there (anything art. 224, IV, A, 2° does not add
back: for income 2025, gifts of art. 200, home help, care homes, school fees...) raises the CDHR by as much, as long
as the CDHR stays positive. General statement, every household and amount: -/

/-- The first amount of art. 224, III, 1° after the smoothing of V, as `cdhr` computes it. -/
def cdhrA (d : Decl) (r : Int) : Int :=
  let thr : Int := if d.couple then 500000 else 250000
  let a := pct 2000 r
  if r ≤ (if d.couple then 660000 else 330000) then min a (pct 8250 (r - thr)) else a
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

/-- Inputs anchored in the in-force text: the figures written into `cdhr` and restated in `cdhrA` (CGI art. 224, I, III and V as created by loi n° 2025-127 for income 2025: `anchor_FrTax_cdhr_2025`) and the 40 % of `cdhrBase` (art. 158, 3, 2°: `anchor_FrTax_cdhrBase_2025`); `dependants` only lists boxes. Checked by hand, A17. -/
theorem cdhr_eq (d : Decl) (rfr x ce : Int) (hy : d.year = 2025) :
    cdhr d rfr x ce = if cdhrBase d rfr ≤ (if d.couple then 500000 else 250000) then 0
      else pos (cdhrA d (cdhrBase d rfr) - (x + ce + (if d.couple then 12500 else 0) + 1500 * dependants d)) := by
  simp only [cdhr, cdhrA, hy, ne_eq, not_true_eq_false, ↓reduceIte]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **Neutralisation.** For income 2025, if a household pays CDHR with income tax `t` and with income tax `t'`, it
pays the same income tax + CDHR in both cases: a reduction or credit that turns `t` into `t'` is worth nothing.
Inputs anchored in the in-force text: the figures written into `cdhr` and restated in `cdhrA` (CGI art. 224, I, III and V as created by loi n° 2025-127 for income 2025: `anchor_FrTax_cdhr_2025`) and the 40 % of `cdhrBase` (art. 158, 3, 2°: `anchor_FrTax_cdhrBase_2025`); `dependants` only lists boxes. Checked by hand, A17. -/
theorem cdhr_neutral (d : Decl) (rfr t t' ce : Int) (hy : d.year = 2025)
    (h : 0 < cdhr d rfr t ce) (h' : 0 < cdhr d rfr t' ce) :
    t + cdhr d rfr t ce = t' + cdhr d rfr t' ce := by
  rw [cdhr_eq d rfr t ce hy] at h ⊢
  rw [cdhr_eq d rfr t' ce hy] at h' ⊢
  generalize cdhrA d (cdhrBase d rfr) = A at *
  generalize (if d.couple then (12500 : Int) else 0) = K at *
  generalize 1500 * dependants d = n at *
  by_cases hc : cdhrBase d rfr ≤ (if d.couple then 500000 else 250000)
  · simp only [hc, ↓reduceIte] at h
    omega
  · simp only [hc, ↓reduceIte, pos] at h h' ⊢
    omega

-- provenance: official-example (cited, unverified)
/-- The concrete case (production simulator: 63 525 € to pay in the three cases; the CDHR line moves from 21 251 € to
26 251 € and 22 815 €). A single person, salary 30 000 €, dividends 300 000 € under the flat tax: 10 000 € of home
help (credit 5 000 €) or 10 000 € of gifts (reduction 1 564 €, within 20 % of taxable income) save nothing. The
scale option (2OP), normally ruinous at this income, saves 1 333 € because the CDHR base leaves out the 40 %
dividend allowance (art. 224, II, 1°). -/
theorem cdhr_payer_2025 :
    let b : List (String × Int) := [("0AC", 1), ("0DA", 1980), ("1AJ", 30000), ("2DC", 300000), ("2BH", 300000)]
    burden p2025 (mk 2025 b) = 63525 ∧
    burden p2025 (mk 2025 (b ++ [("7DB", 10000)])) = 63525 ∧
    burden p2025 (mk 2025 (b ++ [("7UF", 10000)])) = 63525 ∧
    burden p2025 (mk 2025 (b ++ [("2OP", 1)])) = 62192 := by
  decide +kernel

/-! ## 4. A marginal rate above 100 % (art. 224, V with the social levies), income 2025

In the CDHR's smoothing band the income tax, CEHR and CDHR together take 82.5 % of each extra euro of revenue; on
investment income taxed at the flat rate whose social levies are assessed on the return (10.6 % CSG for income
2025, CRDS 0.5 %, solidarity levy 7.5 %: 18.6 %), each 1 000 € of dividends costs 1 011 €. -/

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- A single person living on dividends: every 1 000 € step from 298 000 € to 330 000 € costs 1 011 €.
Inputs anchored in the in-force text (income 2025): `anchor_FrTax_flatTax_2025`, `anchor_FrTax_socialLevies_2025`, `anchor_FrTax_socialLevies_crds_2025`, `anchor_FrTax_socialLevies_solidarite_2025`, `anchor_FrTax_cehr_2025`, `anchor_FrTax_cdhr_2025`, `anchor_FrTax_cdhrBase_2025`, `anchor_FrTax_p2025_bareme`, `anchor_FrTax_p2025_qf`, `anchor_FrTax_p2025_decote` (CGI art. 200 A, 1, B, 1° 12,8 %; CSS L136-8, I, 2° 10,6 % for income 2025 (LFSS 2026 NOTA), ordonnance 96-50 art. 19 0,5 %, CGI 235 ter 7,5 %; CGI 223 sexies and 224 (DILA LEGI versions in fr/law/legi); `burden` = income tax + CEHR + CDHR + social levies; no scale income here, so only the flat tax and the RFR-based levies act). Checked by hand, A19. -/
theorem emtr_over_100_single_2025 :
    (List.range 32).all (fun i =>
      let D : Int := 298000 + 1000 * (i : Int)
      burden p2025 (mk 2025 [("0AC", 1), ("0DA", 1980), ("2DC", D + 1000)])
        - burden p2025 (mk 2025 [("0AC", 1), ("0DA", 1980), ("2DC", D)]) = 1011) = true := by
  decide +kernel

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- A married couple: every 1 000 € step from 615 000 € to 660 000 € costs 1 011 €.
Inputs anchored in the in-force text (income 2025): `anchor_FrTax_flatTax_2025`, `anchor_FrTax_socialLevies_2025`, `anchor_FrTax_socialLevies_crds_2025`, `anchor_FrTax_socialLevies_solidarite_2025`, `anchor_FrTax_cehr_2025`, `anchor_FrTax_cdhr_2025`, `anchor_FrTax_cdhrBase_2025`, `anchor_FrTax_p2025_bareme`, `anchor_FrTax_p2025_qf`, `anchor_FrTax_p2025_decote` (CGI art. 200 A, 1, B, 1° 12,8 %; CSS L136-8, I, 2° 10,6 % for income 2025 (LFSS 2026 NOTA), ordonnance 96-50 art. 19 0,5 %, CGI 235 ter 7,5 %; CGI 223 sexies and 224 (DILA LEGI versions in fr/law/legi); `burden` = income tax + CEHR + CDHR + social levies; no scale income here, so only the flat tax and the RFR-based levies act). Checked by hand, A19. -/
theorem emtr_over_100_couple_2025 :
    (List.range 45).all (fun i =>
      let D : Int := 615000 + 1000 * (i : Int)
      burden p2025 (mk 2025 [("0AM", 1), ("0DA", 1980), ("0DB", 1980), ("2DC", D + 1000)])
        - burden p2025 (mk 2025 [("0AM", 1), ("0DA", 1980), ("0DB", 1980), ("2DC", D)]) = 1011) = true := by
  decide +kernel

-- provenance: official-example (cited, unverified)
/-- Production simulator on the first step: 97 050 € and 98 061 € to pay.
Inputs anchored in the in-force text (income 2025): `anchor_FrTax_flatTax_2025`, `anchor_FrTax_socialLevies_2025`, `anchor_FrTax_socialLevies_crds_2025`, `anchor_FrTax_socialLevies_solidarite_2025`, `anchor_FrTax_cehr_2025`, `anchor_FrTax_cdhr_2025`, `anchor_FrTax_cdhrBase_2025`, `anchor_FrTax_p2025_bareme`, `anchor_FrTax_p2025_qf`, `anchor_FrTax_p2025_decote` (single person living on dividends taxed at the flat rate: `burden` = flat tax + CEHR + CDHR + social levies; `giftsAidMax` is not read without gifts). Checked by hand, A19. -/
theorem emtr_example_2025 :
    burden p2025 (mk 2025 [("0AC", 1), ("0DA", 1980), ("2DC", 300000)]) = 97050 ∧
    burden p2025 (mk 2025 [("0AC", 1), ("0DA", 1980), ("2DC", 301000)]) = 98061 := by
  decide +kernel

/-! ## 5. An adult child: attaching costs more than deducting alimony (art. 6, 3; 196 B; 156, II, 2°)

A married couple with a minor child and a 20-year-old student. Attached, the student brings a half part (3 parts,
capped at 1 807 € per half part, art. 197, I, 2). Not attached, the parents deduct up to 6 855 € of alimony and the
student, taxed alone on it (after the 10 % allowance: 6 169 €), owes nothing. For every taxable income from
176 002 € to 369 999 € (income 2025) attaching costs at least 1 003 € more. -/
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

/-- Inputs anchored in the in-force text: `tableTax p2025` reads only `b1`-`b4`, `qfHalf`, `qfFirstChildSingle`, `qfCaseL`, `qfWidow`, `decSingle`, `decCouple` of `p2025` (`anchor_FrTax_p2025_bareme`, `anchor_FrTax_p2025_qf`, `anchor_FrTax_p2025_decote`) and the 11/30/41/45 % and 45,25 % written into `scaleTax`/`tableTax` (`anchor_FrTax_scaleTax_rates_2025`, `anchor_FrTax_tableTax_decote_2025`), CGI art. 197 as in force for income 2025; not `giftsAidMax` (the earlier line named it, but `tableTax` does not read it). Checked by hand, A17. -/
theorem student_alone_owes_nothing_2025 : tableTax p2025 0 4 6169 = 0 := by decide

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- Every taxable income `R` of the band [176 002, 370 000): the scale formula of `tableTax` unfolded, the band cut
where a slice of either return (2.5 or 3 parts, the 2 base parts of the cap) starts or ends, the slices and the
caps resolved on each piece and the rest left to `omega`; the first seven euros, where the margin is under one
euro of rounding, one by one.
Inputs anchored in the in-force text: `tableTax p2025` reads only `b1`-`b4`, `qfHalf`, `qfFirstChildSingle`, `qfCaseL`, `qfWidow`, `decSingle`, `decCouple` of `p2025` (`anchor_FrTax_p2025_bareme`, `anchor_FrTax_p2025_qf`, `anchor_FrTax_p2025_decote`) and the 11/30/41/45 % and 45,25 % written into `scaleTax`/`tableTax` (`anchor_FrTax_scaleTax_rates_2025`, `anchor_FrTax_tableTax_decote_2025`), CGI art. 197 as in force for income 2025; not `giftsAidMax` (the earlier line named it, but `tableTax` does not read it). The 6 855 € is `p2025.attached` (art. 196 B, art. 156, II, 2°: `anchor_FrTax_p2025_art196B`). Checked by hand, A17. -/
theorem attach_costs_more_band_2025 (R : Int) (h1 : 176002 ≤ R) (h2 : R < 370000) :
    tableTax p2025 4 10 (R - 6855) + 1003 ≤ tableTax p2025 4 12 R := by
  simp only [tableTax, scaleTax, rnd, pos, p2025, ↓reduceIte, Nat.reduceEqDiff, decide_false,
    Bool.false_and, Bool.false_eq_true, Int.reduceMul, Int.reduceAdd, Int.reduceSub]
  rcases (show R < 176009 ∨ (176009 ≤ R ∧ R < 218298) ∨ (218298 ≤ R ∧ R < 253731) ∨
      (253731 ≤ R ∧ R < 363834) ∨ 363834 ≤ R by omega) with h | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | h
  · rcases (show R = 176002 ∨ R = 176003 ∨ R = 176004 ∨ R = 176005 ∨ R = 176006 ∨ R = 176007 ∨ R = 176008 by
      omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  all_goals simp (disch := omega) only [Int.min_eq_left, Int.min_eq_right, Int.max_eq_left, Int.max_eq_right]
  all_goals omega

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- Every integer of [176 002, 200 002), as a kernel-evaluable statement (from the band theorem).
Inputs anchored in the in-force text: `tableTax p2025` reads only `b1`-`b4`, `qfHalf`, `qfFirstChildSingle`, `qfCaseL`, `qfWidow`, `decSingle`, `decCouple` of `p2025` (`anchor_FrTax_p2025_bareme`, `anchor_FrTax_p2025_qf`, `anchor_FrTax_p2025_decote`) and the 11/30/41/45 % and 45,25 % written into `scaleTax`/`tableTax` (`anchor_FrTax_scaleTax_rates_2025`, `anchor_FrTax_tableTax_decote_2025`), CGI art. 197 as in force for income 2025; not `giftsAidMax` (the earlier line named it, but `tableTax` does not read it). The 6 855 € is `p2025.attached` (art. 196 B, art. 156, II, 2°: `anchor_FrTax_p2025_art196B`). Checked by hand, A17. -/
theorem attach_costs_more_kernel_2025 :
    allIn 176002 24000 (fun R => decide (tableTax p2025 4 10 (R - 6855) + 1003 ≤ tableTax p2025 4 12 R)) = true :=
  allIn_of_forall _ _ _ fun R h1 h2 => decide_eq_true (attach_costs_more_band_2025 R h1 (by omega))

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- The whole band [176 002, 370 000) (from the band theorem).
Inputs anchored in the in-force text: `tableTax p2025` reads only `b1`-`b4`, `qfHalf`, `qfFirstChildSingle`, `qfCaseL`, `qfWidow`, `decSingle`, `decCouple` of `p2025` (`anchor_FrTax_p2025_bareme`, `anchor_FrTax_p2025_qf`, `anchor_FrTax_p2025_decote`) and the 11/30/41/45 % and 45,25 % written into `scaleTax`/`tableTax` (`anchor_FrTax_scaleTax_rates_2025`, `anchor_FrTax_tableTax_decote_2025`), CGI art. 197 as in force for income 2025; not `giftsAidMax` (the earlier line named it, but `tableTax` does not read it). The 6 855 € is `p2025.attached` (art. 196 B, art. 156, II, 2°: `anchor_FrTax_p2025_art196B`). Checked by hand, A17. -/
theorem attach_costs_more_2025 :
    allIn 176002 (370000 - 176002) (fun R => decide (tableTax p2025 4 10 (R - 6855) + 1003 ≤ tableTax p2025 4 12 R)) = true :=
  allIn_of_forall _ _ _ fun R h1 h2 => decide_eq_true (attach_costs_more_band_2025 R h1 (by omega))

-- provenance: official-example (cited, unverified)
/-- Production simulator, salaries 120 000 € + 80 000 €: attached 37 787 €; alimony 36 783 € + 0 € for the student.
Inputs anchored in the in-force text (income 2025): `anchor_FrTax_p2025_bareme`, `anchor_FrTax_p2025_qf`, `anchor_FrTax_p2025_decote`, `anchor_FrTax_p2025_art83`, `anchor_FrTax_p2025_art158`, `anchor_FrTax_p2025_art157bis`, `anchor_FrTax_p2025_art196B`, `anchor_FrTax_scaleTax_rates_2025`, `anchor_FrTax_tableTax_decote_2025`, `anchor_FrTax_collect61_2025`, `anchor_FrTax_cehr_2025`, `anchor_FrTax_cdhr_2025`, `anchor_FrTax_socialLevies_2025` (`burden` = income tax + CEHR + CDHR + social levies; CGI as applicable to income 2025, DILA LEGI versions in fr/law/legi; the other reductions and credits of `compute` act on zero amounts here). Checked by hand, A19. -/
theorem attach_example_2025 :
    burden p2025 (mk 2025 [("0AM", 1), ("0DA", 1975), ("0DB", 1975), ("0CF", 1), ("0DJ", 1), ("1AJ", 120000), ("1BJ", 80000)]) = 37787 ∧
    burden p2025 (mk 2025 [("0AM", 1), ("0DA", 1975), ("0DB", 1975), ("0CF", 1), ("6EL", 6855), ("1AJ", 120000), ("1BJ", 80000)]) = 36783 ∧
    burden p2025 (mk 2025 [("0AC", 1), ("0DA", 2005), ("1AO", 6855)]) = 0 := by
  decide +kernel

/-! ## 6. One more euro, 62 € less tax (art. 197 C rounding with art. 1657, 1 bis), income 2020

A couple with a child, salaries 12 500 € each, micro-entrepreneur services under the flat levy. The effective-rate
tax of art. 197 C is rounded twice (the tax on all income, then the share); one more euro of turnover lowers it by
1 €, from 62 € to 60 €, under the collection threshold. Production simulator: 62 € to pay, then 0 €. -/
-- provenance: official-example (cited, unverified)
/-- Inputs anchored in the in-force text (income 2020): `anchor_FrTax_p2020_bareme`, `anchor_FrTax_scaleTax_rates_2020`, `anchor_FrTax_p2020_qf`, `anchor_FrTax_p2020_decote`, `anchor_FrTax_decote_2020` (CGI art. 197 as written by loi n° 2020-1721), `anchor_FrTax_p2020_art83` (art. 83, 3°, amounts for income 2020), `anchor_FrTax_p2020_art158`, `anchor_FrTax_p2020_art157bis`, `anchor_FrTax_p2020_art196B`, `anchor_FrTax_flatLevyIncome_2020` (art. 50-0, 1: 50 %, at least 305 €), `anchor_FrTax_flatLevyPaid_2020` (art. 151-0, II, 2°: 1,7 %), `anchor_FrTax_collect61_2020` (art. 1657, 1 bis: 61 €) (DILA LEGI versions for income 2020 saved in law/legi/; reviewer A20, 2026-12-12). The taux effectif of art. 197 C adds no figure; the child's half part is capped by `qfHalf`; the record's gift, overtime and childcare caps and the CEHR thresholds are read but not exercised by this household; C2's `cut` was a name match. -/
theorem one_euro_less_tax_2020 :
    burden p2020 (mk 2020 [("0AM", 1), ("0DA", 1980), ("0DB", 1980), ("0CF", 1), ("1AJ", 12500), ("1BJ", 12500), ("5TB", 35753)]) = 670 ∧
    burden p2020 (mk 2020 [("0AM", 1), ("0DA", 1980), ("0DB", 1980), ("0CF", 1), ("1AJ", 12500), ("1BJ", 12500), ("5TB", 35754)]) = 608 ∧
    (compute p2020 (mk 2020 [("0AM", 1), ("0DA", 1980), ("0DB", 1980), ("0CF", 1), ("1AJ", 12500), ("1BJ", 12500), ("5TB", 35753)])).net = 62 ∧
    (compute p2020 (mk 2020 [("0AM", 1), ("0DA", 1980), ("0DB", 1980), ("0CF", 1), ("1AJ", 12500), ("1BJ", 12500), ("5TB", 35754)])).net = 0 := by
  decide +kernel

-- provenance: official-example (cited, unverified)
/-- Flat-levy income that is not taxed still removes the art. 157 bis allowance (tested on the total income for
the effective rate): a disabled single person, salary 25 000 €, one more euro of flat-levy turnover costs 108 €
(income 2023; production simulator 328 € then 436 €).
Inputs anchored in the in-force text (income 2023): `anchor_FrTax_p2023_bareme`, `anchor_FrTax_scaleTax_rates_2023`, `anchor_FrTax_p2023_qf`, `anchor_FrTax_p2023_decote`, `anchor_FrTax_decote_2023` (CGI art. 197 as written by loi n° 2023-1322), `anchor_FrTax_p2023_art83` (art. 83, 3°, amounts for income 2023), `anchor_FrTax_p2023_art158`, `anchor_FrTax_p2023_art157bis`, `anchor_FrTax_p2023_art196B`, `anchor_FrTax_flatLevyIncome_2023` (art. 50-0, 1: 50 %, at least 305 €), `anchor_FrTax_flatLevyPaid_2023` (art. 151-0, II, 2°: 1,7 %), `anchor_FrTax_collect61_2023` (art. 1657, 1 bis: 61 €) (DILA LEGI versions for income 2023 saved in law/legi/; reviewer A20, 2026-12-12). The taux effectif of art. 197 C adds no figure; the invalidity half part (art. 195, 1, c) and the art. 157 bis allowance are anchored above; the record's gift, overtime and childcare caps and the CEHR thresholds are read but not exercised by this household; C2's `cut` was a name match. -/
theorem flat_levy_removes_157bis_2023 :
    (compute p2023 (mk 2023 [("0AC", 1), ("0DA", 1980), ("0AP", 1), ("1AJ", 25000), ("5TB", 10341)])).net = 328 ∧
    (compute p2023 (mk 2023 [("0AC", 1), ("0DA", 1980), ("0AP", 1), ("1AJ", 25000), ("5TB", 10342)])).net = 436 := by
  decide +kernel

/-! ## 7. Marriage and separation -/

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- Two pensioners with 90 000 € each pay 1 819 € more married than single: the 10 % pension allowance is capped
per household (art. 158, 5, a: 4 439 €), not per pensioner. Production: 39 581 € vs 2 × 18 881 €.
Inputs anchored in the in-force text (income 2025): `anchor_FrTax_p2025_bareme`, `anchor_FrTax_p2025_qf`, `anchor_FrTax_p2025_decote`, `anchor_FrTax_p2025_art83`, `anchor_FrTax_p2025_art158`, `anchor_FrTax_p2025_art157bis`, `anchor_FrTax_p2025_art196B`, `anchor_FrTax_scaleTax_rates_2025`, `anchor_FrTax_tableTax_decote_2025`, `anchor_FrTax_collect61_2025`, `anchor_FrTax_cehr_2025`, `anchor_FrTax_cdhr_2025`, `anchor_FrTax_socialLevies_2025` (`burden` = income tax + CEHR + CDHR + social levies; CGI as applicable to income 2025, DILA LEGI versions in fr/law/legi; the other reductions and credits of `compute` act on zero amounts here). Checked by hand, A19. -/
theorem pensioners_marriage_penalty_2025 :
    burden p2025 (mk 2025 [("0AM", 1), ("0DA", 1950), ("0DB", 1950), ("1AS", 90000), ("1BS", 90000)])
      - 2 * burden p2025 (mk 2025 [("0AC", 1), ("0DA", 1950), ("1AS", 90000)]) = 1819 := by
  decide +kernel

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- Separated parents of two children in shared residence, each living alone (box T), pay 4 257 € less than as a
married couple (salaries 100 000 € and 50 000 €): each return's quarter parts are capped at 4 262 € (art. 197, I,
2, second paragraph) instead of 1 807 € per half part. Production: 23 094 € vs 16 439 € + 2 398 €.
Inputs anchored in the in-force text (income 2025): `anchor_FrTax_p2025_bareme`, `anchor_FrTax_p2025_qf`, `anchor_FrTax_p2025_decote`, `anchor_FrTax_p2025_art83`, `anchor_FrTax_p2025_art158`, `anchor_FrTax_p2025_art157bis`, `anchor_FrTax_p2025_art196B`, `anchor_FrTax_scaleTax_rates_2025`, `anchor_FrTax_tableTax_decote_2025`, `anchor_FrTax_collect61_2025`, `anchor_FrTax_cehr_2025`, `anchor_FrTax_cdhr_2025`, `anchor_FrTax_socialLevies_2025` (`burden` = income tax + CEHR + CDHR + social levies; CGI as applicable to income 2025, DILA LEGI versions in fr/law/legi; the other reductions and credits of `compute` act on zero amounts here). Checked by hand, A19. -/
theorem separation_bonus_2025 :
    burden p2025 (mk 2025 [("0AM", 1), ("0DA", 1980), ("0DB", 1980), ("0CF", 2), ("1AJ", 100000), ("1BJ", 50000)])
      - burden p2025 (mk 2025 [("0AD", 1), ("0DA", 1980), ("0BT", 1), ("0CH", 2), ("1AJ", 100000)])
      - burden p2025 (mk 2025 [("0AD", 1), ("0DA", 1980), ("0BT", 1), ("0CH", 2), ("1AJ", 50000)]) = 4257 := by
  decide +kernel

/-! ## 8. Actual expenses that cost more than the allowance (art. 83, 3° with art. 199 quater C) -/

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- Salary 40 000 €, union dues 400 €, actual expenses 4 200 € (200 € above the 10 % allowance) plus the dues:
claiming them costs 84 € more, because the 66 % union-dues credit is lost to whoever claims actual expenses.
Production: 3 640 € vs 3 724 € (Mlang refuses the second return, anomaly I00101).
Inputs anchored in the in-force text (income 2025): `anchor_FrTax_p2025_bareme`, `anchor_FrTax_p2025_qf`, `anchor_FrTax_p2025_decote`, `anchor_FrTax_p2025_art83`, `anchor_FrTax_p2025_art158`, `anchor_FrTax_p2025_art157bis`, `anchor_FrTax_p2025_art196B`, `anchor_FrTax_scaleTax_rates_2025`, `anchor_FrTax_tableTax_decote_2025`, `anchor_FrTax_collect61_2025`, `anchor_FrTax_cehr_2025`, `anchor_FrTax_cdhr_2025`, `anchor_FrTax_socialLevies_2025`, `anchor_FrTax_unionCredit_2025` (`burden` = income tax + CEHR + CDHR + social levies; CGI as applicable to income 2025, DILA LEGI versions in fr/law/legi; the other reductions and credits of `compute` act on zero amounts here). Checked by hand, A19. -/
theorem union_dues_trap_2025 :
    burden p2025 (mk 2025 [("0AC", 1), ("0DA", 1980), ("1AJ", 40000), ("7AC", 400)]) = 3640 ∧
    burden p2025 (mk 2025 [("0AC", 1), ("0DA", 1980), ("1AJ", 40000), ("7AC", 400), ("1AK", 4600)]) = 3724 := by
  decide +kernel

/-! ## Axioms -/
#print axioms gift_cheaper_than_tax
#print axioms gift_pays_2025_scale
#print axioms gift_pays_2025
#print axioms credit_pays_uncollected_tax_2025
#print axioms cdhr_neutral
#print axioms cdhr_payer_2025
#print axioms emtr_over_100_single_2025
#print axioms emtr_over_100_couple_2025
#print axioms emtr_example_2025
#print axioms student_alone_owes_nothing_2025
#print axioms attach_costs_more_band_2025
#print axioms attach_costs_more_kernel_2025
#print axioms attach_costs_more_2025
#print axioms attach_example_2025
#print axioms one_euro_less_tax_2020
#print axioms flat_levy_removes_157bis_2023
#print axioms pensioners_marriage_penalty_2025
#print axioms separation_bonus_2025
#print axioms union_dues_trap_2025

end FrTax.Loophole
