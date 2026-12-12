import FrGlobal.Y2026.Pit.Income

-- Copied from the vendored 1.x `FrTax/HighIncome.lean` by y2026/tools/pit_copy.py (namespace FrTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# Contributions on high incomes

* **CEHR**, CGI art. 223 sexies: 3 % of the revenu fiscal de référence between 250 000 € and 500 000 € (couples:
  500 000 € and 1 000 000 €), 4 % above. The smoothing of II (exceptional income against the two previous
  years) needs earlier years' RFR and is not modelled.
* **CDHR**, CGI art. 224 (income 2025 only, as created by loi n° 2025-127, art. 10; NOTA: "applicables à
  l'imposition des revenus de l'année 2025"): 20 % of the revenu of II, less the income tax, the CEHR, 12 500 €
  for a couple and 1 500 € per dependant (III, 2°). The version of IV, A, 2° that also adds back the reduction
  for gifts of art. 200 was inserted by loi n° 2026-103, art. 2, and applies only "à compter de l'imposition des
  revenus de l'année 2026" (NOTA): for income 2025 the gifts are not added back.
-/

namespace FrTax26

def cehr (d : Decl) (rfr : Int) : Int :=
  let (t1, t2) : Int × Int := if d.couple then (500000, 1000000) else (250000, 500000)
  pct 300 (pos (min rfr t2 - t1)) + pct 400 (pos (rfr - t2))

/-- The revenu of art. 224, II: the RFR less the allowances of 1417, IV, 1°, a bis other than 150-0 D (here
the 40 % allowance on dividends taxed at the scale, art. 158, 3, 2°). -/
def cdhrBase (d : Decl) (rfr : Int) : Int :=
  rfr - (if scaleOption d then pct 4000 (d.get "2DC") else 0)

/-- Dependants "au sens des articles 196 à 196 B": children in charge, in shared residence, attached, and
disabled people under the roof (0CF, 0CH, 0DJ, 0DN, 0CR); a child in shared residence counts in full (what M
does). -/
def dependants (d : Decl) : Int := d.sum ["0CF", "0CH", "0DJ", "0DN", "0CR"]

/-- `tax`: the income tax after reductions and the tax credits (other than the prepayments 2CK and the
conventions credit 2AB, which IV, A, 2° adds back), with the income tax at 19 % on property gains (art. 200 B,
box 3VZ) and the flat levies of art. 151-0 (prélèvements libératoires listed in 1417, IV, 1°, c). -/
def cdhr (d : Decl) (rfr tax cehrAmt : Int) : Int :=
  -- Y2026: CGI art. 224 as rewritten by loi 2026-103 art. 2 (III: "applicables à compter de l'imposition des revenus de
  -- l'année 2026", france-law HEAD): the CDHR applies to 2026 income; computed with the 2025 rule (flagged)
  if d.year ≠ 2025 ∧ d.year ≠ 2026 then 0 else
  let r0 := cdhrBase d rfr
  -- CGI art. 224 II, ninth paragraph (loi 2026-103 art. 2, france-law HEAD): "les revenus qui, par leur nature, ne sont
  -- pas susceptibles d'être recueillis annuellement et dont le montant dépasse la moyenne des revenus nets d'après
  -- lesquels le contribuable a été soumis à l'impôt sur le revenu au titre des trois dernières années sont retenus pour
  -- le quart de leur montant"; IV A 1°: the income tax "se rapportant" to them "est retenu pour le quart de son
  -- montant"; IV B 3°: likewise the CEHR. Inputs `exceptionalIncome` and `priorYearsNetIncome` (boxes XEX, XAV; both
  -- needed). The tax on that income is 12,8 % of it where it is a securities gain taxed at the flat rate, otherwise
  -- its share of the tax in proportion to the RFR; the CEHR on it is its share in proportion to the RFR.
  let e := if d.year = 2026 then min (d.get "XEX") (pos r0) else 0
  let q := decide (e > 0) && decide (e > d.get "XAV")
  let r := if q then r0 - (e - e / 4) else r0
  let share (x : Int) : Int := if rfr > 0 then min x (x * e / rfr) else 0
  let taxE := if !scaleOption d && e ≤ d.get "3VG" then min tax (pct 1280 e) else share tax
  let tax := if q then tax - (taxE - taxE / 4) else tax
  let cehrAmt := if q then cehrAmt - (share cehrAmt - share cehrAmt / 4) else cehrAmt
  let thr : Int := if d.couple then 500000 else 250000
  if r ≤ thr then 0 else
  let a := pct 2000 r
  let a := if r ≤ (if d.couple then 660000 else 330000) then min a (pct 8250 (r - thr)) else a
  pos (a - (tax + cehrAmt + (if d.couple then 12500 else 0) + 1500 * dependants d))

end FrTax26
