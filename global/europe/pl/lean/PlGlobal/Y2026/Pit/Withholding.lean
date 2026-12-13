import PlGlobal.Y2026.Pit.Household

-- Copied from the vendored 1.x `PlTax/Withholding.lean` by y2026/tools/pit_copy.py (namespace PlTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# Advances withheld by the employer, PIT art. 32, against the annual tax

art. 32 ust. 2: "12 % dochodu uzyskanego w danym miesiącu" while the income from that payer since January does not
exceed 120 000 zł, 32 % above; ust. 4: income = pay less the monthly costs of art. 22 ust. 2 pkt 1 (250 zł) or pkt 3
(300 zł) and the social contributions withheld that month; art. 31/32 with the PIT-2 statement (art. 32 ust. 3 and
the payer's duty quoted at line 8177 of t.j. 2025 poz. 163): each advance is reduced by "1/12 kwoty zmniejszającej
podatek" = 300 zł. Ordynacja art. 63 § 1: base and advance in whole złoty. Twelve equal monthly payments of the annual
wage (rounded to the grosz, the last month taking the remainder); the exemption of art. 21 ust. 1 pkt 148 applies to the
first pay received up to 85 528 zł (art. 32 ust. 6 lets the employee waive it, not modelled).
-/

namespace PlTax26

structure WhState where
  cumWage : Int := 0       -- grosze, since January
  cumCapped : Int := 0     -- base used for emerytalne/rentowe
  cumExempt : Int := 0
  cumIncome : Int := 0     -- whole złoty, taxable income since January
  advances : Int := 0      -- whole złoty
  deriving Repr

/-- One month's advance. -/
def whMonth (young : Bool) (pit2 : Bool) (commuter : Bool) (st : WhState) (pay : Int) (cap : Int := ceiling) : WhState :=
  let capRoom := pos (cap - st.cumCapped)  -- Y2026: the year's ceiling
  let cb := min pay capRoom
  let soc := pctGr cb eeEmerytalne + pctGr cb eeRentowe + pctGr pay eeChorobowe
  let ex := if young then min pay (pos (zeroPitLimit - st.cumExempt)) else 0
  let taxable := pay - ex
  let socDed := ratio soc taxable pay
  let kup := if taxable > 0 then min taxable (if commuter then kupCommuterMonthly else kupMonthly) else 0
  let incZl := zl (pos (taxable - kup - socDed))
  let before := st.cumIncome
  let after := before + incZl
  let low := pos (min after 120000 - before)
  let high := incZl - low
  let taxGr := low * 12 + high * 32
  let adv := if taxable > 0 then zl (pos (taxGr - (if pit2 then 30000 else 0))) else 0
  { cumWage := st.cumWage + pay, cumCapped := st.cumCapped + cb, cumExempt := st.cumExempt + ex,
    cumIncome := after, advances := st.advances + adv }

/-- The year's advances in whole złoty for an annual wage in złoty. -/
def withheld (p : PersonIn) (pit2 : Bool := true) : Int :=
  let g := p.wages * 100
  let m := g / 12
  let pays := (List.replicate 11 m) ++ [g - 11 * m]
  (pays.foldl (fun st pay => whMonth (p.age ≤ 25) pit2 p.commuter st pay
    (if p.year = 2026 then ceilingY3 2026 else ceiling)) {}).advances  -- Y2026

/-- The annual tax of an employee filing alone with no reliefs (whole złoty). -/
def annualAlone (p : PersonIn) : Int :=
  (compute { adults := [p] }).incomeTax

end PlTax26

-- B5 statute tests: begin (grosze / whole złoty; expected values by arithmetic from the anchored amounts (Anchors.lean) and the quoted provisions; not the model's output)
-- provenance: statute (ustawa o PIT art. 21 ust. 1 pkt 148 and ust. 44: wages of a taxpayer under 26 exempt up to "85 528 zł" a year, via anchor anchor_PlTax26_zeroPitLimit): one month of 5 000 zł with 0 / 84 528 / 85 528 zł already exempt
#guard (PlTax26.whMonth true false false {} 500000).cumExempt == 500000
#guard (PlTax26.whMonth true false false {} 500000).advances == 0
#guard (PlTax26.whMonth true false false { cumExempt := 8452800 } 500000).cumExempt == 8552800
#guard (PlTax26.whMonth true false false { cumExempt := 8552800 } 500000).cumExempt == 8552800
-- provenance: statute (ustawa o PIT art. 22 ust. 2 pkt 1-2: koszty uzyskania przychodów "250 zł" a month (300 zł for a commuter), via anchor anchor_PlTax26_kup; art. 26 ust. 1 pkt 2 ZUS 9,76 + 1,5 + 2,45 %; art. 27 ust. 1 12 %; art. 32 ust. 3 kwota zmniejszająca 300 zł with PIT-2; Ordynacja podatkowa art. 63 § 1 rounding): January advance on 10 000 zł, 2026: (10 000 - 250 - 1 371) x 12 % - 300 = 705,48 -> 705 zł; commuter (10 000 - 300 - 1 371) x 12 % - 300 = 699,48 -> 699 zł
#guard (PlTax26.whMonth false true false {} 1000000).advances == 705
#guard (PlTax26.whMonth false true true {} 1000000).advances == 699
-- B5 statute tests: end
