import TjGlobal.Pit

namespace TjGlobal.Y2026.Budget
open TaxKernel TjTax

def indicator26 : Int := 78
def evidence : String := "Budget Law No. 2203 art. 24(1): Аз 1 январи соли 2026 нишондиҳанда барои ҳисобҳо ... ба андозаи 78 сомонӣ муқаррар карда шавад; Tax Code arts. 183(1), 191(1),(4)-(6), 332(2)"

def out (c : HouseholdLine) : Out :=
  let (insuredRate, employerClass) := insuredTerms c
  let rows := c.adults.map fun a =>
    let w := pos a.wages
    let soc := pct insuredRate w
    let base := if w > 0 then pos (w - (12 * 2 * indicator26) - soc) else 0
    (sched.tax Rule.unitHalfUp base + pct otherRate (pos a.selfEmployment), soc, base)
  let earnTax := sumInts (rows.map (·.1))
  let soc := sumInts (rows.map (·.2.1))
  let divTax := pct divRate (pos c.dividends)
  let intTax := pct intRate (pos c.interest)
  let rentTax := pct otherRate (pos c.rentalIncome)
  let cgTax := pct otherRate (pos c.capitalGains)
  Out.make c "TJ" "TJS" (earnTax + divTax + intTax + rentTax + cgTax) (employeeSocial := soc)
    (detail := [Out.d "taxableIncome" (sumInts (rows.map (·.2.2))), Out.d "earningsTax" earnTax,
      Out.d "socialTaxInsured" soc, Out.d "dividendTax" divTax, Out.d "interestTax" intTax,
      Out.d "rentTax" rentTax, Out.d "capitalGainsTax" cgTax,
      Out.dStr "note" s!"Main job: 12 % above two {indicator26} TJS indicators per qualifying month; insured social tax {insuredRate / 100} % deducted ({employerClass}; TC arts. 183, 191, 332(2))"])
    (unsupported := ["wages assumed from one main employer for the whole year (personal deduction only there, art. 191(4)-(5))",
       "self-employment, rent and capital gains taxed at 15 % (art. 183(3)); patent/certificate regimes and the entrepreneur's social tax (art. 332(3)-(4)) not modelled",
       "pensions assumed state or insurance pensions: exempt (art. 189(1)(4))",
       "art. 191(8) deduction for non-cash spending (up to 10 % of income) not modelled (needs spending data)",
       "the Tax Committee's English text was used for reading; numbers checked in the Tajik text"])

/- 98 765 TJS wages: insured social tax 2 % = 1 975.3 -> 1 975 (half up); base 98 765 - 12 x 2 x 78 (1 872) - 1 975 = 94 918;
12 % = 11 390.16 -> 11 390. -/
-- provenance: statute (Tax Code ed. 17.06.2026, exchange/law/TJ/tj_tc_20260617_tj.pdf sha256 871545b22cff88c9; in force 2026): art. 183(1) "12 фоиз"; art. 191 two indicators a month; art. 332(2) "2 фоиз"; Budget Law 2026 art. 24(1) "ба андозаи 78 сомонӣ"
#guard (out { id := "t", adults := [{ wages := 98765 }] }).incomeTax = 11390

end TjGlobal.Y2026.Budget
