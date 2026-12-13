import CaGlobal.Model

/-!
# Canada 2026: federal and Ontario CIT, Part XIII (1200), builder B14 (research ca 7, reviewer H6, A)

Taxation Act, 2007 (Ont.), current consolidation (e-Laws, in force from 1.7.2026): s. 29 (2) (c) basic rate 11.5 %
unchanged; s. 31 (4) small business deduction "8.3 per cent multiplied by the ratio of the number of days in the
taxation year that are before July 1, 2026" plus "9.3 per cent multiplied by the ratio of the number of days in the
taxation year that are after June 30, 2026" (S.O. 2026, c. 2, Sched. 15, s. 2, in force 1.7.2026); s. 31 (5) business
limit $500,000 unchanged. The model has no taxation-year input: a company's taxation year is taken as the calendar year
2026 (181 days before 1.7.2026, 184 after), so the deduction is (8.3 x 181 + 9.3 x 184) / 365 = 8.804 % and the
small-business rate 11.5 - 8.804 = 2.696 % (2025: 3.2 %). The federal CIT and Part XIII charges are the 2025 ones with
the 2026 evidence the key already cited (builder 2), unchanged.
-/

namespace CaGlobal.Y2026.Corporate
open TaxKernel TaxKernel.Global AmerCommon CaGlobal CaGlobal.Corporate

/-- the federal and Part XIII evidence of the 2026 key (as the arm it replaces) -/
def fedEv : String := "; 2026: ITA s. 123 (1) (a) 38 %, s. 123.4 (13 % after 2011), s. 124 (1) 10 %, s. 125 (1.1) 19 % after 2018, s. 212 (1) 25 % in the Justice Laws consolidation current to 2026-10-29 (B); Ontario CIT not read for 2026 (dropped, grade C)"

/-- s. 31 (4): the deduction rate in basis-point days for a calendar 2026 taxation year: 8.3 % x 181 + 9.3 % x 184 -/
def sbdBpDays26 : Int := 830 * 181 + 930 * 184

/-- Ontario tax for 2026: 11.5 % of taxable income less the prorated deduction on the first $500,000 (CCPC). -/
def ontTax26 (co : Company) : Int :=
  let r := ontario co
  let t := r.taxableProfit co
  if isCcpc co then divR .down (1150 * 365 * t - sbdBpDays26 * min t 500000) (365 * BP) else r.citTax co

def ontStatute26 : String :=
  "Taxation Act, 2007 (Ont.) s. 29 (2) (c) 11.5 %; s. 31 (4) small business deduction 8.3 % x days before 1.7.2026 + 9.3 % x days after 30.6.2026, over the days of the taxation year (S.O. 2026, c. 2, Sched. 15, s. 2), business limit $500,000 (s. 31 (5)): calendar 2026 taxation year, 8.804 % (research ca 7, reviewer H6, A; builder B14)"

def ontario26 (co : Company) : Charge :=
  { charge .cit "Ontario corporate income tax" ((ontario co).beforeLosses co) (fun _ => (ontario co).taxableProfit co)
      (fun _ => ontTax26 co) (statute := ontStatute26) (chargeId := some CaGlobal.ChargeIds.OntarioCorporateIncomeTax) with level := .state }

/-- the 2025 family: the Ontario charge at the 2026 rules, the others citing the 2026 evidence -/
def citF26 : Family :=
  { citF with
    run := fun a g p => (citF.run a g p).map fun ch =>
      if ch.isId CaGlobal.ChargeIds.OntarioCorporateIncomeTax then ontario26 g.company else { ch with statute := ch.statute ++ fedEv } }

def families : List Family := [citF26]

def unsupported26 (g : CanonGlobal) : List String :=
  if g.entity == .company && isCcpc g.company then
    ["Ontario small business deduction (Taxation Act, 2007 s. 31 (4)): the taxation year is taken as the calendar year 2026 (181 days at 8.3 %, 184 at 9.3 %); other taxation years are prorated differently"]
  else []

-- CCPC with $1,000,000 taxable: 11.5 % x 1 000 000 - 8.804 % x 500 000 = 115 000 - 44 020.55 = 70 979 (2025: 73 500)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ontTax26 { profit := 1000000, flags := ["ccpc"] } == 70979
#guard (ontario { flags := ["ccpc"] }).citTax { profit := 1000000, flags := ["ccpc"] } == 73500
-- at the business limit: 500 000 x 2.696 % = 13 479 (2025: 16 000)
#guard ontTax26 { profit := 500000, flags := ["ccpc"] } == 13479
#guard (ontario { flags := ["ccpc"] }).citTax { profit := 500000, flags := ["ccpc"] } == 16000
-- with the 2025 deduction (8.3 % all year) the 2026 formula gives the 2025 tax
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard divR .down (1150 * 365 * 1000000 - (830 * 365) * min 1000000 500000) (365 * BP) == 73500
-- not a CCPC: 11.5 % in both years
#guard ontTax26 { profit := 1000000 } == 115000
#guard (ontario {}).citTax { profit := 1000000 } == 115000
#guard ontTax26 { profit := 0, flags := ["ccpc"] } == 0

end CaGlobal.Y2026.Corporate
