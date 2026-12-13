import UsGlobal.PayrollParams26
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! # Hand-written 2026 payroll rules that were lost from the generated PayrollParams26.lean 

PayrollParams26.lean is written by payroll/gen.py; uso75 (UT, kept 19:00Z), uso55 (WY, kept 18:52Z) and uso14 (DC, kept
15:54Z) had put their rules there and a regeneration removed them. Restored here unchanged: `pUT` and `pWY` join the
engine table only while gen.py has no record for that state; DC self-employed paid-leave opt-in is added. `families`
replaces `PayrollParams26.families` in NonIncome26. -/

namespace UsGlobal.PayrollParamsHand26
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean
open UsGlobal.PayrollEngine26 UsGlobal.PayrollParams26


def pUT : PayrollParams :=
  { state := .UT,
    stateName := "Utah",
    contribs := [{ name := "unemployment insurance (employer, 1.1% statutory minimum new-employer rate)", program := .ui, employer := true, oecd := none, rateE8 := 1100000, wageBase := 50700, maxCents := 0, minEmployees := 0, rateKey := some TaxKernel.K.«stateUiRatePct», cite := "Utah Code §§ 35A-4-208(2), 35A-4-303(4)(b)(iii),(5); US DOL ETA Significant Provisions Jan 2026" }],
    deferKeys := [],
    cites := "Utah Code §§ 35A-4-208(2) (75% of insured average fiscal year wage, $50,700 for 2026 per US DOL ETA Significant Provisions Jan 2026), 35A-4-303(1)-(5) (experience-rated benefit ratio 0.20%-7.20% per DOL Jan 2026, new-employer industry average rate with 1.1% statutory floor under § 35A-4-303(4)(b)(iii))",
    notModelled := ["experience-rated employer UI benefit ratio (0.20% to 7.20% for 2026, DOL Jan 2026) and industry-specific new-employer NAICS average rate (Utah Code § 35A-4-303(5)): employer's assigned rate is an input via stateUiRatePct; default uses 1.1% statutory minimum new-employer rate under § 35A-4-303(4)(b)(iii)"] }



def pWY : PayrollParams :=
  { state := .WY,
    stateName := "Wyoming",
    contribs := [{ name := "unemployment insurance (employer, assigned/industry rate override slot)", program := .ui, employer := true, oecd := none, rateE8 := 0, wageBase := 33800, maxCents := 0, minEmployees := 0, rateKey := some TaxKernel.K.«stateUiRatePct», cite := "W.S. 27-3-102(a)(xviii)(A) (taxable wage base 55% of statewide AAW rounded to lowest $100 = $33,800 in 2026); W.S. 27-3-503(a)-(f) (employer UI contributions; 0.10%-8.50% experience benefit ratio; new employer major industrial classification average, min 1.00%); W.S. 27-3-505(a)-(h) (adjustment factors, max 1.50%); US DOL ETA Significant Provisions of State Unemployment Insurance Laws (Jan 2026)" }],
    deferKeys := [],
    cites := "W.S. 27-3-102(a)(xviii)(A); W.S. 27-3-503(a)-(f); W.S. 27-3-505(a)-(h); US DOL ETA Significant Provisions of State Unemployment Insurance Laws (Jan 2026)",
    notModelled := ["employer UI experience-rated benefit ratio (0.10% to 8.50% base under W.S. 27-3-503(e), DOL Jan 2026), new-employer major industrial classification average rate (min 1.00% under W.S. 27-3-503(f), IndAvg% in DOL Jan 2026), and annual adjustment factors (noncharged benefits plus fund balance adjustment, max 1.50% under W.S. 27-3-505(a)-(h)): WY has no single flat statewide new-employer rate, so default rateE8 is 0 and the employer's assigned total rate is an input via stateUiRatePct on the $33,800 taxable wage base", "2% delinquency tax rate increase under W.S. 27-3-503(b)", "no employee UI tax (W.S. 27-3-503(a)) and no state PFML/SDI payroll contribution in WY in 2026"] }



/-- D.C. Code § 32-541.03(b) (amended through D.C. Law 26-189, Oct. 2, 2026;
fetched 2026-12-04 from code.dccouncil.gov):
"A covered employer who is a self-employed individual who has opted-in to the
paid-leave program established pursuant to this subchapter shall contribute an
amount equal to 0.75% of his or her annual self-employment income to the
District in a manner prescribed by the Mayor."
Conditions: tax year 2026 (guarded by g.year == 2026), DC state, self-employed
opt-in (uplOptIn == true), positive annual self-employment income. -/
def dcSelfEmployedUplCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company || g.year != 2026 then [] else
  let h := g.household.raw
  (adultsOf g).filterMap fun ((ad, j), i) =>
    let st := wageStateOf h j
    let optIn := TaxKernel.K.«uplOptIn».bool j || TaxKernel.K.«uplOptIn».bool h
    let seAdult := if ad.selfEmployment > 0 then ad.selfEmployment else TaxKernel.K.«selfEmploymentIncome».int j
    let se := if seAdult > 0 then seAdult else if i == 0 then TaxKernel.K.«selfEmploymentIncome».int h else 0
    if st != "DC" || !optIn || se <= 0 then none else
    let amt := divR .halfUp (pos se * 750000) 100000000
    some (charge .sscSelf "District of Columbia universal paid leave (self-employed opt-in)" se id (fun _ => amt)
      (event := s!"adult {i + 1}") (level := .state) (bearer := .entity)
      (statute := s!"D.C. Code § 32-541.03(b) (through D.C. Law 26-189, Oct. 2, 2026); tax year 2026: self-employed opt-in 0.75% of annual self-employment income {se}"))


def handTable : List (String × PayrollParams) :=
  [("UT", pUT), ("WY", pWY)].filter (fun e => !(PayrollParams26.enabled.any (fun x => x.1 == e.1)))

def family : Family :=
  { name := "2100/2200 state payroll contributions (PayrollEngine26, generated table + restored UT/WY, DC opt-in)",
    covers := [.sscEmployee, .sscEmployer, .sscSelf, .payroll],
    run := fun _ g _ => engineCharges (PayrollParams26.enabled ++ handTable) g ++ dcSelfEmployedUplCharges g }

def families : List Family := [family]

end UsGlobal.PayrollParamsHand26
