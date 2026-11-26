import BtGlobal.Pit

/-!
# Bhutan 2025: corporate income tax (1200)

Income Tax Act 2001 (fourth edition); the Income Tax Act
2025 comes into force on the 13th day of the 11th month of the Wood Female Snake year (January 2026), so 2025 is under
the 2001 Act. Part I, chapter 9, s. 45 (DRC Fourth Edition): s. 45.1 "The rate of income tax for State Enterprise
companies under full tax liability shall be 30 per cent on the net profit"; s. 45.1A (inserted by the Income Tax
(Amendment) Act of Bhutan 2020) "The rate of income tax for companies other than the state enterprise under full tax
liability shall be 25 percent of the net profit". A company whose input carries the flag "stateEnterprise" pays 30 %,
any other 25 % (2025-fix, tax-law monitor MC6, 2026-11-24; the model charged every company 30 %). TDS on non-residents: not reached.
-/

namespace BtGlobal.Corporate
open TaxKernel TaxKernel.Global

/-- ITA 2001 s. 45.1A: companies other than the state enterprise, 25 % of the net profit. -/
def cit : CorpRegime :=
  { name := "Corporate income tax",
    sched := Schedule.flat 2500 }

/-- ITA 2001 s. 45.1: State Enterprise companies (Public Finance (Amendment) Act 2012), 30 % of the net profit. -/
def citState : CorpRegime := { cit with sched := Schedule.flat 3000 }

def isStateEnterprise (co : Company) : Bool := co.flags.contains "stateEnterprise"

def citStatute : String := "ITA 2001 s. 45.1A (companies other than the state enterprise, 25 % of the net profit)"

def citStatuteState : String := "ITA 2001 s. 45.1 (State Enterprise companies, 30 % of the net profit)"

def wht : Wht :=
  { name := "Tax deducted at source from persons under limited tax liability (ITA 2001)", rules := [
      { kind := .dividend, rateBp := 1000, statute := "ITA 2001 Part I s. 45.2 (d) (companies under limited tax liability), Part IV s. 13.2 (10 %, final)" },
      { kind := .interest, rateBp := 500, statute := "ITA 2001 Part I s. 45.2 (c), Part IV s. 14.2 (5 %, final)" },
      { kind := .royalty, rateBp := 500, statute := "ITA 2001 Part I s. 45.2 (c), Part IV s. 15.2 (5 %, final)" },
      { kind := .services, rateBp := 300, statute := "ITA 2001 Part I s. 45.2 (b): contractors and consultants 3 % of the contract value; Part IV s. 18.2 (3 %, final)" }] }

def families : List Family :=
  [{ name := "1200 corporate income tax and withholding", covers := [.cit],
     run := fun _ g _ => if g.entity != .company then [] else
       [if isStateEnterprise g.company then citState.citCharge g.company citStatuteState else cit.citCharge g.company citStatute]
       ++ wht.charges g.company }]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (_ : CanonGlobal) : List String := []

#guard cit.citTax { profit := 1000000 } == 250000
#guard citState.citTax { profit := 1000000 } == 300000
#guard isStateEnterprise { flags := ["stateEnterprise"] } && !isStateEnterprise {}
#guard wht.amount { kind := .dividend, amount := 1000 } == 100
#guard wht.amount { kind := .services, amount := 1000 } == 30

end BtGlobal.Corporate
