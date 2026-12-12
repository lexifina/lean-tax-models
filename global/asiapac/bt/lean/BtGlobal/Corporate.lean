import BtGlobal.Pit
import TaxKernel.WellFormed

/-!
# Bhutan 2025: corporate income tax (1200)

Income Tax Act 2001 (fourth edition, `world/B11-south-asia/bt/law/…2001_Fourth-Edition.txt`); the Income Tax Act
2025 comes into force on the 13th day of the 11th month of the Wood Female Snake year (January 2026), so 2025 is under
the 2001 Act. Part I, chapter 9, s. 45 (DRC Fourth Edition): s. 45.1 "The rate of income tax for State Enterprise
companies under full tax liability shall be 30 per cent on the net profit"; s. 45.1A (inserted by the Income Tax
(Amendment) Act of Bhutan 2020) "The rate of income tax for companies other than the state enterprise under full tax
liability shall be 25 percent of the net profit". A company whose input carries the flag "stateEnterprise" pays 30 %,
any other 25 % (2025-fix, tax-law monitor MC6, 2026-11-24; the model charged every company 30 %). TDS on non-residents: not reached (C).
-/

namespace BtGlobal.Corporate
open TaxKernel TaxKernel.Global

/-- ITA 2001 s. 45.1A: companies other than the state enterprise, 25 % of the net profit. -/
def cit : CorpRegime :=
  { name := "Corporate income tax",
    sched := Schedule.flat 2500 }

-- provenance: property (well-formedness of the parameter record)
theorem cit_valid : TaxKernel.Global.CorpRegime.wf cit = true := by decide

/-- ITA 2001 s. 45.1: State Enterprise companies (Public Finance (Amendment) Act 2012), 30 % of the net profit. -/
def citState : CorpRegime := { cit with sched := Schedule.flat 3000 }

-- provenance: property (well-formedness of the parameter record)
theorem citState_valid : TaxKernel.Global.CorpRegime.wf citState = true := by decide

def isStateEnterprise (co : Company) : Bool := co.flags.contains "stateEnterprise"

def citStatute : String := "ITA 2001 s. 45.1A (companies other than the state enterprise, 25 % of the net profit)"

def citStatuteState : String := "ITA 2001 s. 45.1 (State Enterprise companies, 30 % of the net profit)"

def wht : Wht :=
  { name := "Tax deducted at source from persons under limited tax liability (ITA 2001)", rules := [
      { kind := .dividend, rateBp := 1000, statute := "ITA 2001 Part I s. 45.2 (d) (companies under limited tax liability), Part IV s. 13.2 (10 %, final)" },
      { kind := .interest, rateBp := 500, statute := "ITA 2001 Part I s. 45.2 (c), Part IV s. 14.2 (5 %, final)" },
      { kind := .royalty, rateBp := 500, statute := "ITA 2001 Part I s. 45.2 (c), Part IV s. 15.2 (5 %, final)" },
      { kind := .services, rateBp := 300, statute := "ITA 2001 Part I s. 45.2 (b): contractors and consultants 3 % of the contract value; Part IV s. 18.2 (3 %, final)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

/-- National Bhutan, 2025: Fifth Edition 2020 Rules, Rule10(4)(l)(i):
"loans are taken from a recognised financial institution"; Rule10(4)(l)(iv):
"loans transacted between holding and subsidiary companies" at market conditions
and shown as recipient-company income. Official DRC PDF:
https://www.drc.gov.bt/wp-content/uploads/2024/11/Rules-on-the-Income-Tax-Act-Fifth-Edition.pdf
SHA256 05364a7375ee27c0f289fe66bc317a6b20839911b29ec00879f38b11fc1e2644.
Rule2 commences in income year2020; ITA2025 ss2-4 retain old law through2025.
btPrivateIndividualLoan asserts that the entire positive interestExpense is ordinary
loan interest paid to a private natural person, outside recognized financial institutions,
holding/subsidiary-company loans, legally recognized negotiable instruments and security deposits.
Such ordinary private-person loan interest is not a current allowable expense.
This flag does not classify other financing or calculate the separate 3:1 debt-equity rule.
Rule10(4)(l)(v): "Interest paid prior to the commissioning of a project
(or commencement of a business) shall be capitalised, and depreciated as part of the asset".
btPreCommissioningInterest asserts that the entire positive interestExpense is that
pre-commissioning/commencement cost already deducted in accounting profit.
It is added back once, including when the private-loan classification also applies.
Asset-cost capitalization and subsequent depreciation are separate, uncomputed channels. -/
def interestAdjusted2025 (co : Company) : Company :=
  if co.flags.contains "btPrivateIndividualLoan" || co.flags.contains "btPreCommissioningInterest" then
    { co with interestExpense := 0, addBacks := co.addBacks + pos co.interestExpense }
  else co

def families : List Family :=
  [{ name := "1200 corporate income tax and withholding", covers := [.cit],
     run := fun _ g _ => if g.entity != .company then [] else
       [if isStateEnterprise g.company then citState.citCharge (interestAdjusted2025 g.company) (citStatuteState ++ "; Rule10(4)(l): classified private-individual ordinary loan interest added back" ++ (if g.company.flags.contains "btPreCommissioningInterest" then "; Rule10(4)(l)(v): pre-commissioning interest capitalized; no current interest deduction" else "")) else cit.citCharge (interestAdjusted2025 g.company) (citStatute ++ "; Rule10(4)(l): classified private-individual ordinary loan interest added back" ++ (if g.company.flags.contains "btPreCommissioningInterest" then "; Rule10(4)(l)(v): pre-commissioning interest capitalized; no current interest deduction" else ""))]
       ++ wht.charges g.company }]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if g.entity == .company && g.company.flags.contains "btPrivateIndividualLoan" then
    ["1200 BT2025 Rule10(4)(l): btPrivateIndividualLoan identifies the entire positive interestExpense as ordinary private-natural-person loan interest, outside recognized institutions/company loans/negotiable instruments/security deposits. This amount is added back. Other loan eligibility and the annual-average 3:1 debt-equity restriction remain unmodelled"]
  else []) ++
  (if g.entity == .company && g.company.flags.contains "btPreCommissioningInterest" then
    ["1200 BT2025 Rule10(4)(l)(v): btPreCommissioningInterest identifies the entire positive interestExpense as interest paid before project commissioning or business commencement. The current interest deduction is added back once. Asset capitalization and depreciation are not calculated; accounting profit must already contain separately determined allowable asset depreciation"]
  else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cit.citTax { profit := 1000000 } == 250000
#guard citState.citTax { profit := 1000000 } == 300000
#guard isStateEnterprise { flags := ["stateEnterprise"] } && !isStateEnterprise {}
#guard wht.amount { kind := .dividend, amount := 1000 } == 100
#guard wht.amount { kind := .services, amount := 1000 } == 30

end BtGlobal.Corporate
