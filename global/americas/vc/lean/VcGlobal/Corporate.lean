import VcGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Saint Vincent and the Grenadines 2025: corporation tax and withholding (1200)

Source: Inland Revenue Department page "Taxes" (ird.gov.vc, an archived copy 25 Apr 2025,
`vc/law/ird_taxes_wb20250425.html`, ARCHIVE_INDEX.tsv). CIT: "This is a tax paid by all incorporated companies on profits
derived from their business activities ... What is the current rate? Twenty-Eight percent (28%)". WHT: "a tax levied on
income earned by non-resident persons rendering services to a resident person ... Standard rate on services 20% |
Rental 10% | CARICOM - Royalties, Interest and Management Fees only 15%". Grade B (official page; the Income Tax Act
Cap. 435 and the Finance Act No. 10 of 2023 were not read: the latter is a scan without text). The CARICOM 15 % rate
needs the recipient's residence (not an input): not applied; interest, royalties and dividends to other non-residents:
no rate on the page, not modelled.

**Pass 8 (2026-11-21), withholding on payments abroad:** Income Tax Act Cap. 435 s. 66 and the Third Schedule: a payer of interest (para 1 (1) (b)), royalties, licence and branding fees ((d), Act No. 5 of 2019), management charges (e) or commissions and fees (f) to a non-resident deducts 20 % (para 3 (c)), real estate rentals 10 % (para 3 (a)), final; dividends of a resident company are not chargeable income of a non-resident (s. 36 (2); (j) as amended by Act No. 20 of 2020): a cited 0. Corporation tax: Fifth Schedule item 2 as amended by the Finance Act 2023: 28 %. Grade A (replaces the IRD page, grade B).

Limitation on reported losses: the annual calculation does not verify the statutory conditions of Cap. 435 s. 43. Section 36(2) is the non-resident dividend provision; s. 30(2) concerns accounting for approved mortgage-company borrowings.

Cap. 435 ss. 2, 15 and 75, Fifth Schedule items 1(c) and 2: a trust assessment is not an assessment of the trustee company on its own profits. The model does not allocate trust income or compute trustee income tax. Section 66 deductions on the payment ledger remain separate.

Cap. 435 s. 21(1)-(3): an ordinary partnership is not assessed on its income in its own name. The partners are assessed by their agreement shares of assessable income or assessed loss, which are not calculated on this return. Payer obligations remain separate.
-/

namespace VcGlobal.Corporate
open TaxKernel TaxKernel.Global AmerCommon VcGlobal

def regime : CorpRegime :=
  { name := "Corporation tax", sched := Schedule.flat 2800 }

-- provenance: property (well-formedness of the parameter record)
theorem regime_valid : TaxKernel.Global.CorpRegime.wf regime = true := by decide

def citStatute : String := "Income Tax Act Cap. 435 Fifth Sched. item 2 as amended by the Finance Act 2023 (No. 10 of 2023): 28 % on every dollar of a company's chargeable income"

def wht : Wht :=
  { name := "Withholding tax (non-residents)", rules := [{ kind := .interest, rateBp := 2000, statute := "ITA Cap. 435 s. 66, Third Sched. para 3 (c): 20 % of every dollar, final (para 1 (1) (b) interest)" }, { kind := .royalty, rateBp := 2000, statute := "ITA Cap. 435 s. 66, Third Sched. para 3 (c): 20 % of every dollar, final (para 1 (1) (d) as substituted by Act No. 5 of 2019: royalties, licence and branding fees)" }, { kind := .services, rateBp := 2000, statute := "ITA Cap. 435 s. 66, Third Sched. para 3 (c): 20 % of every dollar, final (para 1 (1) (e) management charge, (f) commission or fee)" }, { kind := .rent, rateBp := 1000, statute := "ITA Cap. 435 Third Sched. para 3 (a): real estate rentals 10 %" }, { kind := .dividend, rateBp := 0, statute := "ITA Cap. 435 s. 36 (2): a dividend from a resident company is not chargeable income of a non-resident; Third Sched. para 1 (1) (a) deleted, (j) excludes such dividends (Act No. 20 of 2020): none withheld" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

def citF : Family := corpFamily "1200 Corporation tax" (fun _ => regime) (fun _ => citStatute) wht (fun _ => [])

def companyForm (g : CanonGlobal) : String :=
  if g.entity == .company then TaxKernel.K.«entityKind».str g.raw else ""

def separateIncomeAssessment (g : CanonGlobal) : Bool :=
  ["partnership", "trust"].contains (companyForm g)

def lossScopeNotes (g : CanonGlobal) : List String :=
  when (g.entity == .company && !separateIncomeAssessment g && g.company.lossesForward > 0) "1200 Corporation tax: the calculation offsets the reported loss against positive adjusted profit, up to the amount of that profit. It does not assess the same-source, annual limit, carry-forward period or special-regime conditions (Income Tax Act Cap. 435 s. 43). Interest limitations and dividend exclusions are not assessed by this calculation."

def entityIncomeNotes (g : CanonGlobal) : List String :=
  when (companyForm g == "trust") "1200 Trust income: the company rate does not assess trust income. Trustee, beneficiary or settlor income tax is not computed; registration, source, immediate entitlement and discretionary application can affect the assessment (Income Tax Act Cap. 435 ss. 8, 14-16, 75 and Fifth Schedule item 1(c))."
  ++ when (companyForm g == "partnership") "1200 Partnership income: no income tax is charged in the name of the partnership. This return does not assess the partners on their agreement shares of assessable income or assessed loss (Income Tax Act Cap. 435 s. 21)."

def scopedCit : Family :=
  { citF with run := fun args g previous =>
      if separateIncomeAssessment g then wht.charges g.company else citF.run args g previous }

def families : List Family := [scopedCit]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String := 
  when (g.entity == .company && !separateIncomeAssessment g && g.company.lossesForward ≤ 0) "losses brought forward, interest limitation and participation exemptions not modelled: taxable profit = profit + add-backs \u2212 exempt income"
  ++ when (g.entity == .company && !g.company.paymentsAbroad.isEmpty) "Third Sched. para 1 (1) (f) proviso (hoteliers' and exporters' commissions abroad exempt) and treaty rates (s. 66 (3)) not modelled"
  ++ lossScopeNotes g
  ++ entityIncomeNotes g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard regime.citTax { profit := 1000000 } == 280000
#guard wht.amount { kind := .interest, amount := 1000000 } == 200000
#guard wht.amount { kind := .royalty, amount := 1000000 } == 200000
#guard wht.amount { kind := .services, amount := 1000000 } == 200000
#guard wht.amount { kind := .rent, amount := 1000000 } == 100000
#guard wht.amount { kind := .dividend, amount := 1000000 } == 0

end VcGlobal.Corporate

-- B3 statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/ird_taxes_20250425024416.txt: "CIT - Corporate Income Tax ... This is a tax paid by all incorporated companies on profits ... What is the current rate? Twenty-Eight percent (28%)", quoted): 28 % of the profit; a company with profit 1,000,000 / 10,000,000 and no other item owes 280,000 / 2,800,000
#guard VcGlobal.Corporate.regime.citTax { profit := 1000000, turnover := 0 } == 280000
#guard VcGlobal.Corporate.regime.citTax { profit := 10000000, turnover := 0 } == 2800000
-- B3 statute tests: end
