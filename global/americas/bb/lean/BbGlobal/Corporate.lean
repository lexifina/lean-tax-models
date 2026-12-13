import BbGlobal.Pit
import TaxKernel.WellFormed

/-!
# Barbados 2025: corporation tax (1200)

Source: Income Tax (Amendment and Validation) Act, 2024-15, s. 6 (BRA, `bb/law/ita_2024-15.txt`, fetched 2026-11-21),
inserting Cap. 73 s. 43 (8): "With effect from income year 2024, commencing 1st January, 2024, the tax payable by a
company upon its taxable income shall be 9 per cent". Grade A. Not modelled: s. 43 (9) (a) 5.5 % for approved small
businesses with gross income of $2 000 000 or less (registration under Cap. 318C is not an input), (9) (b) and (11)
sliding rates (5.5/3/2.5/1 %) for international shipping and for in-scope MNE companies whose parent's jurisdiction has
no top-up tax; s. 43B 4.5 % on qualifying IP income. The Income Tax (Amendment) Act 2025-30 refers to these rates and
does not change them. Withholding on payments to non-residents not read.

**Pass 7 (2026-11-21), withholding on payments abroad:** dividends paid to a non-resident: ITA s. 65 (4) 15 %, cut to 5 % by Act 2018-54 s. 12 (b). Interest, royalties and management or technical fees (s. 64 (1) (e) (i), (vi), (vii)) and services in Barbados (s. 64E) bear "such amount as is prescribed": Income Tax Regulations 1969 reg. 6 not held: grade C.

**Current withholding review (2026-11-26):** the L.R.O. 2007 rates were superseded by the enacted
Income Tax (Amendment) Act 2020-10, s. 14 and Second Schedule: item 2 changes reg. 90 (1) interest
from 15 % to 0 %; item 3 changes reg. 90B royalties from 15 % to 0 %. Item 4 separates management
or administrative services at 0 % under reg. 93A (1A); the remaining technical or managerial
services retain reg. 93A (1). The published Act commenced on 30 April 2020. Acts 2024-15 and 2025-30
were read for their operative amendment scope and do not change reg. 90 or 90B.
Official primary: https://bra.gov.bb/attachment?file=Attachments%2fIncome+Tax+(Amendment+)+Act%2c+2020-10.pdf&name=Income+Tax+(Amendment)+Act%2c+2020-10 .
-/

namespace BbGlobal.Corporate
open TaxKernel TaxKernel.Global AmerCommon BbGlobal

def regime : CorpRegime :=
  { name := "Corporation tax", sched := Schedule.flat 900 }

-- provenance: property (well-formedness of the parameter record)
theorem regime_valid : TaxKernel.Global.CorpRegime.wf regime = true := by decide

def citStatute : String := "Income Tax Act Cap. 73 s. 43 (8) (Income Tax (Amendment and Validation) Act 2024-15 s. 6): 9 % from income year 2024"

def wht : Wht :=
  { name := "Withholding tax (non-residents)", rules := [{ kind := .dividend, rateBp := 500, statute := "ITA Cap. 73 s. 65 (4) as amended by Act 2018-54 s. 12 (b): 5 % to a non-resident" }, { kind := .interest, rateBp := 0, statute := "Income Tax Regulations 1969 reg. 90 (1), amended by Act 2020-10 s. 14 and Second Schedule item 2: non-resident interest 0 %" }, { kind := .royalty, rateBp := 0, statute := "Income Tax Regulations 1969 reg. 90B, amended by Act 2020-10 s. 14 and Second Schedule item 3: non-resident royalties 0 %" }, { kind := .services, rateBp := 1500, statute := "Income Tax Regulations 1969 (S.I. 1969 No. 109, L.R.O. 2007) reg. 93A (1): management, administrative, technical or managerial services 15 %" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

def citF : Family := corpFamily "1200 Corporation tax" (fun _ => regime) (fun _ => citStatute) wht (fun _ => [])

def families : List Family := [citF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (g.entity == .company) "losses brought forward, interest limitation and participation exemptions not modelled: taxable profit = profit + add-backs − exempt income"
  ++ when (g.entity == .company && !g.company.paymentsAbroad.isEmpty) "dividends out of exempt or untaxed profits (s. 64 (1) (e) (iv)) not distinguished"
  ++ when (g.entity == .company && !g.company.paymentsAbroad.isEmpty) "Income Tax Regulations 1969 reg. 93 (dividends out of exempt or untaxed profits), reg. 90A (rents) and reg. 93B (other services) are not modelled. Act 2020-10 s. 14, Second Schedule item 4 sets management or administrative services at 0 % under reg. 93A (1A); generic services uses remaining technical or managerial services under reg. 93A (1), and these categories are not distinguished"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard regime.citTax { profit := 1000000 } == 90000
#guard wht.amount { kind := .dividend, amount := 1000000 } == 50000
#guard wht.amount { kind := .interest, amount := 1000000 } == 0
#guard wht.amount { kind := .royalty, amount := 1000000 } == 0
#guard wht.amount { kind := .services, amount := 1000000 } == 150000

end BbGlobal.Corporate

-- B3 statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/ita_2024-15.txt: "pany to whom section 43(10) and (11) applies. (2) For the avoidance of doubt, group relief shall be available only to a company which is subject to a 9 per cent corporation tax rate pursuant", quoted): 9 % of the profit; a company with profit 1,000,000 / 10,000,000 and no other item owes 90,000 / 900,000
#guard BbGlobal.Corporate.regime.citTax { profit := 1000000, turnover := 0 } == 90000
#guard BbGlobal.Corporate.regime.citTax { profit := 10000000, turnover := 0 } == 900000
-- B3 statute tests: end
