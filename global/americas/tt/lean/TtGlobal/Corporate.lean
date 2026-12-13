import TtGlobal.Pit
import TaxKernel.Global2.Sector
import TaxKernel.WellFormed

/-!
# Trinidad and Tobago 2025 and 2026: corporation tax (1200)

Source: Board of Inland Revenue page "Corporations" (ird.gov.tt, `tt/law/ird_corporations.txt`, fetched 2026-11-21; facts paraphrased): 25 % to the end of 2016; for 2017,
25 % on the first $1,000,000 and 30 % on the excess; 30 % from income year 2018; 35 % for petrochemical companies. The official consolidation of Chap. 75:02 (`tt/law/cta_75.02.txt`)
is updated only to 31 Dec 2016 (25 %), so the rate is taken from the IRD page: grade B.
Withholding: Income Tax Act Chap. 75:01, Third Schedule Part II (ss. 48, 50; RGD PDF updated to 31 Dec 2016, and the
laws.gov.tt consolidation in force 2025-06-03 held by the 1.x builder): 15 % on payments to a company or other person
(interest, royalties, fees): both texts agree, grade A. Distributions: the 2016 PDF reads 10 % (5 % to a parent
company), the official 2024 consolidation reads 8 % (3 % to a parent). The current rates are used; parent status is recognised for direct full corporate ownership.
Business levy (0.6 % of gross sales, a minimum against corporation tax) and Green Fund Levy (0.3 % of gross sales) are
on the same IRD page: not modelled.

The `bank` sector represents a person licensed for banking under the Financial Institutions Act (Corporation Tax Act
First Schedule paragraph 4). A company without a banking sector uses the ordinary rate rather than assuming a licence.

**Pass 7 (2026-11-21):** distributions to non-residents: the laws.gov.tt Recent Update of Chap. 75:01 (PDF of 3 June 2025; world/B13-caribbean/tt/law/ita_75-01_2025-06-03.txt) Third Sched. Part II (i): 8 %, 3 % to a parent company (the 2016 RGD text read 10 %/5 %; the amending Act was not identified: grade B). "Parent company" is not defined in the Act: the 3 % is not modelled.
-/

namespace TtGlobal.Corporate
open TaxKernel TaxKernel.Global AmerCommon TtGlobal

def regime : CorpRegime :=
  { name := "Corporation tax", sched := Schedule.flat 3000 }

-- provenance: property (well-formedness of the parameter record)
theorem regime_valid : TaxKernel.Global.CorpRegime.wf regime = true := by decide

def citStatute : String := "Corporation Tax Act Chap. 75:02 s. 3 as amended (Finance Act 2017); IRD 'Corporations': 30 % from income year 2018"

def bankRegime : CorpRegime := { regime with sched := Schedule.flat 3500 }

-- provenance: property (well-formedness of the parameter record)
theorem bankRegime_valid : TaxKernel.Global.CorpRegime.wf bankRegime = true := by decide

def bankStatute : String := "Corporation Tax Act Chap. 75:02 s. 3 and First Schedule para. 4: licensed banking business, thirty-five per cent per annum"

def petrochemicalStatute : String := "Corporation Tax Act Chap. 75:02 s. 3 and First Schedule para. 3(1)(b): manufacture of petro-chemicals, thirty-five per cent per annum"

def naturalGasLiquefactionStatute : String := "Corporation Tax Act Chap. 75:02 s. 3 and First Schedule para. 3(1)(a): liquefaction of natural gas, thirty-five per cent per annum; Petroleum Taxes Act Chap. 75:04 s. 2(1) excludes liquefaction from production and refining business"

/-- ITA Chap. 75:01, Third Schedule Part II(i), 2024 official consolidation:
    "but where such distribution is made to a parent company the rate shall be 3 per cent".
    Applies in 2025 and 2026; Finance Acts 14/2025 s. 15 and 16/2026 s. 21 do not amend this rate.
    Recognise the sufficient case of a directly wholly owned corporate parent. Full ownership
    is a coverage limit here, not a statutory minimum; other parent classifications remain open. -/
def fullOwnershipParentRule : WhtRule :=
  { kind := .dividend, toCompany := some true, minStakeBp := BP, rateBp := 300,
    statute := "ITA Chap. 75:01 Third Schedule Part II(i): distribution to a parent company, 3 per cent; recipient company owns the whole payer" }

def wht : Wht :=
  { name := "Withholding tax (non-residents)", rules := [fullOwnershipParentRule, { kind := .interest, rateBp := 1500, statute := "ITA Chap. 75:01 Third Sched. Part II (iii) (15 %)" }, { kind := .royalty, rateBp := 1500, statute := "ITA Chap. 75:01 Third Sched. Part II (iii) (15 %)" }, { kind := .services, rateBp := 1500, statute := "ITA Chap. 75:01 Third Sched. Part II (iii) (15 %)" }, { kind := .dividend, rateBp := 800, statute := "ITA Chap. 75:01 s. 50 (1) (a), Third Sched. Part II (i) (laws.gov.tt Recent Update, in force by 2025-06-03): distributions 8 %" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

def citF : Family :=
  let ordinary := corpFamily "1200 Corporation tax" (fun _ => regime) (fun _ => citStatute) wht
  let banking := corpFamily ordinary.name (fun _ => bankRegime) (fun _ => bankStatute) wht
  let petrochemical := corpFamily ordinary.name (fun _ => { regime with sched := Schedule.flat 3500 })
    (fun _ => petrochemicalStatute) wht
  let liquefaction := corpFamily ordinary.name (fun _ => { regime with sched := Schedule.flat 3500 })
    (fun _ => naturalGasLiquefactionStatute) wht
  { ordinary with run := fun args entity prior =>
      let sectors := (companySectors entity).getD []
      if sectors.contains "bank" then banking.run args entity prior
      else if sectors.contains "petrochemicalManufacturing" then
        petrochemical.run args entity prior
      else if sectors.contains "naturalGasLiquefaction" then liquefaction.run args entity prior
      else ordinary.run args entity prior }

def families : List Family := [citF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (g.entity == .company) "losses brought forward, interest limitation and participation exemptions not modelled: taxable profit = profit + add-backs − exempt income"
  ++ when (g.entity == .company) "business levy 0.6 % of gross sales (minimum against corporation tax), Green Fund Levy 0.3 % and other First Schedule para. 3 activities not modelled"
  ++ when (g.entity == .company && g.company.paymentsAbroad.any (fun p =>
      p.kind == .dividend && p.toCompany && p.stakeBp < BP))
    "parent-company status outside direct full corporate ownership is not classified; ordinary 8 % withholding used for these distributions (ITA Third Schedule Part II(i))"


-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard regime.citTax { profit := 1000000 } == 300000
#guard wht.amount { kind := .interest, amount := 1000000 } == 150000
#guard wht.amount { kind := .royalty, amount := 1000000 } == 150000
#guard wht.amount { kind := .services, amount := 1000000 } == 150000
#guard wht.amount { kind := .dividend, amount := 1000000 } == 80000
-- Third Schedule Part II(i): parent-company distribution 3%; ordinary distribution 8%.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard wht.amount { kind := .dividend, amount := 1000000, toCompany := true, stakeBp := BP } == 30000
#guard wht.amount { kind := .dividend, amount := 1000000, toCompany := true, stakeBp := 500 } == 80000
#guard wht.amount { kind := .dividend, amount := 1000000, toCompany := false, stakeBp := BP } == 80000

end TtGlobal.Corporate

-- B3 statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/ird_corporations.txt: "gable profits of the company arising in that year at the rate of 25%, up to 2016-12-31. For income year 2017 the rate was 25% up to $1,000,000.00 and 30% for every dollar over $1,000,000.00.", quoted): 30 % of the profit; a company with profit 1,000,000 / 10,000,000 and no other item owes 300,000 / 3,000,000
#guard TtGlobal.Corporate.regime.citTax { profit := 1000000, turnover := 0 } == 300000
#guard TtGlobal.Corporate.regime.citTax { profit := 10000000, turnover := 0 } == 3000000
-- B3 statute tests: end
