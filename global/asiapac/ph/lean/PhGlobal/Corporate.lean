import PhGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Philippines 2025: corporate income tax and final tax on non-resident foreign corporations (1200)

NIRC as amended by RA 11534 (CREATE), RA 12066 (CREATE MORE) and RA 12214 (CMEPA): texts read in lexifina/philippines-law
(gap-closing session; official source elibrary.judiciary.gov.ph showdocs/2/93191, /2/98085, /2/99213): RA 12066 s. 1 (s. 27 (A),
in force 2024-12-03): 25 %; 20 % where net taxable income ≤ PHP 5 m and total assets ≤ PHP 100 m (the words "One hundred
million pesos" govern the misprinted figure "P1,000,000,000"); RA 12214 s. 5 (s. 25 (B): 25 %) and s. 7 (s. 28 (B) (1): 25 %);
RA 11534 s. 7 (s. 28 (B) (5) (b): 15 % on intercorporate dividends, tax-sparing condition). s. 28 (B) (5) (a) (interest on
foreign loans 20 %) is "x x x" in every amending act read: not read.
* **s. 27 (A)**: 25 %; 20 % for domestic corporations with net taxable income ≤ PHP 5 m and total assets ≤ PHP 100 m
  (flag `small`). **s. 27 (E)**: MCIT 2 % of gross income from the fourth year (not modelled).
* **s. 28 (B) (1)**: non-resident foreign corporations 25 % of gross income (royalties, services); **(5) (a)**: interest
  on foreign loans 20 %; **(5) (b)**: intercorporate dividends 15 % (tax-sparing condition; else 25 %).
-/

namespace PhGlobal.Corporate
open Lean TaxKernel TaxKernel.Global

/-- NIRC s. 27 (A) first proviso (RA 12066 s. 1): "corporations with net taxable income not exceeding Five million pesos
(P5,000,000) and with total assets not exceeding One hundred million pesos ..., excluding land on which the particular
business entity's office, plant, and equipment are situated during the taxable year ... shall be taxed at twenty percent
(20%)". Conditions: domestic corporation (s. 27 applies to domestic corporations): modelled as not `"resident": false`
and `incorporatedIn` absent or "PH"; net taxable income <= 5,000,000: modelled (taxable profit of the general regime);
total assets excluding the office/plant land <= 100,000,000: input `company.totalAssetsExclLand`. Without that input
the test is not applied (only the flag `small` sets the rate, as before). The proviso rate applies to the whole taxable
income, so one peso above PHP 5 m moves all of it to 25 %. -/
def smallLimitIncome : Int := 5000000
def smallLimitAssets : Int := 100000000

def generalRegime : CorpRegime := { name := "Corporate income tax", sched := Schedule.flat 2500 }

-- provenance: property (well-formedness of the parameter record)
theorem generalRegime_valid : TaxKernel.Global.CorpRegime.wf generalRegime = true := by decide

def smallByTest (j : Json) (co : Company) : Bool :=
  match j.getObjVal? TaxKernel.K.«totalAssetsExclLand».name with
  | .ok _ =>
    let resident := match j.getObjVal? TaxKernel.K.«resident».name with | .ok (.bool b) => b | _ => true
    let inc := match j.getObjVal? TaxKernel.K.«incorporatedIn».name with | .ok (.str s) => s == "PH" | _ => true
    resident && inc && decide (generalRegime.taxableProfit co ≤ smallLimitIncome)
      && decide (TaxKernel.K.«totalAssetsExclLand».int j ≤ smallLimitAssets)
  | .error _ => false

/-- The rate by the company's flags (sector), else the general rate. -/
def rateOf (co : Company) (j : Json := Json.null) : Int :=
  -- 2 Dec 2026: NIRC s. 27 (A) first proviso: 20 % only for "corporations with net taxable
  -- income not exceeding Five million pesos"; the flag `small` states the asset test, never the income test.
  if (co.flags.contains "small" && decide (generalRegime.taxableProfit co ≤ smallLimitIncome)) || smallByTest j co then 2000 else 2500

def cit (co : Company) (j : Json := Json.null) : CorpRegime :=
  { name := "Corporate income tax",
    sched := Schedule.flat (rateOf co j) }

def citStatute : String := "NIRC s. 27 (A) as amended by RA 11534 s. 6 and RA 12066 s. 1"

def wht : Wht :=
  { name := "Withholding tax on payments to non-residents", rules := [
      { kind := .dividend, toCompany := some true, rateBp := 2500, statute := "NIRC s. 28 (B) (1), RA 11534 s. 7 / RA 12214 s. 7: general nonresident corporate income rate" },
      { kind := .interest, toCompany := some true, rateBp := 2500, statute := "NIRC s. 28 (B) (1): non-resident foreign corporation, general rate 25 %; s. 28 (B) (5) (a) (interest on foreign loans 20 %) is superseded — every amending act (RA 11534, RA 12214) leaves that sub-clause as 'x x x'; general 25 % applies" },
      { kind := .royalty, toCompany := some true, rateBp := 2500, statute := "NIRC s. 28 (B) (1)" },
      { kind := .services, toCompany := some true, rateBp := 2500, statute := "NIRC s. 28 (B) (1)" },
      { kind := .dividend, toCompany := some false, rateBp := 2500, statute := "NIRC s. 25 (B): nonresident alien not engaged in trade or business, 25 % of the gross amount" },
      { kind := .interest, toCompany := some false, rateBp := 2500, statute := "NIRC s. 25 (B): nonresident alien not engaged in trade or business, 25 % of the gross amount" },
      { kind := .royalty, toCompany := some false, rateBp := 2500, statute := "NIRC s. 25 (B): nonresident alien not engaged in trade or business, 25 % of the gross amount" },
      { kind := .services, toCompany := some false, rateBp := 2500, statute := "NIRC s. 25 (B): nonresident alien not engaged in trade or business, 25 % of the gross amount" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

/-- The flag states that every dividend paid to a nonresident corporation meets the foreign-credit
condition in NIRC28(B)(5)(b). No recipient-jurisdiction qualification is inferred from its name. -/
def whtFor (co : Company) : Wht :=
  if co.flags.contains "qualifiedDividendCredit" then
    { wht with rules := wht.rules.map (fun r =>
        if r.kind == .dividend && r.toCompany == some true then
          { r with rateBp := 1500, statute := "NIRC s. 28 (B) (5) (b), RA 11534 s. 7: qualified foreign credit on all corporate dividends" }
        else r) }
  else wht

def families : List Family :=
  [{ name := "1200 corporate income tax and withholding", covers := [.cit],
     run := fun _ g _ => if g.entity != .company then [] else
       [(cit g.company (g.raw.getObjValD TaxKernel.K.«company».name)).citCharge g.company citStatute]
       ++ (whtFor g.company).charges g.company }]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  (if true then ["MCIT 2 % of gross income (s. 27 (E)), improperly accumulated earnings and RBE incentive regimes not modelled"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (cit { profit := 1000000 }).citTax { profit := 1000000 } == 250000
#guard wht.amount { kind := .dividend, amount := 1000, toCompany := true } == 250
#guard (whtFor { flags := ["qualifiedDividendCredit"] }).amount { kind := .dividend, amount := 1000, toCompany := true } == 150
#guard wht.amount { kind := .interest, amount := 1000, toCompany := true } == 250 -- NIRC s. 28 (B) (1) 25 %
#guard wht.amount { kind := .royalty, amount := 1000, toCompany := true } == 250
#guard wht.amount { kind := .services, amount := 1000, toCompany := true } == 250
#guard wht.amount { kind := .interest, amount := 1000, toCompany := false } == 250

end PhGlobal.Corporate
