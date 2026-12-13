import FjGlobal.Pit
import TaxKernel.WellFormed
import FjGlobal.ChargeIds

/-!
# Fiji 2025: company income tax (1200)

Income Tax Act 2015 and the Income Tax (Budget Amendment) Acts (the build server `fj/law/act*_ita_budget.txt`): rate as read by the
registry (B): resident companies 25 % (listed 20 %, flag `listed`). NRWT: not reached in this pass (C).
-/

namespace FjGlobal.Corporate
open TaxKernel TaxKernel.Global

/-- The rate by the company's flags (sector), else the general rate. -/
def rateOf (co : Company) : Int := if co.flags.contains "listed" then 2000 else 2500

def cit (co : Company) : CorpRegime :=
  { name := "Income tax on companies", chargeId := some FjGlobal.ChargeIds.IncomeTaxOnCompanies,
    sched := Schedule.flat (rateOf co) }

def citStatute : String := "Income Tax Act 2015 Schedule (as amended by the 2023 budget)"

/-- National Fiji; the corporate family and these citations are shared by the 2025 and 2026 keys.
    Rates Regulations Schedule (5)(a): "in respect of a royalty, management fee, natural resource amount,
    or fee for the provision of professional or other independent services" -- "15%";
    (5)(b): "in respect of an interest" -- "10%"; (5)(c): "[Repealed]".
    Regulation 10 was substituted by LN 55 of 2023 reg 2, effective 1 August 2023, and now concerns
    listed-company transitional rates. This repair updates citations; it changes no numeric rule.
    Official Schedule: https://www.laws.gov.fj/api/retrieve_html/LOF_LOF.VOL9.SGM_LOF.CAP201.IRRFJ16.SCH
    fetched 27 November 2026; API version 1 August 2022;
    SHA256 de0cdfe155ab11246baf94e45edbd5c0e78fa5ef0c2a48c8a652bfc11b9627a9.
    Official reg 10: https://www.laws.gov.fj/api/retrieve_html/LOF_LOF.VOL9.SGM_LOF.CAP201.IRRFJ16.REG10
    fetched 28 November 2026; API version 1 August 2022;
    SHA256 1294e2f129c284917d0e4ea2f029d6b2a5c892462d2a6f49deac11a63252245e.
    Independent historical snapshots remain unverified; the existing year-specific numeric rules are retained. -/
def wht : Wht :=
  { name := "Non-resident withholding tax (ITA 2015)", rules := [
      { kind := .dividend, rateBp := 0, statute := "Income Tax (Exempt Income) Regulations 2016 Sch. Part 5 (1): any dividend received is exempt income (Rates Regulations Schedule (5)(c) repealed)" },
      { kind := .interest, rateBp := 1000, statute := "Income Tax (Rates of Tax and Levies) Regulations 2016 Schedule (5)(b): in respect of an interest (10 %)" },
      { kind := .royalty, rateBp := 1500, statute := "Income Tax (Rates of Tax and Levies) Regulations 2016 Schedule (5)(a): in respect of a royalty (15 %)" },
      { kind := .services, rateBp := 1500, statute := "Income Tax (Rates of Tax and Levies) Regulations 2016 Schedule (5)(a): management fee; fee for the provision of professional or other independent services (15 %)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

def families : List Family :=
  [{ name := "1200 corporate income tax and withholding", covers := [.cit],
     run := fun _ g _ => if g.entity != .company then [] else
       [(cit g.company).citCharge g.company citStatute]
       ++ wht.charges g.company }]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (_ : CanonGlobal) : List String := []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (cit { profit := 1000000 }).citTax { profit := 1000000 } == 250000
#guard wht.amount { kind := .interest, amount := 1000 } == 100
#guard wht.amount { kind := .royalty, amount := 1000 } == 150
#guard wht.amount { kind := .dividend, amount := 1000 } == 0

end FjGlobal.Corporate
