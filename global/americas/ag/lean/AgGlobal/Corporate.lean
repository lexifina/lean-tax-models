import AgGlobal.Pit
import TaxKernel.WellFormed

/-!
# Antigua and Barbuda 2025: corporate income tax and withholding (1200)

Source: Income Tax Act Cap. 212 (Revised Laws 1992, laws.gov.ag `cap-212.pdf`, archived `ag/law/ita_cap212_1992.*`) with
the amending Acts read: No. 4 of 2003 (ss. 39, 40), No. 3 of 2008 (s. 32), No. 20 of 2022 (s. 32 (4)). Grade A.
* s. 32 (1) (b) (Act No. 3 of 2008 s. 4): the chargeable income of a company "for the period commencing on the 1st
  January 2008 ... and for subsequent income years" is charged "at the rate of twenty-five percent per dollar".
  Banks (s. 32 (3): 22.5 % with mortgage-rate conditions) and s. 32 (4) (Act No. 20 of 2022: banks, insurers,
  petroleum, energy and telecommunications companies, 10 %) are flagged, not modelled.
* s. 39 (1) (Act No. 4 of 2003 s. 5): interest, rent, annuities paid to a non-resident company: 25 %; bank deposit
  interest exempt. For non-resident individuals, the Unincorporated Business Tax Act, 2016 (No. 7 of 2016, Official
  Gazette Vol. XXXVI No. 37, 23 June 2016, effective 1 July 2016; https://laws.gov.ag/wp-content/uploads/2019/02/a2016-7.pdf,
  SHA-256 0fcd979f018373672619f8f0e1d66199eff75bb1b529cd0af6a3c9a1ebf351d2) s. 2 (2) disapplies the Income Tax Act to
  individual income and s. 17 (a)-(b) levies withholding tax at "twenty-five percent on every dollar of such payment"
  on mortgage payments, rent, debenture interest, annuities, and other chargeable income paid to a non-resident
  individual (s. 4 (2) (b) exempts savings interest, capital gains, and dividends paid to an individual; Act No. 33 of
  2019 amends only s. 7). s. 40 (1): any other payment to a non-resident that s. 5 makes chargeable (royalties, fees,
  dividends): 25 cents on every dollar.
-/

namespace AgGlobal.Corporate
open TaxKernel TaxKernel.Global AmerCommon AgGlobal

def regime : CorpRegime :=
  { name := "Income tax (companies)", sched := Schedule.flat 2500 }

-- provenance: property (well-formedness of the parameter record)
theorem regime_valid : TaxKernel.Global.CorpRegime.wf regime = true := by decide

def citStatute : String := "Income Tax Act Cap. 212 s. 32 (1) (b) as substituted by Act No. 3 of 2008 s. 4: 25 % from 1 Jan 2008"

def wht : Wht :=
  { name := "Withholding tax (non-residents)", rules := [{ kind := .interest, rateBp := 2500, toCompany := some true, statute := "ITA Cap. 212 s. 39 (1) as substituted by Act No. 4 of 2003 s. 5: interest to a company 25 %" }, { kind := .interest, rateBp := 2500, toCompany := some false, statute := "Unincorporated Business Tax Act, 2016 (No. 7 of 2016) ss. 2 (2), 17 (a)-(b): interest and other chargeable payments to a non-resident individual 25 % (replaces ITA Cap. 212 s. 39 (1) from 1 Jul 2016)" }, { kind := .royalty, rateBp := 2500, statute := "ITA Cap. 212 s. 40 (1): any other payment chargeable under s. 5 to a non-resident: 25 cents on every dollar" }, { kind := .services, rateBp := 2500, statute := "ITA Cap. 212 s. 40 (1): any other payment chargeable under s. 5 to a non-resident: 25 cents on every dollar" }, { kind := .dividend, rateBp := 2500, statute := "ITA Cap. 212 s. 40 (1): any other payment chargeable under s. 5 to a non-resident: 25 cents on every dollar (dividends are income under s. 5)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

def citF : Family := corpFamily "1200 Income tax (companies)" (fun _ => regime) (fun _ => citStatute) wht (fun _ => [])

def families : List Family := [citF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (g.entity == .company) "losses brought forward, interest limitation and participation exemptions not modelled: taxable profit = profit + add-backs − exempt income"
  ++ when (g.entity == .company) "s. 32 (2)-(4) rates for banks (22.5 % with rate conditions), and the 10 % provision of s. 32 (4) (Act No. 20 of 2022) for banks, insurers, petroleum, energy and telecommunications companies not modelled; s. 33 dividend imputation not modelled"
  ++ when (g.entity == .company && !g.company.paymentsAbroad.isEmpty) "ITA Cap. 212 s. 39 (1) proviso (bank deposit interest to non-residents) and UBT Act 2016 s. 4 (2) (b) (savings interest paid to individuals) exemptions not distinguished; non-resident non-company entities other than individuals not distinguished; treaty rates not modelled"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard regime.citTax { profit := 1000000 } == 250000
#guard wht.amount { kind := .interest, amount := 1000000 } == 250000
#guard wht.amount { kind := .interest, amount := 1000000, toCompany := false } == 250000
#guard wht.amount { kind := .royalty, amount := 1000000 } == 250000
#guard wht.amount { kind := .services, amount := 1000000 } == 250000
#guard wht.amount { kind := .dividend, amount := 1000000 } == 250000

end AgGlobal.Corporate
