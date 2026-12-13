import PkGlobal.Corporate
import PkGlobal.Property

/-! # Pakistan 2026 = tax year 2027 (1 July 2026 - 30 June 2027): companies (1200) and advance tax on immovable property (1100)

* Companies (research pk.json entry 5, A): First Schedule Part I Division II as substituted by the Income Tax (Amendment)
  Act 2025: banking company "2027 and onwards 42%"; small company 20 %, any other company 29 % unchanged. Dividends and
  payments to non-residents (Divisions III, IV; entry 6, reviewer D, A: pakistan-law ITO consolidation of 30-06-2026)
  unchanged. The s. 4C super tax for tax year 2027 was not compared: no super tax charge (listed grade C).
* Advance tax (entry 11, reviewer D, A): the Finance Act 2026 substitutes Part IV Division X (s. 236C, seller): 2.75 % of
  the gross consideration, and Division XVIII (s. 236K, purchaser): 1.25 % of the fair market value, from 1 July 2026; a
  transaction dated before keeps the Finance Act 2025 rates. Builder 3 (fifth session). -/

namespace PkGlobal.Y2026
open TaxKernel TaxKernel.Global PkGlobal PkGlobal.Corporate

def rateOf26 (co : Company) : Int := if co.flags.contains "bank" then 4200 else if co.flags.contains "smallCompany" then 2000 else 2900
def cit26 (co : Company) : CorpRegime := { cit co with sched := Schedule.flat (rateOf26 co) }
def citStatute26 : String := "Income Tax Ordinance 2001 First Schedule Part I Division II (Income Tax (Amendment) Act 2025: banking company tax year 2027 and onwards 42 %; small company 20 %, any other company 29 %; pakistan-law consolidation 30-06-2026)"

def corporate26 : Family :=
  { name := "1200 corporate income tax and withholding", covers := [.cit],
    run := fun _ g _ => if g.entity != .company then [] else
      [minimum113Charge g ((cit26 g.company).citCharge g.company citStatute26) true] ++ wht.charges g.company }

def corporateFamilies26 : List Family := [corporate26]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (cit26 { profit := 1000000, flags := ["bank"] }).citTax { profit := 1000000 } == 420000
#guard (cit { profit := 1000000, flags := ["bank"] }).citTax { profit := 1000000 } == 430000
#guard (cit26 { profit := 1000000 }).citTax { profit := 1000000 } == 290000
#guard (cit26 { profit := 5000000, dividendsReceived := 1000000, participationBp := 10000 }).citTax { profit := 5000000, dividendsReceived := 1000000, participationBp := 10000 } == 1160000
#guard (cit26 { profit := 5000000, dividendsReceived := 1000000, participationBp := 9999 }).citTax { profit := 5000000, dividendsReceived := 1000000, participationBp := 9999 } == 1450000
#guard (cit26 { profit := 1000000, flags := ["smallCompany"] }).citTax { profit := 1000000 } == 200000

open PkGlobal.Property in
def pk236C26 : AdvanceTax :=
  { pk236C with
    rates := (pk236C.rates.map fun r => if r.dateFrom == some (TaxKernel.Global.CalDay.ymd 2025 7 1) then { r with dateTo := some (TaxKernel.Global.CalDay.ymd 2026 6 30) } else r) ++
      [{ ceilings := [], topBp := 275, dateFrom := some (TaxKernel.Global.CalDay.ymd 2026 7 1),
         statute := "ITO 2001 s. 236C (1); Division X as substituted by the Finance Act 2026 (from 1 July 2026): 2.75 % of the gross amount of consideration" }] }

open PkGlobal.Property in
def pk236K26 : AdvanceTax :=
  { pk236K with
    rates := (pk236K.rates.map fun r => if r.dateFrom == some (TaxKernel.Global.CalDay.ymd 2025 7 1) then { r with dateTo := some (TaxKernel.Global.CalDay.ymd 2026 6 30) } else r) ++
      [{ ceilings := [], topBp := 125, dateFrom := some (TaxKernel.Global.CalDay.ymd 2026 7 1),
         statute := "ITO 2001 s. 236K (1); Division XVIII as substituted by the Finance Act 2026 (from 1 July 2026): 1.25 % of the fair market value" }] }

def advF26 : Family := advanceTaxFamily "advance tax on immovable property (ITO ss. 236C, 236K)" [pk236C26, pk236K26]
def propertyFamilies26 : List Family := [advF26]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (pk236C26.rates.map (·.bpOf 120000000)) == [400, 550, 275]
#guard (pk236K26.rates.map (·.bpOf 120000000)) == [400, 250, 125]
#guard (pk236C26.rates.map (·.bpOf 30000000)) == [300, 450, 275]
#guard (pk236C26.rates.map (·.dateTo.map TaxKernel.Global.CalDay.iso)) == [some "2025-06-30", some "2026-06-30", none]

end PkGlobal.Y2026
