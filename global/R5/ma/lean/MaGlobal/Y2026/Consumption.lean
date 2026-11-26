import MaGlobal.Consumption

/-! # Morocco 2026: TIC on cigarettes (5121; correction)

Dahir portant loi 1-77-340 art. 9 tableau G (cigarettes) as scheduled by LF 76-21 (2022; BO 7049 bis), **fifth-year row,
from 1 January 2026**: 550 DH per 1000 cigarettes + 56,5 % of the retail price net of TVA and of the specific TIC, minimum
953,0 DH per 1000 (2025, fourth year: 400 + 61 %, 900,9). With `P` the price net of TVA and `q` sticks:
TIC = max (0,55 q + 0,565 (P − 0,55 q), 0,953 q) = max (0,23925 q + 0,565 P, 0,953 q). Tableau L (sugared drinks) is the
2025 rule (LF 50-25 does not amend it). -/

namespace MaGlobal.Y2026
open TaxKernel TaxKernel.Global R5Common MaGlobal

/-- Tableau G, fifth year: `0,55 q + 0,565 (P − 0,55 q)` as `0,23925 q + 0,565 P` (`P` net of TVA), minimum 0,953 q. -/
def ticCigarettes26 : ExciseRule :=
  { ticCigarettes with
    perUnitNum := 23925, perUnitDen := 100000, adValoremBp := 5650, minNum := 953, minDen := 1000,
    statute := "Dahir 1-77-340 art. 9 tableau G (LF 76-21, 5th year, 1/1/2026): 550 DH/1000 + 56,5 % of the price net of TVA and specific TIC, minimum 953,0 DH/1000" }

/-- The statute's form, for the guards. -/
def ticStatute26 (netPrice q : Int) : Int :=
  max (divR .down (550 * q) 1000 + divR .down (5650 * (netPrice - divR .down (550 * q) 1000)) BP) (divR .down (953 * q) 1000)

/-- the 2025 family with the fifth-year cigarette row (same name, same order of charges) -/
def consumption26 : Family :=
  { consumption with
    run := fun _ g _ =>
      (if g.consumption.isEmpty then [] else
        [tva.basketCharge g.consumption "CGI art. 99 A (20 %), B (10 %); art. 247-XXXXI B (18 %), G (12 %) for 2025; art. 91"])
      ++ (if g.entity == .company && !g.company.sales.isEmpty then [tva.businessCharge g.company "CGI art. 99, 101-104 (deduction, prorata)"] else [])
      ++ exciseRuleCharges [ticCigarettes26] g
      ++ exciseRuleCharges ticSucre g }

-- 2 000 cigarettes sold 6 000 DH (net of TVA 5 000): 2026 1 100 + 0,565 × 3 900 = 3 303,5; 2025 800 + 0,61 × 4 200 = 3 362
#guard ticCigarettes26.dutyOn { good := .cigarettes, amount := 6000, quantity := 2000000 } {} == ticStatute26 5000 2000
#guard ticStatute26 5000 2000 == 3303
#guard ticCigarettes.dutyOn { good := .cigarettes, amount := 6000, quantity := 2000000 } {} == 3362
-- sold 2 000 DH: the minimum binds, 0,953 × 2 000 = 1 906 (2025: 1 801)
#guard ticCigarettes26.dutyOn { good := .cigarettes, amount := 2000, quantity := 2000000 } {} == 1906
#guard ticStatute26 (2000 * 10 / 12) 2000 == 1906
#guard ticCigarettes.dutyOn { good := .cigarettes, amount := 2000, quantity := 2000000 } {} == 1801
-- a dear pack: 200 cigarettes sold 1 200 DH (net 1 000): 110 + 0,565 × 890 = 612,85
#guard ticCigarettes26.dutyOn { good := .cigarettes, amount := 1200, quantity := 200000 } {} == ticStatute26 1000 200

end MaGlobal.Y2026
