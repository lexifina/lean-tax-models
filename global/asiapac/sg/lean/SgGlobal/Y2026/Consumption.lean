import SgGlobal.Consumption

/-! # Singapore 2026: excise duties (5121)

Singapore Customs List of Dutiable Goods, current PDF (created 12.2.2026, page updated 9.3.2026, read 22.11.2026
H6) against the archived lists of 30.8.2025 and 11.2.2026: every tobacco line (2401-2404) is raised about 20 %:
**2402 20 90 cigarettes 49.1 -> 58.9 cents for every gram or part thereof of each stick**, **2402 10 00 cigars and tobacco
by weight $491 -> $589 per kg**. Every other line is equal: motor spirit $7.90 / $6.60 per dal, automotive diesel $2.00
per dal, beer $60, wine and spirits $88 per litre of alcohol. Start date **12.2.2026**, inferred from the 11.2.2026 capture
(old rates) and the PDF date; the amending Customs (Duties) order was not read. -/

namespace SgGlobal.Y2026
open TaxKernel TaxKernel.Global SgGlobal.Consumption

def sgList26 : String := "; 2026: unchanged in the List of Dutiable Goods of 12.2.2026"

def sgSt26 (hs r : String) : String :=
  s!"Customs Act 1960; Customs (Duties) Order; List of Dutiable Goods (Singapore Customs, PDF of 12.2.2026), HS {hs}: {r}; from 12.2.2026 (inferred: the list archived on 11.2.2026 has the old rate; amending order not read)"

/-- the 2025 rules other than tobacco, unchanged in 2026 -/
def sgOther26 : List ExciseRule :=
  (sgExcise.filter fun r => r.good != .cigarettes && r.good != .tobaccoOther).map fun r => { r with statute := r.statute ++ sgList26 }

/-- the 2025 tobacco rules to 11.2.2026 -/
def sgTobaccoOld26 : List ExciseRule :=
  (sgExcise.filter fun r => r.good == .cigarettes || r.good == .tobaccoOther).map fun r =>
    { r with validTo := "2026-02-12", statute := r.statute ++ "; 2026: to 11.2.2026" }

/-- the tobacco rates from 12.2.2026 -/
def sgTobacco26 : List ExciseRule :=
  [{ good := .cigarettes, name := "Excise duty (cigarettes)", perUnitNum := 589, perUnitDen := 1000, validFrom := "2026-02-12",
     statute := sgSt26 "2402 20 90" "58.9 cents for every gram or part thereof of each stick (sticks of up to 1 g)" },
   { good := .tobaccoOther, name := "Excise duty (cigars and tobacco by weight)", perKgNum := 589, validFrom := "2026-02-12",
     statute := sgSt26 "2402 10 00" "$589.00 per kg" }]

def excise26 (g : CanonGlobal) : List Charge :=
  [sgOther26, sgTobaccoOld26, sgTobacco26].flatMap fun rs => exciseRuleCharges rs g (firstOnly := true)

-- 20 sticks (up to 1 g each): $9.82 to 11.2.2026 (as in 2025), $11.78 from 12.2.2026
#guard ((sgTobaccoOld26.getD 0 default).dutyOn { good := .cigarettes, amount := 15, quantity := 20000 } {}) == 9
#guard ((sgTobacco26.getD 0 default).dutyOn { good := .cigarettes, amount := 15, quantity := 20000 } {}) == 11
#guard ((sgExcise.find? (·.good == .cigarettes)).map fun r => r.dutyOn { good := .cigarettes, amount := 15, quantity := 20000 } {}) == some 9
#guard (sgTobacco26.getD 1 default).perKgNum == 589 && (sgTobaccoOld26.getD 1 default).perKgNum == 491
#guard sgOther26.length + sgTobaccoOld26.length == sgExcise.length
#guard sgTobaccoOld26.all (·.validTo == "2026-02-12") && sgTobacco26.all (·.validFrom == "2026-02-12")

end SgGlobal.Y2026
