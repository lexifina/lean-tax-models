import VnGlobal.Model
import VnGlobal.FamilyIds

/-! # Viet Nam 2026: corporate income tax (1200). Builder 3, sixth session.
Nghị quyết 43/2026/QH16 and Nghị định 398/2026 (research D2, `vn.json` entry 5, A): CIT payable for the tax periods 2026
and 2027 is reduced by 30 % for enterprises with annual revenue up to VND 10 bn (the model reads the line's `turnover`, as
the 2025 rate bands do); Luật 67/2025/QH15 art. 10 rates unchanged. Withholding on payments to non-residents (entry 6) was
not read for 2026: the 2026 family drops those charges and lists them (grade C). -/

namespace VnGlobal.Y2026
open TaxKernel TaxKernel.Global

/-- 70 % of the art. 10 rate up to VND 10 bn of revenue: 15 % -> 10.5 %, 17 % -> 11.9 % (exact in basis points). -/
def rateOf26 (co : Company) : Int :=
  if co.turnover ≤ 10000000000 then 7 * VnGlobal.Corporate.rateOf co / 10 else VnGlobal.Corporate.rateOf co

def cit26 (co : Company) : CorpRegime := { VnGlobal.Corporate.cit co with sched := Schedule.flat (rateOf26 co) }

/-- The art. 10 rate from the preceding period's revenue (`VnGlobal.Corporate.rateRevenue`); the 30 % reduction of
Nghị quyết 43/2026/QH16 art. 2 (2) from the year's own revenue («mức doanh thu hằng năm của năm 2026, năm 2027 không
quá 10 tỷ đồng»). -/
def cit26G (g : CanonGlobal) : CorpRegime :=
  let base := VnGlobal.Corporate.rateOf { g.company with turnover := VnGlobal.Corporate.rateRevenue g }
  { VnGlobal.Corporate.cit g.company with
    sched := Schedule.flat (if g.company.turnover ≤ 10000000000 then 7 * base / 10 else base) }

def citStatute26 : String :=
  VnGlobal.Corporate.citStatute ++ "; Nghị quyết 43/2026/QH16, Nghị định 398/2026: CIT payable for the tax periods 2026-2027 reduced by 30 % where annual revenue is up to VND 10 bn"

/-- Withholding on payments to non-residents for 2026 (builder B1, reviewer R1 vn 6, A): Nghị định 320/2025/NĐ-CP art. 12 (3)
(Công báo 28.12.2025, from tax period 2025) keeps the foreign-contractor CIT rates (services 5 %, royalties 10 %, interest
5 %); the charges of the PIT-law rules (non-resident individuals) are dropped and listed grade C (the 2025 PIT law,
from 1.7.2026, not read). -/
def whtEv : String :=
  "; 2026: Nghị định 320/2025/NĐ-CP art. 12 (3) keeps services 5 %, royalties 10 %, interest 5 % (from tax period 2025)"

def whtCharges26 (co : Company) : List Charge :=
  ((VnGlobal.Corporate.wht.charges co).filter fun ch => !ch.isId VnGlobal.Corporate.pitLawWhtId).map fun ch =>
    if ch.isId VnGlobal.Corporate.citLawWhtId then { ch with statute := ch.statute ++ whtEv } else ch

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard VnGlobal.Corporate.wht.amount { kind := .services, amount := 1000000 } == 50000

def corporateFamilies26 : List Family :=
  [{ name := "1200 corporate income tax and withholding", id := some VnGlobal.FamilyIds.fam1200CorporateIncomeTaxAndWithholding, covers := [.cit],
     run := fun _ g _ => if g.entity != .company then [] else [(cit26G g).citCharge g.company citStatute26] ++ whtCharges26 g.company }]

def whtUnread (g : CanonGlobal) : List String :=
  if g.entity == .company && (VnGlobal.Corporate.wht.charges g.company).any (fun ch => ch.isId VnGlobal.Corporate.pitLawWhtId) then
    ["1200/1100 Withholding on payments to non-resident individuals (PIT Law art. 27, 30): 2026 not read (the 2025 PIT law applies from 1.7.2026): not charged (grade C)"]
  else []

def co (t : Int) : Company := { profit := 1000000, turnover := t }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (cit26 (co 2000000000)).citTax (co 2000000000) == 105000
#guard (VnGlobal.Corporate.cit (co 2000000000)).citTax (co 2000000000) == 150000
#guard (cit26 (co 5000000000)).citTax (co 5000000000) == 119000
-- the VND 10 bn edge: reduced at 10 bn, not above (2025: 17 % on both sides)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (cit26 (co 10000000000)).citTax (co 10000000000) == 119000
#guard (cit26 (co 10000000001)).citTax (co 10000000001) == 170000
#guard (VnGlobal.Corporate.cit (co 10000000000)).citTax (co 10000000000) == 170000
#guard (cit26 (co 60000000000)).citTax (co 60000000000) == 200000

end VnGlobal.Y2026
