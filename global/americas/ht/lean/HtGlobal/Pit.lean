import HtTax.Legacy
import TaxKernel.Global
import AmerCommon
import TaxKernel.WellFormed

/-! 2025 fix (2026-11-22, found by the 2026 work, FIXES_2025.md ht). The 1.x model is the Code fiscal of 30.9.2026 (in
force 1.10.2026, art. 540): fiscal year 2026-27. Key 2025 (fiscal year 2024-25) falls under the barème of the décret du
29 septembre 2005, in force through fiscal year 2025-26 (MEF, Comité de politique fiscale, July 2026: "Mise en place du
barème actuellement en vigueur"; research ht.json, A). Décret 2005 art. 149 A (DGI consolidated text, `law/
dgi_decret_ir_2005_consolide.txt`, sha256 211629998cbb30ca): "1.00 60,000.00 0% / 60,001.00 240,000.00 10% / 240,001.00
480,000.00 15% / 480,001.00 1,000,000.00 25% / Au delà de 1,000,000.00 30%". The vendored 1.x code is not edited:
`out25` is the 1.x `out` (HtTax/Basic.lean, copied) with the 2005 barème and its notes; the CAS levy and the separate
declaration stay as the 1.x reads them (2024-25 texts not read). Key 2027 keeps the 1.x model (Y2027/Model.lean `.line`). -/
namespace HtGlobal
open TaxKernel HtTax

/-- Décret du 29 septembre 2005 art. 149 A. -/
def sched2005 : Schedule := Schedule.ofList [(0, 0), (60000, 1000), (240000, 1500), (480000, 2500), (1000000, 3000)]

-- provenance: property (well-formedness of the parameter record)
theorem sched2005_valid : TaxKernel.Schedule.wf sched2005 = true := by decide

def person25 (a : Adult) : HtTax.Person :=
  let p := HtTax.person a
  { p with tax := sched2005.tax Rule.unitDown p.base }

def out25 (c : Canon) : Out :=
  let ps := c.adults.map person25
  let unsup :=
    (if c.interest ≠ 0 || c.dividends ≠ 0 || c.rentalIncome ≠ 0 || c.capitalGains ≠ 0 then
      ["capital and property income (categorical rules, withholding) not modelled"] else []) ++
    (if (c.adults.map (·.selfEmployment)).any (· ≠ 0) then ["BIC/BNC rules (forfait, art. 62-65) not modelled: self-employment added to global income"] else [])
  Out.make c "HT" "HTG" (sumInts (ps.map (·.tax))) (surtaxes := [("caisseAssistanceSociale", sumInts (ps.map (·.cas)))])
    (employeeSocial := sumInts (ps.map (·.ona)))
    (detail := [Out.d "taxableIncome" (sumInts (ps.map (·.base))),
      Out.dStr "year" "fiscal year 2024-25 (key 2025): bareme of the decret du 29 septembre 2005 art. 149 A (2025 fix 2026-11-22)",
      Out.dStr "note" "decret 2005 art. 149 A 0/10/15/25/30 % on 60 000 / 240 000 / 480 000 / 1 000 000; separate declaration and CAS 1 % deducted as in the Code fiscal 2026 (art. 3, 243, 126 1. c.)"])
    (unsupported := unsup ++ ["CAS 1 %, its deduction and separate declaration taken from the Code fiscal 2026 text: the 2024-25 provisions not read (grade C)",
      "art. 126 deductions (rent, mortgage interest, insurance, school fees) need inputs"])

/-- The 1.x country with the 2005 barème (2025 fix). -/
def country25 : Country := { HtTax.country with year := "2024-25", compute := out25, computeWith := fun _ c => out25 c }

-- 2025 fix guards: art. 149 A band edges; 600 000 of wages: CAS 6 000, ONA 6 % 36 000, base 558 000: 54 000 + 25 % x 78 000 = 73 500
-- (Code fiscal 2026: 12 % x 180 000 + 18 % x 18 000 = 24 840)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [60000, 240000, 480000, 1000000, 2000000].map (sched2005.tax Rule.unitDown) == [0, 18000, 54000, 184000, 484000]
#guard (person25 { age := 40, wages := 600000 }).tax == 73500
#guard (HtTax.person { age := 40, wages := 600000 }).tax == 24840
end HtGlobal

namespace HtGlobal
open TaxKernel TaxKernel.Global Lean

/-- The 1.x model with the 2005 barème (`ofCountry`; 2025 fix 2026-11-22). -/
def base : GlobalModel := GlobalModel.ofCountry country25

/-- The 1.x income tax (income tax + surtaxes + local income tax) of a household: for stacking (`stackedTax`). -/
def pitOf (args : List String) (c : Canon) : Int := jsonIncomeTax (base.pit args c)

end HtGlobal
