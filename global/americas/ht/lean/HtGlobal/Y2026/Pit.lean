import HtGlobal.Pit

/-! Key 2026 = fiscal year 2025-26 (1.10.2025-30.9.2026). The barème of the décret du 29 septembre 2005 art. 149 A
(0 / 10 / 15 / 25 / 30 % on 60 000 / 240 000 / 480 000 / 1 000 000 gourdes; DGI consolidated text,
`law/dgi_decret_ir_2005_consolide.txt`, sha256 211629998cbb30ca) is the one in force through fiscal year 2025-26: MEF,
Comité de politique fiscale report, July 2026 ("Mise en place du barème actuellement en vigueur"; RESEARCH_ERRATA ht
reviewer C3, A). The Code fiscal of 30.9.2026 (art. 132 barème) applies from 1.10.2026 (art. 540): key 2027. `out26` is
the 2025-fix `out25` (same barème, same 1.x CAS and declaration reading) with the fiscal-year label of key 2026. -/
namespace HtGlobal.Y2026
open TaxKernel HtTax

def out26 (c : HouseholdLine) : Out :=
  let ps := c.adults.map HtGlobal.person25
  let unsup :=
    (if c.interest ≠ 0 || c.rentalIncome ≠ 0 || c.capitalGains ≠ 0 then
      ["interest, rents and gains (categorical rules, withholding) not modelled"] else []) ++
    (if c.dividends ≠ 0 then ["dividends: read as income distributed by a company, 20 % final withholding (décret du 29.9.2005 art. 113), counted in the income tax"] else []) ++
    (if (c.adults.map (·.selfEmployment)).any (· ≠ 0) then ["BIC/BNC rules (forfait, art. 62-65) not modelled: self-employment added to global income"] else [])
  -- Décret du 29 septembre 2005 art. 113: «Les revenus distribués ou dividendes feront l'objet de la part de la
  -- société d'une retenue libératoire de 20%» (DGI consolidated text).
  let divTax := (if c.dividends > 0 then c.dividends else 0) * 20 / 100
  Out.make c "HT" "HTG" (sumInts (ps.map (·.tax)) + divTax) (surtaxes := [("caisseAssistanceSociale", sumInts (ps.map (·.cas)))])
    (employeeSocial := sumInts (ps.map (·.ona)))
    (detail := [Out.d "taxableIncome" (sumInts (ps.map (·.base))),
      Out.dStr "year" "fiscal year 2025-26 (key 2026): bareme of the decret du 29 septembre 2005 art. 149 A (MEF CPF report July 2026)",
      Out.dStr "note" "decret 2005 art. 149 A 0/10/15/25/30 % on 60 000 / 240 000 / 480 000 / 1 000 000; separate declaration and CAS 1 % deducted as in the Code fiscal 2026 (art. 3, 243, 126 1. c.)"])
    (unsupported := unsup ++ ["CAS 1 %, its deduction and separate declaration taken from the Code fiscal 2026 text: the 2025-26 provisions not read (grade C)",
      "art. 126 deductions (rent, mortgage interest, insurance, school fees) need inputs"])

/-- The 1.x country with the 2005 barème for fiscal year 2025-26. -/
def country26 : Country := { HtTax.country with year := "2025-26", compute := out26, computeWith := fun _ c => out26 c }

def pitEvidence : String :=
  "Décret du 29.9.2005 art. 149 A barème 0/10/15/25/30 % on 60 000 / 240 000 / 480 000 / 1 000 000 gourdes (DGI consolidated text, law/dgi_decret_ir_2005_consolide.txt sha256 211629998cbb30ca) in force through fiscal year 2025-26: MEF Comité de politique fiscale report July 2026 (research ht C3, A); Code fiscal 30.9.2026 only from 1.10.2026 (art. 540)"

/-- A one-adult household with wages `w`. -/
def hh (w : Int) : HouseholdLine := { id := "g", adults := [{ age := 40, wages := w }] }

-- 600 000 of wages: CAS 6 000, base 594 000: 54 000 + 25 % x 114 000 = 82 500 in keys 2025 and 2026;
-- key 2027 (Code fiscal 2026 art. 132): 12 % x 180 000 + 18 % x 18 000 = 24 840 (base less CAS 1 % and ONA 6 %)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (out26 (hh (600000))).incomeTax == 73500
#guard (HtGlobal.out25 (hh (600000))).incomeTax == 73500
#guard (HtTax.country.compute (hh (600000))).incomeTax == 24840
-- band edges (base = wages less CAS 1 %): 1 000 000 base -> 184 000 in key 2026
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [60000, 240000, 480000, 1000000].map (fun b => (out26 (hh (b * 100 / 99))).incomeTax) ==
  [60000, 240000, 480000, 1000000].map (fun b => (HtGlobal.out25 (hh (b * 100 / 99))).incomeTax)
#guard (out26 (hh (0))).incomeTax == 0
-- Pin of the art. 113 dividend rate: dividends 123,457 G, no wages: 20 % x 123,457 = 24,691.4 -> 24,691.
-- provenance: statute (décret du 29.9.2005 art. 113 «retenue libératoire de 20%», law/dgi_decret_ir_2005_consolide.txt line 1661)
#guard (out26 { id := "g", adults := [{ age := 40 }], dividends := 123457 }).incomeTax == 24691
end HtGlobal.Y2026
