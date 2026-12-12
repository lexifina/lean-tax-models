import ToGlobal.Pit
import TaxKernel.Global2
import TaxKernel.WellFormed

/-!
# Tonga 2025: consumption tax (5111); excise not modelled

Source: Consumption Tax Act 2003 (Act 29 of 2003), bilingual text published by the Ministry of Revenue and Customs
(`revenue.gov.to/sites/default/files/inline-files/ConsumptionTaxAct2003.pdf`, fetched 2026-11-21;
`to/law/to_consumption_tax_act2003.pdf`, sha256 in `SHA256SUMS`).
* **s. 5 (3) (a)**: "The rate of Consumption Tax shall be 15% provided that Chief Commissioner with the consent of Privy
  Council may by Order direct what shall be an exempt import, exempt supply or a zero rated supply".
* **s. 6 (1)**: registration where taxable supplies in a 12 month period "will be $100,000 or more" / "is $100,000 or
  more" (liable from 100 000 pa'anga: kernel threshold 99 999, "at or below which a business is not liable").
* The Ministry's page "Consumption Tax Overview" (fetched 2026-11-21): CT "at the rate of 15% with effect from 1st April
  2005".
Exempt and zero-rated supplies are fixed by Orders under s. 5 (3) (a), which were not read: every basket good is taxed at
15 % (flagged). Grade B: the Act text is not a dated 2025 consolidation.
-/

namespace ToGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { name := "Consumption Tax", standard := 1500, threshold := 99999,
    classOf := fun gd => match gd with
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "Consumption Tax Act 2003 s. 5 (3) (a) (15 %), s. 6 (1) ($100,000 or more)"

/-! ## Excise tax (5121; 2025 fix, builder 6, research K to 1, grade B)
Excise Tax Act (Cap. 11.04), Excise Tax Order 2008 as amended by the Excise Tax (Amendment) (No. 2) Order 2020 (in force
1.7.2020; ago.gov.to via the Internet Archive): imported tobacco and cigarettes (2401.x.90, 2402.x.90, 2403.x.90) TOP 750
per kg; tobacco products manufactured in Tonga (2402.10.10, 2402.20.19, 2402.90.10) TOP 580 per kg; petroleum fuels
(2710.12, 2710.19, 2710.20, 2710.9x) 75 seniti per litre. The Excise Tax (Amendment) Order 2022 sets TOP 300 per kg for
cigarettes made in Tonga from locally grown tobacco (2402.20.11; listed). No 2023-2026 excise order was found in the
captures (partial): grade B. Tobacco is taxed per kg: computed when the line gives the mass (`massG`); no statutory stick
mass. Alcohol (chapter 22 rows not read) and motor vehicles (35 seniti per cc by model year): listed. -/
def exciseRules : List ExciseRule :=
  [{ good := .cigarettes, name := "Excise tax (tobacco, imported)", perKgNum := 750, imported := some true,
     statute := "Excise Tax Order as amended by Order 2020 No. 2, 2402.20.90: TOP 750 per kg (imported)" },
   { good := .tobaccoOther, name := "Excise tax (tobacco, imported)", perKgNum := 750, imported := some true,
     statute := "Excise Tax Order as amended by Order 2020 No. 2, 2401.x.90, 2402.10.90, 2403.x.90: TOP 750 per kg (imported)" },
   { good := .cigarettes, name := "Excise tax (tobacco, made in Tonga)", perKgNum := 580, imported := some false,
     statute := "Excise Tax Order as amended by Order 2020 No. 2, 2402.20.19: TOP 580 per kg (manufactured in Tonga)" },
   { good := .tobaccoOther, name := "Excise tax (tobacco, made in Tonga)", perKgNum := 580, imported := some false,
     statute := "Excise Tax Order as amended by Order 2020 No. 2, 2402.10.10, 2402.90.10: TOP 580 per kg (manufactured in Tonga)" },
   { good := .petrol, name := "Excise tax (petroleum fuels)", perUnitNum := 75, perUnitDen := 100,
     statute := "Excise Tax Order as amended by Order 2020 No. 2, 2710.12: 75 seniti per litre" },
   { good := .diesel, name := "Excise tax (petroleum fuels)", perUnitNum := 75, perUnitDen := 100,
     statute := "Excise Tax Order as amended by Order 2020 No. 2, 2710.19: 75 seniti per litre" },
   { good := .heatingOil, name := "Excise tax (petroleum fuels)", perUnitNum := 75, perUnitDen := 100,
     statute := "Excise Tax Order as amended by Order 2020 No. 2, 2710.19: 75 seniti per litre" }]

def families : List Family :=
  [{ name := "5111 Consumption Tax", covers := [.vat],
     run := fun _ g _ =>
       (if g.consumption.isEmpty then [] else [vat.basketCharge g.consumption vatStatute])
       ++ (if g.entity == .company && !g.company.sales.isEmpty then [vat.businessCharge g.company vatStatute] else []) },
   { exciseRuleFamily "Excise tax" exciseRules with run := fun _ g _ => (exciseRuleCharges exciseRules g).filter (0 < ·.due) }]

def absent : List Absent :=
  []

def notes : List String := ["TO 5111: Consumption Tax Act 2003 s. 5 (3) (a), s. 6 (1)"]

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if !g.consumption.isEmpty then ["Consumption Tax exempt and zero-rated supplies are set by Orders under s. 5 (3) (a) (not read): every good taxed at 15 %"] else [])
  ++ (if g.consumption.any (fun s => s.good == .spirits || s.good == .wine || s.good == .beer) then ["5121 Excise tax: alcohol (chapter 22 rows of the Excise Tax Order) not computed (grade C)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .cigarettes || s.good == .tobaccoOther) then ["5121 Excise tax: tobacco is taxed per kg (TOP 750 imported, 580 made in Tonga, 300 locally grown): computed only when the line gives the mass (massG); cigarettes from locally grown tobacco charged at 580 (grade B)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .food, amount := 1150 } == 150
def dx (y : Nat) (s : Spend) (x : SpendX) : List Int := (exciseRules.filter (·.appliesTo y s x)).map (·.duty y s x)
-- 100 litres of petrol or diesel x 75 seniti = 75; 2 kg of imported tobacco x 750 = 1500, made in Tonga x 580 = 1160
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dx 2025 { good := .petrol, amount := 0, quantity := 100000 } { date := "2025-09-01" } == [75]
#guard dx 2025 { good := .diesel, amount := 0, quantity := 100000 } { date := "2025-09-01" } == [75]
#guard dx 2025 { good := .cigarettes, amount := 0, quantity := 2000000 } { date := "2025-09-01", massG := 2000, imported := true } == [1500]
#guard dx 2025 { good := .cigarettes, amount := 0, quantity := 2000000 } { date := "2025-09-01", massG := 2000 } == [1160]
-- no mass given: nothing computed (listed)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dx 2025 { good := .cigarettes, amount := 0, quantity := 2000000 } { date := "2025-09-01" } == [0]
#guard vat.net { turnover := 99999, sales := [{ good := .other, net := 99999 }] } == 0
#guard vat.net { turnover := 100000, sales := [{ good := .other, net := 100000 }] } == 15000

end ToGlobal.Consumption
