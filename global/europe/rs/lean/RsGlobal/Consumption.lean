import RsGlobal.Pit
import TaxKernel.Global2.ExciseRule
import TaxKernel.WellFormed

/-!
# RS 2025 & 2026: 5111 Porez na dodatu vrednost (PDV) & 5121 Akcize

## 5111 PDV
Source: Zakon o porezu na dodatu vrednost (`rs/law/pdv.html`; serbia-law `zakon/2004/84-25/clan-023.md`, unchanged to 2026).
* čl. 23 st. 1: "Општа стопа ПДВ ... износи 20%"; st. 2: 10 % on basic foods (t. 1-2), medicines (t. 3), textbooks (t. 7),
  daily newspapers (t. 8), monographic/serial publications (t. 9), accommodation (t. 11), natural gas (t. 13), heat (t. 13а),
  piped drinking water (t. 15), passenger transport (t. 20).
* čl. 33: registration threshold 8.000.000 RSD.

## 5121 Akcize (2025 & 2026, national)
Sources:
* *Zakon o akcizama* ("Sl. glasnik RS", br. 22/2001 ... 94/2024, 10/2025, 12/2025, 109/2025, 12/2026), consolidated text
  `owners/RS/law/paragraf_akcize_2026.html`.
* Official Serbian Tax Administration (`purs.gov.rs/pravna-lica/pregled-propisa/uputstva/9831/uskladjeni-dinarski-iznosi-akciza.html`):
  - Jan 2025 (SG 30/2024, an archived copy `2025-02-07`, `purs_akcize_wb20250207.html`): petrol 67,22 din/L, diesel 69,12 din/L,
    beer 30,72 din/L, spirits 53.746,20 din/hl pure alcohol.
  - Feb–Dec 2025 (Notice 05 br. 43-1025/2025, SG 10/2025 & 12/2025, an archived copy `2025-06-07`, `purs_akcize_wb20250607.html`;
    effective 2025-02-01, fuel 2025-02-07): petrol 70,11 din/L, diesel 72,09 din/L, beer 32,04 din/L,
    spirits 56.057,29 din/hl pure alcohol; cigarettes art. 40a: 103,65 din/pack (H1 2025), 105,40 din/pack (H2 2025) + 33 % art. 40b.
  - 2026 (Notice 05 br. 43-1122/2026, SG 12/2026, live `purs_akcize_2026.html`, effective 2026-02-15; Jan–14 Feb 2026 uses
    the 2025 rates): petrol 72,00 din/L, diesel 74,04 din/L, beer 32,91 din/L, spirits 57.570,84 din/hl pure alcohol;
    cigarettes art. 40a (SG 109/2025): 106,90 din/pack (H1 2026), 108,40 din/pack (H2 2026) + 33 % art. 40b.
* Electricity (čl. 40i–40k): 7,5 % on electricity price before excise and VAT (`.beforeTax`, VAT 20 %) in both 2025 and 2026.
* Wine (čl. 12): still and sparkling wine are not excisable (0).
-/

namespace RsGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { name := "Porez na dodatu vrednost", standard := 2000, reduced := 1000, threshold := 8000000,
    classOf := fun gd => match gd with
      | .food | .medicines | .newspapers | .books | .hotels | .water | .gas | .transport => .reduced
      | .health | .education | .financial | .insurance | .rent => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "Zakon o porezu na dodatu vrednost čl. 23 (20 %, 10 %); čl. 25 (oslobođenja); čl. 33 (8.000.000 dinara)"

def exciseRules25 : List ExciseRule :=
  [-- Petrol (unleaded, art. 9(1)(2)): 67.22 din/L to 2025-02-06, 70.11 din/L from 2025-02-07
   { good := .petrol, name := "Akciza na bezolovni benzin", perUnitNum := 6722, perUnitDen := 100,
     validFrom := some (TaxKernel.Global.CalDay.ymd 2025 1 1), validTo := some (TaxKernel.Global.CalDay.ymd 2025 2 7),
     statute := "Zakon o akcizama čl. 9 st. 1 t. 2 (SG RS 30/2024, do 06.02.2025): 67,22 din/lit" },
   { good := .petrol, name := "Akciza na bezolovni benzin", perUnitNum := 7011, perUnitDen := 100,
     validFrom := some (TaxKernel.Global.CalDay.ymd 2025 2 7), validTo := some (TaxKernel.Global.CalDay.ymd 2026 1 1),
     statute := "Zakon o akcizama čl. 9 st. 1 t. 2 (SG RS 10/2025, 12/2025, od 07.02.2025): 70,11 din/lit" },
   -- Diesel (gas oils, art. 9(1)(3)): 69.12 din/L to 2025-02-06, 72.09 din/L from 2025-02-07
   { good := .diesel, name := "Akciza na gasna ulja (dizel)", perUnitNum := 6912, perUnitDen := 100,
     validFrom := some (TaxKernel.Global.CalDay.ymd 2025 1 1), validTo := some (TaxKernel.Global.CalDay.ymd 2025 2 7),
     statute := "Zakon o akcizama čl. 9 st. 1 t. 3 (SG RS 30/2024, do 06.02.2025): 69,12 din/lit" },
   { good := .diesel, name := "Akciza na gasna ulja (dizel)", perUnitNum := 7209, perUnitDen := 100,
     validFrom := some (TaxKernel.Global.CalDay.ymd 2025 2 7), validTo := some (TaxKernel.Global.CalDay.ymd 2026 1 1),
     statute := "Zakon o akcizama čl. 9 st. 1 t. 3 (SG RS 10/2025, 12/2025, od 07.02.2025): 72,09 din/lit" },
   -- Beer (art. 12(4), 12a(2)(2)): 30.72 din/L Jan 2025, 32.04 din/L from 2025-02-01
   { good := .beer, name := "Akciza na pivo", perUnitNum := 3072, perUnitDen := 100,
     validFrom := some (TaxKernel.Global.CalDay.ymd 2025 1 1), validTo := some (TaxKernel.Global.CalDay.ymd 2025 2 1),
     statute := "Zakon o akcizama čl. 12a st. 2 t. 2 (SG RS 30/2024, jan. 2025): 30,72 din/lit" },
   { good := .beer, name := "Akciza na pivo", perUnitNum := 3204, perUnitDen := 100,
     validFrom := some (TaxKernel.Global.CalDay.ymd 2025 2 1), validTo := some (TaxKernel.Global.CalDay.ymd 2026 1 1),
     statute := "Zakon o akcizama čl. 12a st. 2 t. 2 (SG RS 10/2025, od 01.02.2025): 32,04 din/lit" },
   -- Spirits (art. 12a(1), per hl pure alcohol = /100 per L pure alcohol): 53746.20 Jan 2025, 56057.29 from 2025-02-01
   { good := .spirits, name := "Akciza na jaka alkoholna pića", perUnitNum := 5374620, perUnitDen := 10000,
     onPureAlcohol := true, validFrom := some (TaxKernel.Global.CalDay.ymd 2025 1 1), validTo := some (TaxKernel.Global.CalDay.ymd 2025 2 1),
     statute := "Zakon o akcizama čl. 12a st. 1 (SG RS 30/2024, jan. 2025): 53.746,20 din/hl čistog alkohola" },
   { good := .spirits, name := "Akciza na jaka alkoholna pića", perUnitNum := 5605729, perUnitDen := 10000,
     onPureAlcohol := true, validFrom := some (TaxKernel.Global.CalDay.ymd 2025 2 1), validTo := some (TaxKernel.Global.CalDay.ymd 2026 1 1),
     statute := "Zakon o akcizama čl. 12a st. 1 (SG RS 10/2025, od 01.02.2025): 56.057,29 din/hl čistog alkohola" },
   -- Wine (art. 12): not subject to excise
   { good := .wine, name := "Akciza na vino (nije predmet akcize)", perUnitNum := 0, perUnitDen := 1,
     statute := "Zakon o akcizama čl. 12: vino nije akcizni proizvod (0)" },
   -- Cigarettes (art. 40a specific per 20-stick pack + art. 40b 33 % ad valorem on retail price)
   { good := .cigarettes, name := "Akciza na cigarete", perUnitNum := 10365, perUnitDen := 2000,
     adValoremBp := 3300, valueBase := .retail, validFrom := some (TaxKernel.Global.CalDay.ymd 2025 1 1), validTo := some (TaxKernel.Global.CalDay.ymd 2025 7 1),
     statute := "Zakon o akcizama čl. 40a, 40b (SG RS 10/2025, H1 2025): 103,65 din/pak (20 kom) + 33 %" },
   { good := .cigarettes, name := "Akciza na cigarete", perUnitNum := 10540, perUnitDen := 2000,
     adValoremBp := 3300, valueBase := .retail, validFrom := some (TaxKernel.Global.CalDay.ymd 2025 7 1), validTo := some (TaxKernel.Global.CalDay.ymd 2026 1 1),
     statute := "Zakon o akcizama čl. 40a, 40b (SG RS 10/2025, H2 2025): 105,40 din/pak (20 kom) + 33 %" },
   -- Smoking tobacco & other tobacco products CN 2403 (art. 40d): 43 % ad valorem on retail price (since 2016-01-01)
   { good := .tobaccoOther, name := "Akciza na duvan za pušenje i ostale duvanske prerađevine",
     adValoremBp := 4300, valueBase := .retail,
     statute := "Zakon o akcizama čl. 40d st. 1 t. 5 (CT 2403): 43 % od maloprodajne cene" },
   -- Electricity (art. 40i-40k): 7.5 % on price before excise and 20 % VAT
   { good := .electricity, name := "Akciza na električnu energiju", adValoremBp := 750,
     valueBase := .beforeTax, vatBp := 2000,
     statute := "Zakon o akcizama čl. 40i–40k: 7,5 % na cenu električne energije bez akcize i PDV" },
   -- Heating oil (gas oils used for heating, net after art. 9(5)(1)(2) REF-G refund): 8.30 din/L Jan 2025, 8.66 din/L from 2025-02-01
   { good := .heatingOil, name := "Akciza na gasna ulja za grejanje (neto posle refakcije)", perUnitNum := 830, perUnitDen := 100,
     validFrom := some (TaxKernel.Global.CalDay.ymd 2025 1 1), validTo := some (TaxKernel.Global.CalDay.ymd 2025 2 1),
     statute := "Zakon o akcizama čl. 9 st. 1 t. 3 i st. 5 t. 1(2) (SG RS 30/2024, jan. 2025): neto 8,30 din/lit" },
   { good := .heatingOil, name := "Akciza na gasna ulja za grejanje (neto posle refakcije)", perUnitNum := 866, perUnitDen := 100,
     validFrom := some (TaxKernel.Global.CalDay.ymd 2025 2 1), validTo := some (TaxKernel.Global.CalDay.ymd 2026 1 1),
     statute := "Zakon o akcizama čl. 9 st. 1 t. 3 i st. 5 t. 1(2) (SG RS 10/2025, od 01.02.2025): neto 8,66 din/lit" },
   -- Natural gas for heating (art. 40nj, 40o(1)): 68.11 din/MWh Jan 2025, 71.04 din/MWh from 2025-02-01 (per kWh = /1000)
   { good := .gas, name := "Akciza na prirodni gas za grejanje", perUnitNum := 6811, perUnitDen := 100000,
     validFrom := some (TaxKernel.Global.CalDay.ymd 2025 1 1), validTo := some (TaxKernel.Global.CalDay.ymd 2025 2 1),
     statute := "Zakon o akcizama čl. 40nj, 40o st. 1 (SG RS 30/2024, jan. 2025): 68,11 din/MWh za grejanje" },
   { good := .gas, name := "Akciza na prirodni gas za grejanje", perUnitNum := 7104, perUnitDen := 100000,
     validFrom := some (TaxKernel.Global.CalDay.ymd 2025 2 1), validTo := some (TaxKernel.Global.CalDay.ymd 2026 1 1),
     statute := "Zakon o akcizama čl. 40nj, 40o st. 1 (SG RS 10/2025, od 01.02.2025): 71,04 din/MWh za grejanje" }]

def exciseRules26 : List ExciseRule :=
  [-- Petrol: 70.11 din/L to 2026-02-14, 72.00 din/L from 2026-02-15 (SG 12/2026)
   { good := .petrol, name := "Akciza na bezolovni benzin", perUnitNum := 7011, perUnitDen := 100,
     validFrom := some (TaxKernel.Global.CalDay.ymd 2026 1 1), validTo := some (TaxKernel.Global.CalDay.ymd 2026 2 15),
     statute := "Zakon o akcizama čl. 9 st. 1 t. 2 (SG RS 10/2025, do 14.02.2026): 70,11 din/lit" },
   { good := .petrol, name := "Akciza na bezolovni benzin", perUnitNum := 7200, perUnitDen := 100,
     validFrom := some (TaxKernel.Global.CalDay.ymd 2026 2 15), validTo := some (TaxKernel.Global.CalDay.ymd 2027 1 1),
     statute := "Zakon o akcizama čl. 9 st. 1 t. 2 (SG RS 12/2026, od 15.02.2026): 72,00 din/lit" },
   -- Diesel: 72.09 din/L to 2026-02-14, 74.04 din/L from 2026-02-15 (SG 12/2026)
   { good := .diesel, name := "Akciza na gasna ulja (dizel)", perUnitNum := 7209, perUnitDen := 100,
     validFrom := some (TaxKernel.Global.CalDay.ymd 2026 1 1), validTo := some (TaxKernel.Global.CalDay.ymd 2026 2 15),
     statute := "Zakon o akcizama čl. 9 st. 1 t. 3 (SG RS 10/2025, do 14.02.2026): 72,09 din/lit" },
   { good := .diesel, name := "Akciza na gasna ulja (dizel)", perUnitNum := 7404, perUnitDen := 100,
     validFrom := some (TaxKernel.Global.CalDay.ymd 2026 2 15), validTo := some (TaxKernel.Global.CalDay.ymd 2027 1 1),
     statute := "Zakon o akcizama čl. 9 st. 1 t. 3 (SG RS 12/2026, od 15.02.2026): 74,04 din/lit" },
   -- Beer: 32.04 din/L to 2026-02-14, 32.91 din/L from 2026-02-15 (SG 12/2026)
   { good := .beer, name := "Akciza na pivo", perUnitNum := 3204, perUnitDen := 100,
     validFrom := some (TaxKernel.Global.CalDay.ymd 2026 1 1), validTo := some (TaxKernel.Global.CalDay.ymd 2026 2 15),
     statute := "Zakon o akcizama čl. 12a st. 2 t. 2 (SG RS 10/2025, do 14.02.2026): 32,04 din/lit" },
   { good := .beer, name := "Akciza na pivo", perUnitNum := 3291, perUnitDen := 100,
     validFrom := some (TaxKernel.Global.CalDay.ymd 2026 2 15), validTo := some (TaxKernel.Global.CalDay.ymd 2027 1 1),
     statute := "Zakon o akcizama čl. 12a st. 2 t. 2 (SG RS 12/2026, od 15.02.2026): 32,91 din/lit" },
   -- Spirits: 56057.29 to 2026-02-14, 57570.84 from 2026-02-15 (SG 12/2026)
   { good := .spirits, name := "Akciza na jaka alkoholna pića", perUnitNum := 5605729, perUnitDen := 10000,
     onPureAlcohol := true, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 1 1), validTo := some (TaxKernel.Global.CalDay.ymd 2026 2 15),
     statute := "Zakon o akcizama čl. 12a st. 1 (SG RS 10/2025, do 14.02.2026): 56.057,29 din/hl čistog alkohola" },
   { good := .spirits, name := "Akciza na jaka alkoholna pića", perUnitNum := 5757084, perUnitDen := 10000,
     onPureAlcohol := true, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 2 15), validTo := some (TaxKernel.Global.CalDay.ymd 2027 1 1),
     statute := "Zakon o akcizama čl. 12a st. 1 (SG RS 12/2026, od 15.02.2026): 57.570,84 din/hl čistog alkohola" },
   -- Wine (art. 12): not subject to excise
   { good := .wine, name := "Akciza na vino (nije predmet akcize)", perUnitNum := 0, perUnitDen := 1,
     statute := "Zakon o akcizama čl. 12: vino nije akcizni proizvod (0)" },
   -- Cigarettes (art. 40a SG 109/2025 + art. 40b 33 %)
   { good := .cigarettes, name := "Akciza na cigarete", perUnitNum := 10690, perUnitDen := 2000,
     adValoremBp := 3300, valueBase := .retail, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 1 1), validTo := some (TaxKernel.Global.CalDay.ymd 2026 7 1),
     statute := "Zakon o akcizama čl. 40a, 40b (SG RS 109/2025, H1 2026): 106,90 din/pak (20 kom) + 33 %" },
   { good := .cigarettes, name := "Akciza na cigarete", perUnitNum := 10840, perUnitDen := 2000,
     adValoremBp := 3300, valueBase := .retail, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 7 1), validTo := some (TaxKernel.Global.CalDay.ymd 2027 1 1),
     statute := "Zakon o akcizama čl. 40a, 40b (SG RS 109/2025, H2 2026): 108,40 din/pak (20 kom) + 33 %" },
   -- Smoking tobacco & other tobacco products CN 2403 (art. 40d): 43 % ad valorem on retail price (unchanged in 2026)
   { good := .tobaccoOther, name := "Akciza na duvan za pušenje i ostale duvanske prerađevine",
     adValoremBp := 4300, valueBase := .retail,
     statute := "Zakon o akcizama čl. 40d st. 1 t. 5 (CT 2403): 43 % od maloprodajne cene" },
   -- Electricity (art. 40i-40k): 7.5 % before excise and 20 % VAT
   { good := .electricity, name := "Akciza na električnu energiju", adValoremBp := 750,
     valueBase := .beforeTax, vatBp := 2000,
     statute := "Zakon o akcizama čl. 40i–40k: 7,5 % na cenu električne energije bez akcize i PDV" },
   -- Heating oil (art. 9(5)(1)(2) net after REF-G refund): 8.66 din/L to 2026-02-14, 8.89 din/L from 2026-02-15
   { good := .heatingOil, name := "Akciza na gasna ulja za grejanje (neto posle refakcije)", perUnitNum := 866, perUnitDen := 100,
     validFrom := some (TaxKernel.Global.CalDay.ymd 2026 1 1), validTo := some (TaxKernel.Global.CalDay.ymd 2026 2 15),
     statute := "Zakon o akcizama čl. 9 st. 1 t. 3 i st. 5 t. 1(2) (SG RS 10/2025, do 14.02.2026): neto 8,66 din/lit" },
   { good := .heatingOil, name := "Akciza na gasna ulja za grejanje (neto posle refakcije)", perUnitNum := 889, perUnitDen := 100,
     validFrom := some (TaxKernel.Global.CalDay.ymd 2026 2 15), validTo := some (TaxKernel.Global.CalDay.ymd 2027 1 1),
     statute := "Zakon o akcizama čl. 9 st. 1 t. 3 i st. 5 t. 1(2) (SG RS 12/2026, od 15.02.2026): neto 8,89 din/lit" },
   -- Natural gas for heating (art. 40nj, 40o(1)): 71.04 din/MWh to 2026-02-14, 72.96 din/MWh from 2026-02-15
   { good := .gas, name := "Akciza na prirodni gas za grejanje", perUnitNum := 7104, perUnitDen := 100000,
     validFrom := some (TaxKernel.Global.CalDay.ymd 2026 1 1), validTo := some (TaxKernel.Global.CalDay.ymd 2026 2 15),
     statute := "Zakon o akcizama čl. 40nj, 40o st. 1 (SG RS 10/2025, do 14.02.2026): 71,04 din/MWh za grejanje" },
   { good := .gas, name := "Akciza na prirodni gas za grejanje", perUnitNum := 7296, perUnitDen := 100000,
     validFrom := some (TaxKernel.Global.CalDay.ymd 2026 2 15), validTo := some (TaxKernel.Global.CalDay.ymd 2027 1 1),
     statute := "Zakon o akcizama čl. 40nj, 40o st. 1 (SG RS 12/2026, od 15.02.2026): 72,96 din/MWh za grejanje" }]

def exciseFamily25 : Family := exciseRuleFamily "Akcize (Zakon o akcizama)" exciseRules25 (firstOnly := false)
def exciseFamily26 : Family := exciseRuleFamily "Akcize (Zakon o akcizama)" exciseRules26 (firstOnly := false)

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5111 Porez na dodatu vrednost", covers := [.vat],
     run := fun args g prev =>
       (if g.consumption.isEmpty then [] else [vat.basketCharge g.consumption vatStatute])
       ++ (if g.entity == .company && !g.company.sales.isEmpty then [vat.businessCharge g.company vatStatute] else []) },
   exciseFamily25]

def absent : List Absent := []

def notes : List String :=
  ["RS 5111: consolidated text (Paragraf), current",
   "RS 5111 Porez na dodatu vrednost: back to B (pass 17, 2025 text read)",
   "RS gap pass: 5111 PDV: 2025 text read (čl. 23), A; natural gas and passenger transport moved to 10 %",
   "RS 5121: Zakon o akcizama čl. 9, 12, 12a, 40a-40b, 40i-40k (2025 SG RS 30/2024 & 10/2025 & 12/2025; 2026 SG RS 109/2025 & 12/2026; purs.gov.rs 9831, A)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => s.good == .food) then ["food at 10 % (čl. 23 st. 2: bread, milk, flour, sugar, oils ...); other food 20 %"] else [])
  ++ (if g.consumption.any (fun s => s.good == .cigarettes) then ["5121 cigarettes: specific + 33 % ad valorem applied (čl. 40a-40b); half-yearly weighted-average minimum excise floor (separate Government Decision) not modelled"] else [])
  ++ (if g.consumption.any (fun s => s.good == .beer && s.abvBp == 0) then ["5121 beer: non-alcoholic beer ≤ 0.5 % ABV exemption (čl. 12 st. 4) not applied when abvBp is absent"] else [])
  ++ (if g.consumption.any (fun s => s.good == .tobaccoOther) then ["5121 tobaccoOther: 43 % ad valorem on retail price applied (čl. 40d, CT 2403); half-yearly minimum excise floor (čl. 10(4)-(5)) and per-stick cigars/cigarillos (čl. 40g) not modelled"] else [])
  ++ (if g.consumption.any (fun s => s.good == .heatingOil) then ["5121 heatingOil: net heating excise after REF-G refund applied (čl. 9(5)(1)(2)); upfront collection of full gas-oil excise before refund not separated"] else [])
  ++ (if g.consumption.any (fun s => s.good == .gas) then ["5121 gas: heating rate applied (čl. 40o(1)); motor-vehicle CNG rate (1 180.59 / 1 231.36 / 1 264.61 din/MWh) not modelled"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 12000 } == 2000
#guard vat.embedded { good := .food, amount := 11000 } == 1000
#guard vat.net { turnover := 8000000, sales := [{ good := .other, net := 8000000 }] } == 0
#guard vat.embedded { good := .gas, amount := 11000 } == 1000
#guard vat.embedded { good := .transport, amount := 11000 } == 1000

-- 2025 & 2026 excise guards (dated purchases across indexation boundaries + electricity + wine=0)
private def sp (yr : Nat) (gd : Good) (amt qty abv : Int) (dt : String) : CanonGlobal :=
  { id := "e", year := yr, entity := .household, household := { id := "e" },
    consumption := [{ good := gd, amount := amt, quantity := qty, abvBp := abv }],
    raw := Lean.Json.mkObj [("consumption", Lean.Json.arr #[Lean.Json.mkObj [
      ("good", gd.name), ("amount", amt), ("quantity", qty), ("abvBp", abv), ("date", dt)]])] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (exciseRuleCharges exciseRules25 (sp 2025 .petrol 2000 10000 0 "2025-01-15")).map (·.due) == [672] -- 10 L * 67.22
#guard (exciseRuleCharges exciseRules25 (sp 2025 .petrol 2000 10000 0 "2025-06-15")).map (·.due) == [701] -- 10 L * 70.11
#guard (exciseRuleCharges exciseRules25 (sp 2025 .diesel 2000 10000 0 "2025-06-15")).map (·.due) == [720] -- 10 L * 72.09
#guard (exciseRuleCharges exciseRules25 (sp 2025 .beer 1000 10000 500 "2025-06-15")).map (·.due) == [320] -- 10 L * 32.04
#guard (exciseRuleCharges exciseRules25 (sp 2025 .spirits 2000 1000 4000 "2025-06-15")).map (·.due) == [224] -- 0.4 L pure * 560.5729
#guard (exciseRuleCharges exciseRules25 (sp 2025 .wine 1000 1000 1200 "2025-06-15")).map (·.due) == [0]
#guard (exciseRuleCharges exciseRules25 (sp 2025 .cigarettes 450 20000 0 "2025-08-01")).map (·.due) == [253] -- 105 + 148
#guard (exciseRuleCharges exciseRules25 (sp 2025 .electricity 12900 0 0 "2025-06-15")).map (·.due) == [750]
#guard (exciseRuleCharges exciseRules26 (sp 2026 .petrol 2000 10000 0 "2026-01-15")).map (·.due) == [701] -- 10 L * 70.11
#guard (exciseRuleCharges exciseRules26 (sp 2026 .petrol 2000 10000 0 "2026-06-15")).map (·.due) == [720] -- 10 L * 72.00
#guard (exciseRuleCharges exciseRules26 (sp 2026 .diesel 2000 10000 0 "2026-06-15")).map (·.due) == [740] -- 10 L * 74.04
#guard (exciseRuleCharges exciseRules26 (sp 2026 .beer 1000 10000 500 "2026-06-15")).map (·.due) == [329] -- 10 L * 32.91
#guard (exciseRuleCharges exciseRules26 (sp 2026 .spirits 2000 1000 4000 "2026-06-15")).map (·.due) == [230] -- 0.4 L pure * 575.7084
#guard (exciseRuleCharges exciseRules26 (sp 2026 .cigarettes 450 20000 0 "2026-08-01")).map (·.due) == [256] -- 108 + 148
#guard (exciseRuleCharges exciseRules26 (sp 2026 .electricity 12900 0 0 "2026-06-15")).map (·.due) == [750]

-- Heating oil & natural gas excise guards (2025 & 2026)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (exciseFamily25.run [] { id := "eh25", year := 2025, household := { id := "eh25" }, consumption := [{ good := .heatingOil, amount := 100000, quantity := 1000000 }], raw := Lean.Json.mkObj [("date", "2025-06-01")] } []).map (·.due) == [8660]
#guard (exciseFamily26.run [] { id := "eh26", year := 2026, household := { id := "eh26" }, consumption := [{ good := .heatingOil, amount := 100000, quantity := 1000000 }], raw := Lean.Json.mkObj [("date", "2026-06-01")] } []).map (·.due) == [8890]
#guard (exciseFamily25.run [] { id := "eg25", year := 2025, household := { id := "eg25" }, consumption := [{ good := .gas, amount := 50000, quantity := 10000000 }], raw := Lean.Json.mkObj [("date", "2025-06-01")] } []).map (·.due) == [710]
#guard (exciseFamily26.run [] { id := "eg26", year := 2026, household := { id := "eg26" }, consumption := [{ good := .gas, amount := 50000, quantity := 10000000 }], raw := Lean.Json.mkObj [("date", "2026-06-01")] } []).map (·.due) == [729]

-- Smoking tobacco / tobaccoOther guards (art. 40d: 43 % on retail price, 2025 & 2026)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (exciseFamily25.run [] { id := "et25", year := 2025, household := { id := "et25" }, consumption := [{ good := .tobaccoOther, amount := 10000, quantity := 1000 }] } []).map (·.due) == [4300]
#guard (exciseFamily26.run [] { id := "et26", year := 2026, household := { id := "et26" }, consumption := [{ good := .tobaccoOther, amount := 10000, quantity := 1000 }] } []).map (·.due) == [4300]

end RsGlobal.Consumption

-- B3 statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/pdv.txt: "ednost, a koji važe na dan nastanka poreske obaveze. Poreska stopa Član 23 Opšta stopa PDV za oporezivi promet dobara i usluga ili uvoz dobara iznosi 20%. Po posebnoj stopi PDV od 10% oporez", quoted): standard rate 20 % on a round base; a supply not listed for another rate (`.other`) of net 1,000,000 bears 200,000, and a tax-inclusive price of 1,200,000 holds 200,000
#guard RsGlobal.Consumption.vat.outputTax [{ good := .other, net := 1000000 }] == 200000
#guard RsGlobal.Consumption.vat.embedded { good := .other, amount := 1200000 } == 200000
-- provenance: statute (law/pdv.txt: "Po posebnoj stopi PDV od 10%", quoted): the 10 % class on a net base of 1,000,000 = 100,000
#guard RsGlobal.Consumption.vat.rate .reduced * 1000000 / 10000 == 100000
-- B3 statute tests: end
