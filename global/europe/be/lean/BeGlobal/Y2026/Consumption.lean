import BeGlobal.Consumption
import TaxKernel.WellFormed

/-!
# BE 2026: taxe sur la valeur ajoutée (5111) (builder 2, y2026 S3)

Research `y2026/research/be.json` entry 1 (grade B): TEDB situation 2026-07-01 against 2025-07-01: the only rate change
on the model's goods is "Accommodation provided in hotels ... camping", 6 % -> 12 % (AR du 14.02.2026 modifiant l'AR n° 20,
MB 23.02.2026: logement moved from tableau A to tableau B, rubrique IV), in force from 2026-03-01 (Conseil des ministres
release, not read: B). Standard 21 %, 12 % restaurants and 6 % food unchanged. The new 6 % on heat pumps (2026-2030)
concerns no good of the model.

2026 family = VAT only: the excises the 2025 family also books (TEDB 2026 shows changed records, only gas oil confirmed)
were not re-read for 2026 and are listed grade C in `unsupported`.
-/

namespace BeGlobal.Y2026.Consumption
open TaxKernel TaxKernel.Global BeGlobal.Consumption

/-- From 2026-03-01: hotels (logement, camping) at 12 % (AR n° 20 tableau B, rubrique IV); everything else as 2025. -/
def vatMar : Vat :=
  { vat with classOf := fun gd => match gd with
      | .hotels => .reduced
      | g => vat.classOf g }

-- provenance: property (well-formedness of the parameter record)
theorem vatMar_valid : TaxKernel.Global.Vat.wf vatMar = true := by decide

def statuteMar : String :=
  "Code de la TVA art. 37 et AR n° 20 tableaux A (6 %) et B (12 %); AR du 14.02.2026 (MB 23.02.2026): logement hôtelier / meublé et camping 12 % from 2026-03-01 (TEDB 2026, B)"

set_option linter.unusedVariables false in
def vatFamily (v : Vat) (st : String) : Family :=
  { name := "5111 Taxe sur la valeur ajoutée", covers := [.vat],
    run := fun args g prev =>
      (if g.consumption.isEmpty then [] else [v.basketCharge g.consumption st])
      ++ (if g.entity == .company && !g.company.sales.isEmpty then [v.businessCharge g.company st] else []) }

def families : List Family :=
  [Family.dated "5111 Taxe sur la valeur ajoutée" [.vat]
    (versions [((TaxKernel.Global.CalDay.ymd 2026 1 1), vatFamily vat (vatStatute ++ "; 2026: AR n° 20 as in force to 2026-02-28 (TEDB 2026, B)")),
               ((TaxKernel.Global.CalDay.ymd 2026 3 1), vatFamily vatMar statuteMar)])]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => s.good == .petrol || s.good == .diesel || s.good == .heatingOil || s.good == .cigarettes || s.good == .tobaccoOther || s.good == .beer || s.good == .wine || s.good == .spirits) then
    ["5121 BE excises (alcohol, tobacco, energy): carried forward, 2026 unverified (grade C)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .health || s.good == .education || s.good == .rent || s.good == .financial || s.good == .insurance) then ["exempt supplies taken from the act's structure (EU/EEA standard exemptions), not quoted item by item"] else [])
  ++ (if g.consumption.any (fun s => s.good == .restaurants) then ["restaurants at 12 % (AR n° 20 tableau B): drinks served with meals are 21 % and are not separated"] else [])
  ++ (if g.consumption.any (fun s => s.good == .hotels) then ["hotels: 6 % to 2026-02-28, 12 % from 2026-03-01 by the line's date (default 1 July)"] else [])

-- hotel night 106 EUR gross: 6 EUR VAT before March 2026 (and in 2025); 112 EUR gross: 12 EUR from March
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .hotels, amount := 10600 } == 600
#guard vatMar.embedded { good := .hotels, amount := 11200 } == 1200
#guard vatMar.embedded { good := .hotels, amount := 10600 } == 1135
-- unchanged goods
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vatMar.embedded { good := .food, amount := 10600 } == 600
#guard vatMar.embedded { good := .restaurants, amount := 11200 } == 1200
#guard vatMar.embedded { good := .clothing, amount := 12100 } == 2100

-- provenance: independent (secondary: PwC, Worldwide Tax Summaries: Belgium, 2026)
-- PwC Belgium, Corporate - Other taxes (last reviewed 10 September 2026): "The standard VAT rate is 21%"; 12 %:
-- "Restaurant and catering services (excluding the provision of beverages ...)", "Hotels and camping (the reduced rate of
-- 6% has been increased to 12% as of 1 March 2026)"; 6 %: "Basic necessities, such as food and pharmaceuticals",
-- "Distribution of water through pipelines", "Some printed materials and electronic publications", "Transport services of persons".
#guard vat.standard == 2100 && vat.reduced == 1200 && vat.superReduced == 600
#guard vat.classOf .restaurants == .reduced && vatMar.classOf .hotels == .reduced && vat.classOf .food == .superReduced
#guard vat.classOf .medicines == .superReduced && vat.classOf .water == .superReduced && vat.classOf .transport == .superReduced && vat.classOf .books == .superReduced
end BeGlobal.Y2026.Consumption
