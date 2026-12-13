import RuGlobal.Social
import TaxKernel.Global2
import TaxKernel.WellFormed
import RuGlobal.FamilyIds

/-!
Tax Code art. 427(1)(23), (2.6), (18); 176-FZ art. 2 item 84, art. 8(2).
"начиная с 2025 года ... 0,0 процента свыше ... 7,6 процента в пределах".
Official text: http://kremlin.ru/acts/bank/50837/print .
FNS table, columns 2025/2026/2027, row 50, confirms this category's tariff:
https://data.nalog.ru/html/sites/www.new.nalog.ru/files/ip/prem_employ/orgs2025.xlsx
The existing final legal qualification ruCentralReligiousEligible covers the
conditions of 125-FZ referred to by art. 427(18). It is not inferred from wages.
Sources, versions, hashes and condition inventory: owners/RU/SOCIAL26_SOURCE.md.
-/
namespace RuGlobal.SocialReligious2026
open TaxKernel TaxKernel.Global

/-- Decree 1705 of 31.10.2025 p1/p2, effective 01.01.2026:
"в отношении каждого физического лица ... 2979000 рублей нарастающим
итогом с 1 января 2026 г." (official held PDF; publication 0001202511010039). -/
def annualCeiling : Int := 2979000

def tariff : Contribution :=
  { name := "Страховые взносы (единый тариф)",
    -- Art. 427(2.6): "7,6 процента в пределах"; "0,0 процента свыше".
    sched := ⟨[⟨0, 760⟩]⟩, ceiling := annualCeiling }

-- provenance: property (well-formedness of the parameter record)
theorem tariff_valid : TaxKernel.Contribution.wf tariff = true := by decide

def statute : String :=
  "НК РФ ст. 427 п. 1 пп. 23, п. 2.6, п. 18: qualifying religious organisation, 7.6% within the 2026 annual base and 0% above; Постановление Правительства РФ от 31.10.2025 № 1705: 2 979 000 руб.; FNS 2025-2027 table"

def family (f : Family) : Family :=
  if f.id != some RuGlobal.FamilyIds.fam2200 then f else
  { f with run := fun args g prev =>
      if g.year == 2026 &&
          (g.raw.getObjValAs? Bool "ruCentralReligiousEligible").toOption.getD false then
        Social.employerCharges tariff statute g
      else f.run args g prev }

def model (m : GlobalModel) : GlobalModel :=
  { m with families := m.families.map family }

def dated (d : DatedModel) : DatedModel :=
  { d with years := d.years.map model }

end RuGlobal.SocialReligious2026
