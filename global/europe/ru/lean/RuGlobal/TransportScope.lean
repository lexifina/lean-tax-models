import RuGlobal.Place
import RuGlobal.Y2026.Other
import RuGlobal.FamilyIds

/-!
Moscow transport tax territorial condition, for 2025 and 2026.
Law of Moscow No. 33 of 09.07.2008, article 1:
"на территории города Москвы определяются ставки транспортного налога".
Official consolidation of 01.11.2025 (including changes effective 01.01.2026):
https://www.mos.ru/upload/documents/files/6513/ZakongMoskviot09072008N33%28redot01112025%29.pdf
Held source and SHA256: global/owners/RU/law/moscow_held_manifest.json.
Region is supplied by the existing vehicle input. A missing region does not
establish Moscow jurisdiction. Other regions need their own schedules.
The existing annual tables and exemption limitations are retained.
-/
namespace RuGlobal.TransportScope
open TaxKernel TaxKernel.Global

def scopedFamily (f : Family) : Family :=
  if f.id != some RuGlobal.FamilyIds.fam5200 then f else
  { f with run := fun args g prev =>
      if g.vehicles.all (fun v => RuGlobal.RuPlace.ofText v.region == RuGlobal.RuPlace.code77) then f.run args g prev else
      g.vehicles.zipIdx.flatMap fun (v, k) =>
        if RuGlobal.RuPlace.ofText v.region != RuGlobal.RuPlace.code77 then [] else
        if g.year == 2025 then Other.tnCharge25 g v k
        else if g.year == 2026 then Y2026.Other.tnCharge26 g v k else [] }

def withScope (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families.map scopedFamily
    unsupported := fun args g => m.unsupported args g ++
      (if g.vehicles.any (fun v => RuGlobal.RuPlace.ofText v.region != RuGlobal.RuPlace.code77) then
        ["5200 Транспортный налог: Moscow Law No. 33 art. 1 requires vehicle region 77; another or missing region needs its own schedule (grade C)"]
       else []) }

def dated (d : DatedModel) : DatedModel :=
  { d with base := withScope d.base, years := d.years.map withScope }

end RuGlobal.TransportScope
