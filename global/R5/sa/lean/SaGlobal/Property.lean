import TaxKernel.Global
import TaxKernel.Global2
import R5Common

/-!
# Saudi Arabia 2025: white land fee (4100)

White Land Fees Law (Royal Decree M/4, 12/2/1437H; title amended to "… والعقارات الشاغرة" by Royal Decree M/244,
7/11/1446H), laws.boe.gov.sa as archived on 2025-07-10 (`law/whiteland_2025.html`, ARCHIVE_INDEX.tsv), art. 3:
"يفرض رسم سنوي على الأراضي البيضاء، المملوكة لشخص أو أكثر من ذوي الصفة الطبيعية أو الصفة الاعتبارية غير الحكومية،
بنسبة (2.5%) من قيمة الأرض". White land (art. 1): vacant land zoned residential or residential-commercial inside the
urban boundary; which plots are subject (area, phase, city) is set by the Regulations (art. 4) and notified to the
owner (art. 5): the input field `whiteLand` (true: the entity's land assets were notified as subject) selects them,
valued at their assessed value where given (the Regulations' valuation), else market value.
The archive shows art. 3 unamended at 2,5 %; the M/244 amendments to the rates (if any in force in 2025) not shown.

**2025 fix (2026-11-22, found by the 2026 work, FIXES_2025.md sa).** Royal Decree M/244 (7/11/1446H) rewrote art. 3 (1)
(BOE capture 12.12.2025, `y2026/workB/fetch/sa/whiteland_new.html.txt`): "يفرض رسم سنوي لا يزيد على (10%) من قيمة الأرض
وفق ضوابط تحددها اللوائح". The new Implementing Regulations (ministerial decision of 19/2/1447H, published in Umm al-Qura
on 22.8.2025 and in force from publication) art. 6 (2) set the fee by the land's priority tier: 10 / 7.5 / 5 / 2.5 % (tiers
1-4), tier 5 none (text as reproduced by al-Eqtisadiah 22.8.2025: B). Fees decided before 22.8.2025 (event date) stay
at the 2.5 % of the old Regulations; from 22.8.2025 the rate follows the input `whiteLandTier` (1-5), and a notified
plot without it is not charged (grade C, listed). Undated lines keep the 1 July event date (old rate).
-/

namespace SaGlobal
open TaxKernel TaxKernel.Global R5Common

def whiteLandFlag (g : CanonGlobal) : Bool :=
  match g.raw.getObjValAs? Bool "whiteLand" with | .ok b => b | .error _ => false

def whiteLandFee (v : Int) : Int := divR .down (250 * pos v) BP

/-- 2025 fix: the Implementing Regulations of 22.8.2025 apply on a well-formed event date from that day. -/
def whiteLandNew (d : String) : Bool := (dateKey? d).isSome && decide ("2025-08-22" ≤ d)

/-- Regulations (22.8.2025) art. 6 (2): the rate (bp) of priority tier 1-5. -/
def whiteLandTierBp : Int → Option Int
  | 1 => some 1000 | 2 => some 750 | 3 => some 500 | 4 => some 250 | 5 => some 0 | _ => none

def whiteLandTier (g : CanonGlobal) : Option Int :=
  match g.raw.getObjValAs? Int "whiteLandTier" with | .ok t => whiteLandTierBp t | .error _ => none

def property : Family :=
  { name := "4100 رسوم الأراضي البيضاء", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      if !whiteLandFlag g then [] else
      if whiteLandNew (eventDate g) then
        match whiteLandTier g with
        | none => []
        | some bp =>
          ((g.assets.zipIdx.filter fun (a, _) => a.kind == .land).map fun (a, i) =>
            charge .propertyRecurrent "رسوم الأراضي البيضاء" a.statutoryValue pos (fun v => divR .down (bp * pos v) BP) (event := s!"land {i + 1}")
              (statute := s!"White Land Fees Law art. 3 (1) as amended by M/244 (not more than 10 %); Implementing Regulations (22.8.2025) art. 6 (2): tier rate {bp} bp"))
      else
      ((g.assets.zipIdx.filter fun (a, _) => a.kind == .land).map fun (a, i) =>
        charge .propertyRecurrent "رسوم الأراضي البيضاء" a.statutoryValue pos whiteLandFee (event := s!"land {i + 1}")
          (statute := "White Land Fees Law (M/4) art. 3 (2.5 % of the land value)")) }

def propertyUnsupported (g : CanonGlobal) : List String :=
  if g.assets.any (·.kind == .land) && !whiteLandFlag g then
    ["land held: white land fee applies only to plots notified under the Regulations (input whiteLand): not charged"] else
  if g.assets.any (·.kind == .land) && whiteLandFlag g && whiteLandNew (eventDate g) && (whiteLandTier g).isNone then
    ["4100 white land fee: from 22.8.2025 the Implementing Regulations art. 6 (2) set 10 / 7.5 / 5 / 2.5 % by the plot's priority tier (input whiteLandTier 1-5): not given, not charged (grade C)"] else []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard whiteLandFee 4000000 == 100000
-- 2025 fix (2026-11-22): the 22.8.2025 Regulations
#guard !whiteLandNew "2025-08-21" && whiteLandNew "2025-08-22" && !whiteLandNew "2025-07-01" && !whiteLandNew "garbage" && !whiteLandNew "2025-13-40"
#guard whiteLandTierBp 1 == some 1000 && whiteLandTierBp 4 == some 250 && whiteLandTierBp 5 == some 0 && whiteLandTierBp 6 == none

-- provenance: regression (White Land Regulations art. 6(2) tiers 7.5 % / 5 %: text not held; whiteland_2025.txt:108 has only "(2.5%)")
#guard whiteLandTierBp 2 == some 750 && whiteLandTierBp 3 == some 500

end SaGlobal
