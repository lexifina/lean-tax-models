import TzGlobal.Model

/-! # Tanzania 2026: excise duty (5121). Builder 3, eighth session.

Finance Act 2026 (No. 2 of 2026) s. 10 substitutes the Fourth Schedule headings of the Excise (Management and Tariff)
Act Cap. 147, printing an "Old" and a "New" rate column, in force 1 July 2026 (s. 2). Text read from the TRA PDF
archived by the Internet Archive on 22.7.2026 (`R4/tz/law/tz_finance_act_2026.pdf`, sha256 in ARCHIVE_INDEX.tsv;
research F, A). The "Old" column equals the FA 2025 rates of the 2025 model, which apply to 30 June 2026. New rates
from 1 July 2026: waters 72.47 a litre; beer from wholly or partially imported barley 1,002.24 and imported beer
1,051.81 a litre; wine (domestic grapes > 75 %) 232.20 and other wine 6,064.20 a litre; spirits 4,763.94 a litre;
local filter cigarettes 38,154.80 and other cigarettes 72,462.19 per mille. Motor spirit (2710.12.10) 379.00 and gas oil
(2710.19.31) 255.00 a litre: Old = New (read). Local beer stays the imported-barley line, as in 2025. An undated basket
line of 2026 is split by days (181 days to 30 June, 184 from 1 July), as the kernel's dated rules do. -/

namespace TzGlobal.Y2026
open TaxKernel TaxKernel.Global

def act26 : String := "Cap. 147 Fourth Schedule as substituted by Finance Act 2026 (No. 2 of 2026) s. 10, from 1.7.2026: "

/-- The FA 2026 "New" column for the 2025 model's current rules (`none`: Old = New). -/
def newRate : String → Option (Int × Int × String)
  | "Excise duty (beer, local)" => some (100224, 100, "2203.00 beer from wholly or partially imported barley, Tshs 1,002.24 per litre")
  | "Excise duty (beer, imported)" => some (105181, 100, "2203.00 beer, imported, Tshs 1,051.81 per litre")
  | "Excise duty (spirits)" => some (476394, 100, "2208.30-2208.70 spirits, Tshs 4,763.94 per litre")
  | "Excise duty (sweetened / flavoured waters)" => some (7247, 100, "2202.10.00 waters with added sugar or flavour, Tshs 72.47 per litre")
  | "Excise duty (wine, domestic grapes > 75 %)" => some (2322, 10, "2204.21 wine, domestic grapes > 75 %, Tshs 232.20 per litre")
  | "Excise duty (wine, other)" => some (60642, 10, "2204.21 wine, other, Tshs 6,064.20 per litre")
  | "Excise duty (cigarettes, filter, domestic tobacco > 75 %)" => some (381548, 10000, "2402.20.10 local filter cigarettes, Tshs 38,154.80 per mille")
  | "Excise duty (cigarettes, other)" => some (7246219, 100000, "2402.20.10 other cigarettes, Tshs 72,462.19 per mille")
  | _ => none

/-- The 2025 model's rules in force on 31 December 2025, each split at 1 July 2026 where FA 2026 changes it. -/
def rules26 : List ExciseRule :=
  (TzGlobal.beerRules.filter (·.validTo.isNone)).flatMap fun r =>
    match newRate r.name with
    | some (n, d, s) =>
      [{ r with validTo := some (TaxKernel.Global.CalDay.ymd 2026 7 1), statute := r.statute ++ "; 2026: to 30 June 2026 (FA 2026 s. 10 'Old' column)" },
       { r with validFrom := some (TaxKernel.Global.CalDay.ymd 2026 7 1), validTo := none, perUnitNum := n, perUnitDen := d, statute := act26 ++ s }]
    | none => [{ r with statute := r.statute ++ "; 2026: FA 2026 s. 10 Fourth Schedule, Old = New column (read)" }]

def exciseFamilies26 : List Family :=
  [(exciseRuleFamily "excise duty (Cap. 147 Fourth Schedule, FA 2025)" rules26).withFamilyId TzGlobal.FamilyIds.fam5121ExciseDuty]

def rule26 (n : String) : ExciseRule := (rules26.find? fun r => r.name == n && r.validFrom == some (TaxKernel.Global.CalDay.ymd 2026 7 1)).getD default
def rule25 (n : String) : ExciseRule := (TzGlobal.beerRules.find? fun r => r.name == n && r.validTo.isNone).getD default

-- every changed value on 1 000 litres (1 000 000 thousandths), 10 000 / 100 000 sticks
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (rule26 "Excise duty (beer, local)").dutyOn { good := .beer, amount := 0, quantity := 1000000 } {} == 1002240
#guard (rule26 "Excise duty (beer, imported)").dutyOn { good := .beer, amount := 0, quantity := 1000000 } {} == 1051810
#guard (rule26 "Excise duty (spirits)").dutyOn { good := .spirits, amount := 0, quantity := 1000000, abvBp := 4000 } {} == 4763940
#guard (rule26 "Excise duty (sweetened / flavoured waters)").dutyOn { good := .nonAlcoholic, amount := 0, quantity := 1000000 } {} == 72470
#guard (rule26 "Excise duty (wine, domestic grapes > 75 %)").dutyOn { good := .wine, amount := 0, quantity := 1000000, abvBp := 1200 } {} == 232200
#guard (rule26 "Excise duty (wine, other)").dutyOn { good := .wine, amount := 0, quantity := 1000000, abvBp := 1200 } {} == 6064200
#guard (rule26 "Excise duty (cigarettes, filter, domestic tobacco > 75 %)").dutyOn { good := .cigarettes, amount := 0, quantity := 10000000 } {} == 381548
#guard (rule26 "Excise duty (cigarettes, other)").dutyOn { good := .cigarettes, amount := 0, quantity := 100000000 } {} == 7246219
-- the year boundary: the same quantities under the 2025 rules (the FA 2026 'Old' column)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (rule25 "Excise duty (beer, local)").dutyOn { good := .beer, amount := 0, quantity := 1000000 } {} == 928000
#guard (rule25 "Excise duty (spirits)").dutyOn { good := .spirits, amount := 0, quantity := 1000000, abvBp := 4000 } {} == 4411060
#guard (rule25 "Excise duty (cigarettes, filter, domestic tobacco > 75 %)").dutyOn { good := .cigarettes, amount := 0, quantity := 10000000 } {} == 353100
-- 8 changed rules split in two, motor spirit and gas oil kept: 18 rules
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard rules26.length == 18
-- an undated 2026 line of local beer: two dated charges between the Old and the New rate
def b26 : CanonGlobal := { id := "x", year := 2026, household := { id := "x" }, consumption := [{ good := .beer, amount := 0, quantity := 1000000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (exciseRuleCharges rules26 b26).length == 2
#guard let t := ((exciseRuleCharges rules26 b26).map (·.due)).foldl (· + ·) 0; 928000 < t && t < 1002240
-- fuel unchanged in 2026: 1 000 l of petrol and of gas oil
def f26 : CanonGlobal := { id := "x", year := 2026, household := { id := "x" }, consumption := [{ good := .petrol, amount := 0, quantity := 1000000 }, { good := .diesel, amount := 0, quantity := 1000000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((exciseRuleCharges rules26 f26).map (·.due)) == [379000, 255000]

end TzGlobal.Y2026
