import NlGlobal.Pit
import NlGlobal.Y2026.PitLine

/-! # Netherlands 2026 PIT: households through the 2026 line (`pitLine26`) and the 2025 line (`NlGlobal.pitLine`)
(y2026/PATTERN.md section 7; builder 2). Income tax in euros (`jsonIncomeTax`). -/

namespace NlGlobal.Y2026.PitGuards
open Lean TaxKernel TaxKernel.Global

def J (s : String) : Json := match Json.parse s with | .ok j => j | .error _ => Json.null
def it25 (s : String) : Int := jsonIncomeTax (NlGlobal.pitLine [] (J s))
def it26 (s : String) : Int := jsonIncomeTax (pitLine26 [] (J s))
def has26 (s k : String) : Bool := ((pitLine26 [] (J s)).compress.splitOn k).length > 1
def has25 (s k : String) : Bool := ((NlGlobal.pitLine [] (J s)).compress.splitOn k).length > 1

/-- employee 50 000: art. 2.10 (38 883 / 8,10 % / 37,56 %), AHK, arbeidskorting band d (45 592), premies 27,65 % to 38 883 -/
def a := "{\"id\":\"a\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":50000}],\"children\":[]}"
/-- employee 90 000: third band (78 426, 49,50 %) -/
def b := "{\"id\":\"b\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":90000}],\"children\":[]}"
/-- parent, two children aged 4 and 13: AKW art. 12 lid 3 both halves, Wkb art. 2 -/
def c := "{\"id\":\"c\",\"year\":2025,\"adults\":[{\"age\":35,\"wages\":30000}],\"children\":[{\"age\":4},{\"age\":13}]}"
/-- pensioner 70, pension 30 000: ouderenkorting (2 067 / 46 002), alleenstaande ouderenkorting 540 -/
def d := "{\"id\":\"d\",\"year\":2025,\"adults\":[{\"age\":70,\"pension\":30000}],\"children\":[]}"
/-- no income: nothing to pay in either year -/
def e := "{\"id\":\"e\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":0}],\"children\":[]}"
/-- WetIB5.2/5.5/10.6ter: bank200000 less59357 exemption; published2026 provisional "Banktegoeden: 1,28%". Source/hash in Years.y2026. -/
def f := "{\"id\":\"f\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":40000}],\"children\":[],\"nlBank\":200000}"
/-- self-employed, winst 60 000: zelfstandigenaftrek 1 200 (2025: 2 470) -/
def g := "{\"id\":\"g\",\"year\":2025,\"adults\":[{\"age\":40,\"selfEmployment\":60000}],\"children\":[]}"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (it25 a, it26 a) == (5911, 5689)
#guard (it25 b, it26 b) == (23468, 23097)
#guard (it25 d, it26 d) == (604, 545)
#guard (it25 e, it26 e) == (0, 0)
-- WetIB2.10/8.3/8.10/8.11 plus published2026 provisional bank yield:
-- Box3 income1800.2304, tax648.082944; Box1 tax3568.5452;
-- AHK2343.130539008, AK5576.0225; PIT2422.358504 ->2422.
-- Independent arithmetic ownnlb/Xc709eb44_guard_calculation.json.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (it25 f, it26 f) == (2661, 2422)
-- Wet IB art.8.1(1)(e): "winst uit een of meer ondernemingen" before entrepreneur/MKB deductions.
-- Independently read 2025/2026 arts.2.7,2.10,3.76,3.79a,8.3,8.10,8.11 give EUR6146.06/EUR6356.73
-- under the component-cent convention; jsonIncomeTax uses half-up whole euros.
-- Original quotations, dated URLs/hashes and rational calculation: owners/NL/GUARD_DECISION.md.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (it25 g, it26 g) == (6146, 6357)
#guard has26 c "\"kinderbijslag\":2882.58" && has25 c "\"kinderbijslag\":2807.12"
#guard has26 c "\"benefits\":12162.47" && has25 c "\"benefits\":11807.92"
#guard has26 a "\"employeeSocial\":5169.68"
-- provenance: official (Witte Maandloon-tabel 2026, tabelloon 4.162,50: 902,67 a month with loonheffingskorting, x 12;
-- the 2025 line keeps the 2025 table)
#guard has26 a "\"loonheffingAnnual\":[10832.04]" && has25 a "\"loonheffingAnnual\":[11226.96]"
/-- 132 000: above the last row of the 2025 table, tabelloon 10.998,00 of the 2026 table (4.599,75 a month) -/
def w132 := "{\"id\":\"w132\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":132000}],\"children\":[]}"
#guard has26 w132 "\"loonheffingAnnual\":[55197]" && has25 w132 "\"loonheffingAnnual\":[null]"

end NlGlobal.Y2026.PitGuards
