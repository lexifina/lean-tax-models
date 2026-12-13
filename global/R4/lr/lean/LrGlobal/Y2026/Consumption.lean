import LrGlobal.Model
import TaxKernel.Global2.MultiYear
import TaxKernel.WellFormed

/-! # Liberia 2026: GST and excise (Liberia Tax Amendment Act of December 2025)

Research `y2026/research/lr.json` entries 0-1 (B): goods tax (s. 1000 (b) (3)) and services tax (s. 1021 (b) (1)) 13 %,
was 12 %; Schedule 1 replaced: beer, wine and other fermented beverages US$1.00 a litre and spirits US$3.00 a litre,
imported and local alike (was 0.80 / 0.30 and 1.50 / 0.50); automatic indexation from 1 January 2027 (s. 1108 (e)-(h)).
Date: the Act was approved on 24 March 2026 and published on 1 April 2026; the LRA notice "Adjustment to GST rates"
(revenue.lra.gov.lr, read 2026-11-22, copy in `y2026/build/b3/lr_law/`) says "The implementation of the Act by the
Liberia Revenue Authority begins on May 1"; the Act itself, Part 3 (LRA PDF p. 11, OCR by A26): "This Act shall take
effect immediately upon publication to handbill" (printed 1 April 2026), so both changes apply to events from
2026-04-01 (A26 LAW_FIX; was 2026-05-01, the LRA implementation date), the December 2024 rates before. Telecommunications: s. 1021 (b) (2) as amended adds a 5 % surtax to the 13 % rate, 18 % (O3 LAW_FIX; was kept at 15 %). Sweetened and other non-alcoholic beverages
(0.45) are not in the 2025 model's goods. Builder 3. -/

namespace LrGlobal.Y2026
open TaxKernel TaxKernel.Global

def gstStatute26 : String :=
  "Liberia Revenue Code s. 1000 (b) (3) and s. 1021 (b) (1) as amended by the Tax Amendment Act of December 2025 (approved 24 March 2026; Part 3: in force on publication to handbill, printed 1 April 2026): 13 %"

/-- Goods and services tax general rate from 1.4.2026, basis points (O3: lifted, value unchanged). -/
def gstRate26 : Int := 1300

def gstRates : Dated Int := versions [((TaxKernel.Global.CalDay.ymd 2026 1 1), 1200), ((TaxKernel.Global.CalDay.ymd 2026 4 1), gstRate26)]
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard gstRates.at "2026-03-31" == some 1200
#guard gstRates.at "2026-04-01" == some 1300
#guard gstRates.at "2026-05-01" == some 1300

-- O3 LAW_FIX: s. 1021 (b) (2) as amended Dec 2025: "An additional 5 percent surtax applies to telecommunications
-- services specified in Section 1022(a) (2)." on top of the 13 % general rate of s. 1021 (b) (1): 18 % (was 15 %)
def vatX26 : Vat := { LrGlobal.vatX with standard := 1300, reduced := 1800 }

-- provenance: property (well-formedness of the parameter record)
theorem vatX26_valid : TaxKernel.Global.Vat.wf vatX26 = true := by decide
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vatX26.embedded { good := .other, amount := 11300 } == 1300
#guard LrGlobal.vatX.embedded { good := .other, amount := 11200 } == 1200
-- provenance: statute (s. 1021 (b) (1)-(2) as amended Dec 2025: 13 % + 5 % surtax = 18 %; tax-inclusive 11800 -> 11800*1800/11800 = 1800; 1 234 567 exclusive -> 18 % = 222 222.06, embedded in 1 456 789 incl.: 1456789*18/118 = 222222.05 -> 222222)
#guard vatX26.embedded { good := .communication, amount := 11800 } == 1800
#guard vatX26.embedded { good := .communication, amount := 1456789 } == 222222

def vat26 : Family := Family.withFamilyId (
  Family.dated LrGlobal.vat.name LrGlobal.vat.covers
    (versions [((TaxKernel.Global.CalDay.ymd 2026 1 1), LrGlobal.vat), ((TaxKernel.Global.CalDay.ymd 2026 4 1), R4.vatFamily vatX26 gstStatute26)])) ⟨"LrGlobal.vat"⟩

def exStatute (s : String) (r : FxRate) : String :=
  "Schedule 1 as replaced by the Tax Amendment Act of December 2025 (Part 3: in force on publication to handbill, printed 1 April 2026): " ++ s ++ "; " ++ r.note

def accisesUsd26 (r : FxRate) : List R4.Exc :=
  [ { good := .beer, name := "Excise tax (beer)", perUnitNum := 100 * r.num, perUnitDen := 100 * r.den, statute := exStatute "beer US$1.00 a litre, imported and local" r },
    { good := .wine, name := "Excise tax (wine and other fermented beverages)", perUnitNum := 100 * r.num, perUnitDen := 100 * r.den, statute := exStatute "wine and other fermented beverages US$1.00 a litre, imported and local" r },
    { good := .spirits, name := "Excise tax (spirits)", perUnitNum := 300 * r.num, perUnitDen := 100 * r.den, statute := exStatute "spirits US$3.00 a litre, imported and local" r } ]

def cigaretteStatute26 : String :=
  "Liberia Tax Amendment Act of December 2025, Part IV Chapter 11 Schedule 1 and Part 3 (effective on publication, 1 April 2026): 'Cigarettes, of tobacco or tobacco substitutes', '$0.50/pack of 20 sticks' (imported and local)"

/-- Cigarettes, US cents per pack of 20 (O3: lifted, value unchanged). -/
def cigaretteCents26 : Int := 50

def exciseUsd26 : Family := Family.withFamilyId ( LrGlobal.exciseUsdFamily accisesUsd26 cigaretteCents26 cigaretteStatute26) ⟨"LrGlobal.exciseUsd"⟩

def excise26 : Family := Family.withFamilyId (
  Family.dated LrGlobal.exciseUsd.name [.excise] (versions [
    ((TaxKernel.Global.CalDay.ymd 2026 1 1), LrGlobal.exciseUsd),
    ((TaxKernel.Global.CalDay.ymd 2026 4 1), exciseUsd26)])) ⟨"LrGlobal.exciseUsd"⟩

-- beer, 1 litre imported, test rate 1: 2025 US$0.80 -> 148; 2026 US$1.00 -> 185 (imported or local)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (R4.exciseCharges (accisesUsd26 LrGlobal.usdTestRate1) [{ good := .beer, amount := 10000, quantity := 1000, abvBp := 0 }] ["beer"]).map (·.due) == [185]
#guard (R4.exciseCharges (LrGlobal.accisesUsd LrGlobal.usdTestRate1) [{ good := .beer, amount := 10000, quantity := 1000, abvBp := 0 }] ["beer"]).map (·.due) == [148]
#guard (R4.exciseCharges (accisesUsd26 LrGlobal.usdTestRate1) [{ good := .beer, amount := 10000, quantity := 1000, abvBp := 0 }] []).map (·.due) == [185]
#guard (R4.exciseCharges (accisesUsd26 LrGlobal.usdTestRate1) [{ good := .spirits, amount := 10000, quantity := 1000, abvBp := 0 }] []).map (·.due) == [555]

-- provenance: statute (law/lr_tax_amendment_act_dec2025_s806_s1000_s1021_gl_20261212.md, Schedule 1 "Proposed" column
-- as enacted, in force on publication to handbill (Part 3, 1 April 2026): wine headings "$1.00 /L" imported and local)
-- 1 234.567 L at L$187.34: 1234567*100*18734/(100*100*1000) = 231283.78 -> 231283
#guard (R4.exciseCharges (accisesUsd26 LrGlobal.usdPinRate) [{ good := .wine, amount := 10000, quantity := 1234567, abvBp := 0 }] []).map (·.due) == [231283]

def vatFamilies26 : List Family := [vat26]
def exciseFamilies26 : List Family := [excise26]
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat26.name == LrGlobal.vat.name && excise26.name == LrGlobal.exciseUsd.name

end LrGlobal.Y2026
