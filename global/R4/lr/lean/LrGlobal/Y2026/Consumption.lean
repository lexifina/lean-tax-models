import LrGlobal.Model
import TaxKernel.Global2.MultiYear
import TaxKernel.WellFormed

/-! # Liberia 2026: GST and excise (Liberia Tax Amendment Act of December 2025)

Research `y2026/research/lr.json` entries 0-1 (B): goods tax (s. 1000 (b) (3)) and services tax (s. 1021 (b) (1)) 13 %,
was 12 %; Schedule 1 replaced: beer, wine and other fermented beverages US$1.00 a litre and spirits US$3.00 a litre,
imported and local alike (was 0.80 / 0.30 and 1.50 / 0.50); automatic indexation from 1 January 2027 (s. 1108 (e)-(h)).
Date: the Act was approved on 24 March 2026 and published on 1 April 2026; the LRA notice "Adjustment to GST rates"
(revenue.lra.gov.lr, read 2026-11-22, copy in `y2026/build/b3/lr_law/`) says "The implementation of the Act by the
Liberia Revenue Authority begins on May 1": both changes are applied to events from 2026-05-01 (builder 3 reading,
B), the December 2024 rates before. Telecommunications 15 % unchanged. Sweetened and other non-alcoholic beverages
(0.45) are not in the 2025 model's goods. Builder 3. -/

namespace LrGlobal.Y2026
open TaxKernel TaxKernel.Global

def gstStatute26 : String :=
  "Liberia Revenue Code s. 1000 (b) (3) and s. 1021 (b) (1) as amended by the Tax Amendment Act of December 2025 (approved 24 March 2026, published 1 April 2026; LRA implementation from 1 May 2026): 13 %"

def gstRates : Dated Int := versions [("2026-01-01", 1200), ("2026-05-01", 1300)]
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard gstRates.at "2026-04-30" == some 1200
#guard gstRates.at "2026-05-01" == some 1300

def vatX26 : Vat := { LrGlobal.vatX with standard := 1300 }

-- provenance: property (well-formedness of the parameter record)
theorem vatX26_valid : TaxKernel.Global.Vat.wf vatX26 = true := by decide
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vatX26.embedded { good := .other, amount := 11300 } == 1300
#guard LrGlobal.vatX.embedded { good := .other, amount := 11200 } == 1200
#guard vatX26.embedded { good := .communication, amount := 11500 } == 1500

def vat26 : Family :=
  Family.dated LrGlobal.vat.name LrGlobal.vat.covers
    (versions [("2026-01-01", LrGlobal.vat), ("2026-05-01", R4.vatFamily vatX26 gstStatute26)])

def exStatute (s : String) (r : FxRate) : String :=
  "Schedule 1 as replaced by the Tax Amendment Act of December 2025 (LRA implementation from 1 May 2026): " ++ s ++ "; " ++ r.note

def accisesUsd26 (r : FxRate) : List R4.Exc :=
  [ { good := .beer, name := "Excise tax (beer)", perUnitNum := 100 * r.num, perUnitDen := 100 * r.den, statute := exStatute "beer US$1.00 a litre, imported and local" r },
    { good := .wine, name := "Excise tax (wine and other fermented beverages)", perUnitNum := 100 * r.num, perUnitDen := 100 * r.den, statute := exStatute "wine and other fermented beverages US$1.00 a litre, imported and local" r },
    { good := .spirits, name := "Excise tax (spirits)", perUnitNum := 300 * r.num, perUnitDen := 100 * r.den, statute := exStatute "spirits US$3.00 a litre, imported and local" r } ]

def cigaretteStatute26 : String :=
  "Liberia Tax Amendment Act of December 2025, Part IV Chapter 11 Schedule 1 and Part 3 (effective on publication, 1 April 2026): 'Cigarettes, of tobacco or tobacco substitutes', '$0.50/pack of 20 sticks' (imported and local)"

def exciseUsd26 : Family := LrGlobal.exciseUsdFamily accisesUsd26 50 cigaretteStatute26

def excise26 : Family :=
  Family.dated LrGlobal.exciseUsd.name [.excise] (versions [
    ("2026-01-01", LrGlobal.exciseUsd),
    ("2026-04-01", LrGlobal.exciseUsdFamily LrGlobal.accisesUsd 50 cigaretteStatute26),
    ("2026-05-01", exciseUsd26)])

-- beer, 1 litre imported, test rate 1: 2025 US$0.80 -> 148; 2026 US$1.00 -> 185 (imported or local)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (R4.exciseCharges (accisesUsd26 LrGlobal.usdTestRate1) [{ good := .beer, amount := 10000, quantity := 1000, abvBp := 0 }] ["beer"]).map (·.due) == [185]
#guard (R4.exciseCharges (LrGlobal.accisesUsd LrGlobal.usdTestRate1) [{ good := .beer, amount := 10000, quantity := 1000, abvBp := 0 }] ["beer"]).map (·.due) == [148]
#guard (R4.exciseCharges (accisesUsd26 LrGlobal.usdTestRate1) [{ good := .beer, amount := 10000, quantity := 1000, abvBp := 0 }] []).map (·.due) == [185]
#guard (R4.exciseCharges (accisesUsd26 LrGlobal.usdTestRate1) [{ good := .spirits, amount := 10000, quantity := 1000, abvBp := 0 }] []).map (·.due) == [555]

def vatFamilies26 : List Family := [vat26]
def exciseFamilies26 : List Family := [excise26]
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat26.name == LrGlobal.vat.name && excise26.name == LrGlobal.exciseUsd.name

end LrGlobal.Y2026
