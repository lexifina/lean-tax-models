import MrGlobal.Model
import MrGlobal.Y2026.Climate

/-! # Mauritania 2026: the petroleum taxe de consommation of LF 2026 (builder B9)

Reviewer R8 (research/mr.json entry 1; JO n° 1597 bis of 15.1.2026, Loi n° 2026-001 portant loi de finances pour 2026):
art. 3.2.1 a) rewrites the per-litre amounts of CGI art. 263 as set by the LFR 2025 (Loi 2025-040): "2710124000 Super
Carburant 9,45" and "2710192100 Gasoil 5,89" MRU per litre; alcohol and tobacco (art. 263 2-3) not amended. No
commencement clause but the JO publication (15.1.2026): the new amounts apply from 15.1.2026; from 1 to 14.1.2026
the existing2025modelamountsarecarriedforward,2026unverified; LFR2025commencement notread. A line takes the amounts of its event date
(an undated line: 1 July). -/

namespace MrGlobal.Y2026
open TaxKernel TaxKernel.Global

def lf26 : String := "Loi n° 2026-001 (LF 2026, JO 1597 bis of 15.1.2026) art. 3.2.1 a)"

def accNonFuel26 : List R4.Exc :=
  (MrGlobal.accises.filter fun e => e.good != .petrol && e.good != .diesel).map fun e =>
    { e with statute := e.statute ++ "; 2026: art. 263 2-3 not amended by " ++ lf26 }

def accFuel26 : List R4.Exc :=
  [ { good := .petrol, name := "Taxe de consommation super carburant", perUnitNum := 9450, perUnitDen := 1000, vatBp := 1600,
      statute := "CGI art. 263 1) as set by the LFR 2025 (Loi 2025-040) and amended by " ++ lf26 ++ ": super 9,45 MRU per litre from 15.1.2026" },
    { good := .diesel, name := "Taxe de consommation gazole", perUnitNum := 5890, perUnitDen := 1000, vatBp := 1600,
      statute := "CGI art. 263 1) as set by the LFR 2025 (Loi 2025-040) and amended by " ++ lf26 ++ ": gas-oil 5,89 MRU per litre from 15.1.2026" } ]

def fuelVersions : Dated Family :=
  versions [((TaxKernel.Global.CalDay.ymd 2026 1 1), R4.exciseFamily "Taxe de consommation"
    ((MrGlobal.accises.filter fun e => e.good == .petrol || e.good == .diesel).map fun e =>
      { e with statute := e.statute ++ "; carried forward, 2026 unverified for1-14January; LFR2025commencement notread" })),
    ((TaxKernel.Global.CalDay.ymd 2026 1 15), R4.exciseFamily "Taxe de consommation" accFuel26)]

def excise26 : Family :=
  { name := "5121 Taxe de consommation", covers := [.excise],
    run := fun a g p =>
      (R4.exciseFamily "Taxe de consommation" accNonFuel26).run a g p ++
      (Family.dated "5121 Taxe de consommation" [.excise] fuelVersions).run a g p ++
      climateCharges26 g }

def notes26 (g : CanonGlobal) : List String :=
  (if g.consumption.isEmpty then [] else
    ["VAT exemptions not read; LF 2026 art. 3.2.5: utility (non-smart) phones 85.17.14 at 0 % VAT at import: not modelled (no phone purchase kind)",
     "CGI art. 263: sparkling wine 229 %, ordinary petrol, imported mineral water 80 % and dairy products not separable from the basket lines (still wine, premium petrol taken)"]) ++
  climateNotes26 g ++
  (if g.consumption.any (fun s => s.good == .petrol || s.good == .diesel) then
    Family.datedUnknown "CGI art. 263 petroleum excise:1-14Januarycarried forward,2026unverified; existing2025amountsretained" fuelVersions g else [])

-- 100 litres of gas-oil for 100 000 MRU: 5,89 x 100 = 589 (2025: 3,67 x 100 = 367); 100 l of super: 945 (580)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (R4.exciseCharges accFuel26 [{ good := .diesel, amount := 100000, quantity := 100000 }]).map (·.due) == [589]
#guard (R4.exciseCharges MrGlobal.accises [{ good := .diesel, amount := 100000, quantity := 100000 }]).map (·.due) == [367]
#guard (R4.exciseCharges accFuel26 [{ good := .petrol, amount := 100000, quantity := 100000 }]).map (·.due) == [945]
#guard (R4.exciseCharges accNonFuel26 [{ good := .beer, amount := 10000, quantity := 1000, abvBp := 500 }]).map (·.due) == [5697]
#guard accNonFuel26.length + accFuel26.length == MrGlobal.accises.length

end MrGlobal.Y2026
