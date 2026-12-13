import UgGlobal.Model

/-! # Uganda 2026: excise duty (5121), dated. Builder 3, eighth session.

Excise Duty (Amendment) Act 2026, Schedule 2 revisions in force 1 July 2026 (URA booklet "Tax amendments FY 2026/27" and
the URA assent notice of 23.9.2026, Internet Archive 20261002; official secondary, Act text not read: B, research F):
un-denatured spirits < 80 % "80 % or Ushs 3,500 per litre, whichever is higher"; motor spirit Ushs 1,750 and gas oil
Ushs 1,430 a litre. The other modelled items (beer, wine, cigarettes, non-alcoholic beverages) are not in the booklet's
list, but their rates in force in 2025/26 (after any Excise Duty (Amendment) Act 2025) were not read, and the 2025 model
is the year 2024/25: they stay grade C. Events from 1 January to 30 June 2026 (2025/26 rates not read): carried forward, 2026 unverified.
An undated 2026 basket line falls on 1 July 2026 (the kernel's event date): the 2026/27 rates. -/

namespace UgGlobal.Y2026
open TaxKernel TaxKernel.Global

def ugExc26 : String := "Excise Duty Act 2014 Sch. 2 as amended by the Excise Duty (Amendment) Act 2026 (from 1.7.2026; URA booklet FY 2026/27, B): "

/-- The three rates the 2026 Act sets, from the 2025 model's rules. -/
def accises26 : List R4.Exc :=
  (UgGlobal.accises.filter fun e => e.good == .spirits || e.good == .petrol || e.good == .diesel).map fun e =>
    if e.good == .spirits then { e with minNum := 3500, statute := ugExc26 ++ "un-denatured spirits < 80 %, 80 % or Ushs 3,500 per litre" }
    else if e.good == .petrol then { e with perUnitNum := 1750000, statute := ugExc26 ++ "motor spirit Ushs 1,750 per litre" }
    else { e with perUnitNum := 1430000, statute := ugExc26 ++ "gas oil Ushs 1,430 per litre" }

def carriedOther26 : List R4.Exc :=
  (UgGlobal.accises.filter (fun e => !(e.good == .spirits || e.good == .petrol || e.good == .diesel))).map fun e => { e with statute := e.statute ++ "; carried forward, 2026 unverified" }

def carriedJan26 : List R4.Exc :=
  UgGlobal.accises.map fun e => { e with statute := e.statute ++ "; carried forward, 2026 unverified" }

def exciseJul26 : Family := R4.exciseFamily "Excise duty" (accises26 ++ carriedOther26)

def exciseDated26 : Dated Family := versions [((TaxKernel.Global.CalDay.ymd 2026 1 1), R4.exciseFamily "Excise duty" carriedJan26), ((TaxKernel.Global.CalDay.ymd 2026 7 1), exciseJul26)]

def exciseFamilies26 : List Family := [Family.dated "5121 Excise duty" [.excise] exciseDated26]

def exciseNotes26 (g : CanonGlobal) : List String :=
  Family.datedUnknown "5121 Excise duty (rates of 1 January - 30 June 2026, year 2025/26, not read)" exciseDated26 g
  ++ (if (g.consumption.any fun s => s.good == .beer || s.good == .wine || s.good == .cigarettes || s.good == .nonAlcoholic)
      then ["5121 Excise duty on beer, wine, cigarettes and non-alcoholic beverages: carried forward, 2026 unverified"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard accises26.length == 3
-- spirits: a cheap litre pays the new minimum 3,500 (2025 model: 1,700)
#guard (R4.exciseCharges accises26 [{ good := .spirits, amount := 1000, quantity := 1000, abvBp := 4000 }] []).map (·.due) == [3500]
#guard (R4.exciseCharges UgGlobal.accises [{ good := .spirits, amount := 1000, quantity := 1000, abvBp := 4000 }] []).map (·.due) == [1700]
-- fuel per litre: 1,750 and 1,430 (2025 model: 1,550 and 1,230)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (R4.exciseCharges accises26 [{ good := .petrol, amount := 10000, quantity := 1000 }, { good := .diesel, amount := 10000, quantity := 1000 }] []).map (·.due) == [1750, 1430]
#guard (R4.exciseCharges UgGlobal.accises [{ good := .petrol, amount := 10000, quantity := 1000 }, { good := .diesel, amount := 10000, quantity := 1000 }] []).map (·.due) == [1550, 1230]
-- beer is not charged in 2026 (listed C)
#guard (R4.exciseCharges accises26 [{ good := .beer, amount := 10000, quantity := 1000 }] []).isEmpty

end UgGlobal.Y2026
