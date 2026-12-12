import CgGlobal.Model

/-! # Congo 2026: excise after LF 2026 item 21 (builder B9)

Loi n° 42-2025 (LF 2026) art. 47 paragraph 2 item 21 replaces art. 8 of the excise text (LF 2020, as set by LF 2025
point 23; reviewer R8): tobacco 30 % and alcoholic drinks 25 % unchanged; "boissons sucrées, énergisantes et sodas" 10 %
(2025: 12,5 %); champagne 50 % (inside the modelled wine line: not separable); new goods (confectionery, ice cream,
audio-visual equipment, yachts 5 %; wigs 10 %) have no basket line. Base and VAT as in 2025 (`R4.Exc`). -/

namespace CgGlobal.Y2026
open TaxKernel TaxKernel.Global

def accises26 : List R4.Exc :=
  CgGlobal.accises.map fun e =>
    if e.good == .nonAlcoholic then
      { e with advBp := 1000, statute := "excise text (LF 2020) art. 8 1) as replaced by Loi n° 42-2025 (LF 2026) item 21: sugary drinks, energy drinks and sodas 10 %" }
    else { e with statute := e.statute ++ "; 2026: rate kept by Loi n° 42-2025 (LF 2026) item 21 (reviewer R8, A)" }

def excise26 : Family := R4.exciseFamily "Droits d'accises" accises26

def consumptionNotes26 (g : CanonGlobal) : List String :=
  if g.consumption.isEmpty then [] else
  ["the centimes additionnels (5 % of the VAT, non-deductible, for local authorities) are folded into one 18,9 % rate",
   "LF 2026 item 20 replaces VAT annex 3 (exempt essentials: meat, poultry, fish, wheat, maize, vegetable oil, baby food, salt, pharmaceuticals, fertiliser, school books) and annex 5 (reduced rate: milk, tomato, rice, wheat flour, sugar, bakery products): the basket's food lines are not mapped to these lists (every line at 18,9 % unless exempt as in 2025)",
   "the base article of the excise text was not read: the region convention (value before excise and VAT) is used",
   "the non-alcoholic basket line is charged at the sugary-drinks rate (water is outside it); champagne (50 % from 2026) is inside the wine line at 25 %; petroleum products are under the TSPP/TIPP regime (not modelled)"]

-- sugary drink 10 000 paid: net of VAT 8 410, base 8 410 / 1,10 = 7 645, 10 % = 764 (2025: 12,5 % -> 934)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (R4.exciseCharges accises26 [{ good := .nonAlcoholic, amount := 10000, quantity := 1000 }]).map (·.due) == [764]
#guard (R4.exciseCharges CgGlobal.accises [{ good := .nonAlcoholic, amount := 10000, quantity := 1000 }]).map (·.due) == [934]
-- beer unchanged: 1 682 both years
#guard (R4.exciseCharges accises26 [{ good := .beer, amount := 10000, quantity := 1000, abvBp := 500 }]).map (·.due) == [1682]
#guard accises26.length == CgGlobal.accises.length

end CgGlobal.Y2026
