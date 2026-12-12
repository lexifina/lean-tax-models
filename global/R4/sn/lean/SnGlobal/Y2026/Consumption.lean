import SnGlobal.Model

/-! # Senegal 2026: taxe sur les boissons (alcools) and taxe sur les tabacs (5121). Builder 3, eighth session.

Research F (`y2026/research/sn.json` entry 1, B): the Rapport économique et financier annexed to the loi de finances
2026 (MFB PDF via the Internet Archive, 6.7.2026, p. 42) lists the measures of Loi 2025-17 (27.9.2025, amending the CGI)
counted in 2026 revenue: taxe sur les tabacs 100 % (was 70 %, CGI art. 434), taxe sur les alcools 65 % imported and 40 %
local (was 50 % / 25 %, art. 413 a)). The law's text and its commencement were not read: the rates are applied to every
2026 event (B, flagged; the measure's first revenue year is 2026). The per-litre additions of art. 413 a) by strength
(800 / 3 000 FCFA per litre of alcohol) are not in the REF and are kept (flagged). The other lines (other drinks 5 %,
petroleum products) were not read for 2026: carried forward, 2026 unverified. -/

namespace SnGlobal.Y2026
open TaxKernel TaxKernel.Global

def snRef : String :=
  "; 2026: Loi 2025-17 (27.9.2025) per the REF annexed to the LF 2026 (MFB, Internet Archive 6.7.2026, p. 42; law text and commencement not read: B)"

def accises26 : List R4.Exc :=
  (SnGlobal.accises.filter fun e => e.good == .beer || e.good == .wine || e.good == .spirits || e.good == .cigarettes || e.good == .tobaccoOther).map fun e =>
    if e.good == .cigarettes || e.good == .tobaccoOther then { e with advBp := 10000, statute := "CGI art. 434 (100 %), art. 408" ++ snRef }
    else if e.advBp == 5000 then { e with advBp := 6500, statute := e.statute ++ "; imported 65 %" ++ snRef }
    else { e with advBp := 4000, statute := e.statute ++ "; local 40 %" ++ snRef }

def carriedAccises26 : List R4.Exc :=
  (SnGlobal.accises.filter (fun e => !(e.good == .beer || e.good == .wine || e.good == .spirits || e.good == .cigarettes || e.good == .tobaccoOther))).map fun e => { e with statute := e.statute ++ "; carried forward, 2026 unverified" }

def exciseFamilies26 : List Family :=
  let rules := (accises26 ++ carriedAccises26).map R4.Exc.toRule
  [{ exciseRuleFamily "taxes spécifiques (CGI livre II titre II)" rules with
     run := fun _ g _ => (consumptionX g).flatMap fun (spend, facts) => SnGlobal.exciseOnLine rules g.year spend facts }]

def exciseNotes26 (g : CanonGlobal) : List String :=
  if g.consumption.any (fun s => s.good == .nonAlcoholic || s.good == .petrol || s.good == .diesel) then
    ["5121 taxe sur les boissons (autres) and taxe sur les produits pétroliers: carried forward, 2026 unverified"]
  else []

-- 18 alcohol bands (3 goods x 2 origins x 3 strengths) and 2 tobacco lines
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard accises26.length == 20
-- tobacco 100 % (2025: 70 %): a 11 800 F packet, the base net of VAT and of the tax: 5 000 (2025: 4 117)
#guard (R4.exciseCharges accises26 [{ good := .cigarettes, amount := 11800, quantity := 20000 }]).map (·.due) == [5000]
#guard (R4.exciseCharges SnGlobal.accises [{ good := .cigarettes, amount := 11800, quantity := 20000 }]).map (·.due) == [4117]
-- a 1 180 F litre of beer, 5 % vol.: local 40 % = 285 (2025: 25 % = 200), imported 65 % = 393 (2025: 50 % = 333)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (R4.exciseCharges accises26 [{ good := .beer, amount := 1180, quantity := 1000, abvBp := 500 }]).map (·.due) == [285]
#guard (R4.exciseCharges SnGlobal.accises [{ good := .beer, amount := 1180, quantity := 1000, abvBp := 500 }]).map (·.due) == [200]
#guard (R4.exciseCharges accises26 [{ good := .beer, amount := 1180, quantity := 1000, abvBp := 500 }] ["beer"]).map (·.due) == [393]
#guard (R4.exciseCharges SnGlobal.accises [{ good := .beer, amount := 1180, quantity := 1000, abvBp := 500 }] ["beer"]).map (·.due) == [333]
-- the per-litre addition kept: 3 000 F per litre of alcohol above 15 % (a litre at 40 %: 1 200 in both years)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (R4.exciseCharges accises26 [{ good := .spirits, amount := 0, quantity := 1000, abvBp := 4000 }] ["spirits"]).map (·.due) == [1200]
-- soft drinks and fuel not charged in 2026 (listed C)
#guard (R4.exciseCharges accises26 [{ good := .petrol, amount := 100000, quantity := 100000 }]).isEmpty

end SnGlobal.Y2026
