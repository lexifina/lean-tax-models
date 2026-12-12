import IeGlobal.Consumption
import TaxKernel.Global2

/-! # Ireland 2026: ordinary tobacco and alcohol excise
Official source URLs/hashes are recorded in Y26C/LAW2026.jsonl.
Finance Act2005 Schedule2, replaced by Finance Act2025 s56 from8October2025:
"€483.50 per thousand ... 8.78 per cent ... €533.99 per thousand".
Revenue's current table, published2November2026, expressly effective7October2026:
"€520.88 per thousand ... 8.67% ... €570.73 per thousand".
Finance Act2003 s75/Schedule2 and Revenue APT table published2November2026:
spirits "€42.57 per litre of alcohol"; beer above1.2% to2.8%, "€11.27 per
hectolitre per cent"; above2.8%, "€22.55"; at most1.2%, "€0.00"; wine
"Still and sparkling, not exceeding 5.5% volume" "€141.57 per hectolitre",
"Still, exceeding 5.5% volume but not exceeding 15% volume" "€424.84 per hectolitre",
"Still, exceeding 15% volume" "€616.45 per hectolitre" (sparkling >5.5% vol "€849.68 per hectolitre"
not distinguished on Good.wine).
Canonical quantities are thousandths of litres or sticks; money is whole EUR.
Existing component rounding is retained. Undated annual baskets use the kernel's
days-per-window allocation convention; that convention does not establish dates
of actual releases. Producer reliefs, suspension, exports and exempt uses need
additional facts and are not inferred from an ordinary retail basket.
-/
namespace IeGlobal.Y2026.Excise
open TaxKernel TaxKernel.Global

/-- Finance Act 2005 s. 72 & Sch. 2 as substituted by Finance Act 2025 (No. 18 of 2025) s. 56
(in force 8 Oct 2025 to 6 Oct 2026): EUR 483.50 per 1,000 cigarettes "together with" 8.78% of retail selling price,
minimum EUR 533.99 per 1,000. Specific and ad valorem components are combined before floor rounding. -/
def cigaretteDue2026PreNum (s : Spend) : Int :=
  max (pos s.quantity * 48350 * 10000 + pos s.amount * 878 * 100000 * 1000) (pos s.quantity * 53399 * 10000)

/-- Finance Act 2005 s. 72 & Sch. 2; Revenue Tobacco Products Tax table published 2 Nov 2026,
expressly effective 7 Oct 2026: EUR 520.88 per 1,000 cigarettes "together with" 8.67% of retail selling price,
minimum EUR 570.73 per 1,000. Combined before floor rounding. -/
def cigaretteDue2026PostNum (s : Spend) : Int :=
  max (pos s.quantity * 52088 * 10000 + pos s.amount * 867 * 100000 * 1000) (pos s.quantity * 57073 * 10000)

def cigaretteDue2026 (s : Spend) (date : String := "") : Int :=
  let den : Int := 100000 * 1000 * 10000
  if date != "" && date < "2026-10-07" then divR .down (cigaretteDue2026PreNum s) den
  else if date != "" then divR .down (cigaretteDue2026PostNum s) den
  else divR .down (279 * cigaretteDue2026PreNum s + 86 * cigaretteDue2026PostNum s) (365 * den)

def cigaretteCharges2026 (g : CanonGlobal) : List Charge :=
  ((consumptionX g).filter (fun (s, _) => s.good == .cigarettes)).map fun (s, x) =>
    charge .excise "Excise duty on cigarettes" s.quantity id
      (fun _ => cigaretteDue2026 s x.date) (event := "cigarettes") (bearer := .consumer)
      (statute := "Finance Act 2005 s. 72 & Sch. 2: Finance Act 2025 s. 56 (to 6 Oct 2026: EUR 483.50/1000 + 8.78% retail, min EUR 533.99/1000) and Revenue Tobacco Products Tax table published 2 Nov 2026 effective 7 Oct 2026 (EUR 520.88/1000 + 8.67% retail, min EUR 570.73/1000); combined before floor rounding")

def rules : List ExciseRule :=
  [{ good := .beer, name := "Excise duty on beer", maxAbvBp := 120,
     statute := "Finance Act2003 s75/Schedule2; Revenue APTtable published2November2026: beer notexceeding1.2%vol, EUR0.00" },
   { good := .beer, name := "Excise duty on beer", minAbvBp := 120, maxAbvBp := 280,
     perUnitNum := 1127, perUnitDen := 100, onPureAlcohol := true,
     statute := "Finance Act2003 s75/Schedule2; Revenue APTtable published2November2026: beer exceeding1.2%vol butnotexceeding2.8%vol, EUR11.27 perhectolitre percentofalcohol" },
   { good := .beer, name := "Excise duty on beer", minAbvBp := 280,
     perUnitNum := 2255, perUnitDen := 100, onPureAlcohol := true,
     statute := "Finance Act2003 s75/Schedule2; Revenue APTtable published2November2026: beer exceeding2.8%vol, EUR22.55 perhectolitre percentofalcohol" },
   { good := .wine, name := "Excise duty on wine", minAbvBp := 0, maxAbvBp := 550,
     perUnitNum := 14157, perUnitDen := 10000,
     statute := "Finance Act 2003 s. 75 / Schedule 2; Revenue APT table published 2 November 2026: wine not exceeding 5.5% vol, EUR 141.57 per hectolitre" },
   { good := .wine, name := "Excise duty on still wine", minAbvBp := 550, maxAbvBp := 1500,
     perUnitNum := 42484, perUnitDen := 10000,
     statute := "Finance Act 2003 s. 75 / Schedule 2; Revenue APT table published 2 November 2026: still wine exceeding 5.5% vol but not exceeding 15% vol, EUR 424.84 per hectolitre" },
   { good := .wine, name := "Excise duty on still wine", minAbvBp := 1500,
     perUnitNum := 61645, perUnitDen := 10000,
     statute := "Finance Act 2003 s. 75 / Schedule 2; Revenue APT table published 2 November 2026: still wine exceeding 15% vol, EUR 616.45 per hectolitre" },
   { good := .wine, name := "Excise duty on still wine", minAbvBp := -1, maxAbvBp := 0,
     perUnitNum := 42484, perUnitDen := 10000,
     statute := "Finance Act 2003 s. 75 / Schedule 2; Revenue APT table published 2 November 2026: still wine exceeding 5.5% vol but not exceeding 15% vol (ABV omitted default), EUR 424.84 per hectolitre" },
   { good := .spirits, name := "Excise duty on ethyl alcohol", perUnitNum := 4257, perUnitDen := 100,
     onPureAlcohol := true,
     statute := "Finance Act2003 s75/Schedule2; Revenue APTtable published2November2026: spirits EUR42.57 perlitreofalcohol" }]

def family : Family :=
  { name := "5121 excise (tobacco and alcohol)", covers := [.excise],
    run := fun _ g _ => cigaretteCharges2026 g ++ exciseRuleCharges rules g }

def notes (g : CanonGlobal) : List String :=
  (if !(g.consumption.any fun s => [.cigarettes, .beer, .wine, .spirits].contains s.good) then [] else
  ["2026 tobacco/alcohol excise: ordinary taxable retail products; producer reliefs, duty suspension, exports and exempt uses not represented. Physical quantities and alcohol strength are required for complete specific/minimum duty. Whole-EUR component rounding retained; cent-level statutory settlement not represented.",
   "2026 tobacco excise: dated consumption uses the rate at that date; undated annual baskets are allocated by279/365 before7October and86/365 from7October. This is an annual-basket timing convention; actual release dates are not reconstructed."]) ++
  (if g.consumption.any (fun s => s.good == .wine) then
    ["2026 wine excise (Finance Act 2003 s. 75 / Schedule 2): still wine rates applied (<=5.5% EUR 141.57/hl, >5.5%..15% EUR 424.84/hl, >15% EUR 616.45/hl; omitted ABV defaults to still table wine 5.5%-15%); sparkling wine >5.5% vol (EUR 849.68/hl) is not separately distinguished on Good.wine."] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (rules.filter (·.appliesTo 2026 { good := .wine, amount := 800, quantity := 100000, abvBp := 500 } {})).map (·.duty 2026 { good := .wine, amount := 800, quantity := 100000, abvBp := 500 } {}) == [141]
#guard (rules.filter (·.appliesTo 2026 { good := .wine, amount := 800, quantity := 100000, abvBp := 1200 } {})).map (·.duty 2026 { good := .wine, amount := 800, quantity := 100000, abvBp := 1200 } {}) == [424]
#guard (rules.filter (·.appliesTo 2026 { good := .wine, amount := 800, quantity := 100000, abvBp := 1600 } {})).map (·.duty 2026 { good := .wine, amount := 800, quantity := 100000, abvBp := 1600 } {}) == [616]
#guard (rules.filter (·.appliesTo 2026 { good := .wine, amount := 800, quantity := 100000, abvBp := 0 } {})).map (·.duty 2026 { good := .wine, amount := 800, quantity := 100000, abvBp := 0 } {}) == [424]
#guard cigaretteDue2026 { good := .cigarettes, amount := 100, quantity := 100000 } "2026-07-01" == 57
#guard cigaretteDue2026 { good := .cigarettes, amount := 115, quantity := 100000 } "2026-10-07" == 62
#guard cigaretteDue2026 { good := .cigarettes, amount := 400, quantity := 1000000 } "2026-10-07" == 570
#guard cigaretteDue2026 { good := .cigarettes, amount := 100, quantity := 100000 } "" == 57

end IeGlobal.Y2026.Excise
