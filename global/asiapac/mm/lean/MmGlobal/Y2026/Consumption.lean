import MmGlobal.Consumption
import TaxKernel.Global2
import MmGlobal.FamilyIds

/-! # Myanmar 2026: commercial tax (5112) and specific goods tax (5121) (builder B5)

Reviewer R4 rows mm 0, 1 (RESEARCH_ERRATA 2026-11-23): Union Taxation Law 2026 (NDSC Law No. 18/2026 of 15.3.2026, in force
1 April 2026; IRD PDF, copy `y2026/research/src/mm/r4/utl2026.pdf`; its text layer scrambles Burmese glyphs, the table
digits were read in order):
* s. 14 (b), (c), (e), (h), (f) and s. 15 (b): commercial tax 5 %, hotel and travel services 3 %, internet 15 %, no tax up
  to 50 000 000 kyats a year: equal to UTL 2025 (entry 0 unchanged, A).
* s. 11 table (entry 1 changed, A): cigarettes 15 / 28 / 31 kyats a stick for a pack-of-20 price to 1 000 / 1 001-2 000 /
  above 2 000 kyats (item 1; was 14 / 27 / 30 at 800 / 1 100); liquor per litre in 13 tiers from 287 kyats (700-2 500) to
  6 952 kyats (34 201-37 400), 60 % of the value above 37 400 (item 8); wine per litre in 12 tiers from 250 kyats (to
  3 500) to 5 676 kyats (26 001-30 100), 50 % above 30 100 (item 10); beer 60 % (item 9), tobacco 60 %, cigars 80 %
  unchanged.
* Events of 1 January to 31 March 2026 keep the UTL 2025 table (in force from 1 April 2025 until UTL 2026 replaced it);
  from 1 April 2026 the UTL 2026 table (ExciseRule windows; an undated line is split by days, 90/365 and 275/365).
The tier price and the ad valorem base stay the household's price before this tax and the 5 % commercial tax, as in
2025 (factory price or landed value not in the basket: flagged).
-/

namespace MmGlobal.Y2026.Consumption
open TaxKernel TaxKernel.Global MmGlobal.Consumption

def ev26 : String :=
  "2026: Union Taxation Law 2026 (NDSC Law No. 18/2026, in force 1.4.2026) ss. 14 (b), (c), (e), (h), 15 (b): 5 %, hotels 3 %, 50 million kyats, equal to UTL 2025 (reviewer R4 mm 0, A)"

def vatStatute26 : String := vatStatute ++ "; " ++ ev26

/-- The UTL 2025 table, in force 1 April 2025 to 31 March 2026. -/
def mmSgt25to26 : List ExciseRule :=
  mmSgt25.map fun e => { e with validTo := some (TaxKernel.Global.CalDay.ymd 2026 4 1), statute := e.statute ++ " to 31 March 2026 (UTL 2026 from 1 April 2026)" }

/-- Union Taxation Law 2026 s. 11 table, from 1 April 2026: price tiers `minUnitPrice < price <= maxUnitPrice`. -/
def mmSgt26 : List ExciseRule :=
  let st (item : String) : String := s!"Union Taxation Law 2026 (NDSC Law No. 18/2026) s. 11 table item {item} (from 1 April 2026)"
  let cig (lo hi r : Int) (it : String) : ExciseRule :=
    { good := .cigarettes, name := "Specific goods tax (cigarettes)", perUnitNum := r, priceQty := 20000,
      minUnitPrice := lo, maxUnitPrice := hi, priceBase := .beforeTax, vatBp := 500, statute := st it,
      validFrom := some (TaxKernel.Global.CalDay.ymd 2026 4 1) }
  let tier (g : Good) (nm it : String) (lo hi r : Int) : ExciseRule :=
    { good := g, name := nm, perUnitNum := r, minUnitPrice := lo, maxUnitPrice := hi, priceBase := .beforeTax,
      vatBp := 500, statute := st it, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 4 1) }
  let top (g : Good) (nm it : String) (lo bp : Int) : ExciseRule :=
    { good := g, name := nm, adValoremBp := bp, valueBase := .beforeTax, minUnitPrice := lo, priceBase := .beforeTax,
      vatBp := 500, statute := st it, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 4 1) }
  let liq := [(699, 2500, 287), (2500, 4600, 755), (4600, 7200, 1289), (7200, 9800, 1811), (9800, 12400, 2352),
    (12400, 15000, 2895), (15000, 18200, 3438), (18200, 21400, 3981), (21400, 24600, 4524), (24600, 27800, 5068),
    (27800, 31000, 5611), (31000, 34200, 6379), (34200, 37400, 6952)]
  let wine := [(699, 3500, 250), (3500, 5000, 561), (5000, 6500, 891), (6500, 8000, 1262), (8000, 9500, 1799),
    (9500, 11500, 2294), (11500, 13500, 2773), (13500, 15500, 3284), (15500, 19000, 3779), (19000, 23500, 4356),
    (23500, 26000, 5016), (26000, 30100, 5676)]
  [cig (-1) 1000 15 "1 (a)", cig 1000 2000 28 "1 (b)", cig 2000 (-1) 31 "1 (c)"]
  ++ liq.map (fun (lo, hi, r) => tier .spirits "Specific goods tax (liquor)" "8 (a)-(m)" lo hi r)
  ++ [top .spirits "Specific goods tax (liquor)" "8 (n)" 37400 6000]
  ++ wine.map (fun (lo, hi, r) => tier .wine "Specific goods tax (wine)" "10 (a)-(l)" lo hi r)
  ++ [top .wine "Specific goods tax (wine)" "10 (m)" 30100 5000,
      { good := .beer, name := "Specific goods tax (beer)", adValoremBp := 6000, valueBase := .beforeTax, vatBp := 500,
        statute := st "9", validFrom := some (TaxKernel.Global.CalDay.ymd 2026 4 1) }]

/-- The 2025 family's name, its commercial tax with the 2026 evidence, and the specific goods tax by date. -/
def families : List Family :=
  [{ name := "5112 Commercial tax; 5121 specific goods tax", id := some MmGlobal.FamilyIds.fam5112CommercialTax5121SpecificGoodsTax, covers := [.salesTax, .excise],
     run := fun _ g _ =>
       (if g.consumption.isEmpty then [] else [{ vat.basketCharge g.consumption vatStatute26 with oecd := .salesTax }])
       ++ (if g.entity == .company && !g.company.sales.isEmpty then [{ vat.businessCharge g.company vatStatute26 with oecd := .salesTax }] else [])
       ++ exciseRuleCharges (mmSgt25to26 ++ mmSgt26) g }]

/-- The 2025 notes with the 2026 tier floor of liquor. -/
def unsupported26 (args : List String) (g : CanonGlobal) : List String :=
  (MmGlobal.Consumption.unsupported args g).map fun s =>
    if s.startsWith "spirits taken as liquor" then
      "spirits taken as liquor (item 8); liquor priced below 400 kyats per litre (UTL 2025, to 31.3.2026) or 700 kyats (UTL 2026, from 1.4.2026) has no tier; wine below 700 kyats per litre has no tier from 1.4.2026 (UTL 2026 item 10 (a))"
    else (s.replace "UTL 2025 s." "UTL 2025 / UTL 2026 s.")

-- guards (builder B5)
def sel (rs : List ExciseRule) (y : Nat) (amt q : Int) (gd : Good) (d : String) : List Int :=
  (rs.filter (fun e => e.appliesTo y { good := gd, amount := amt, quantity := q } { date := TaxKernel.Global.DateIn.ofString d })).map (·.perUnitNum)
def dut (rs : List ExciseRule) (y : Nat) (amt q : Int) (gd : Good) (d : String) : List Int :=
  (rs.filter (fun e => e.appliesTo y { good := gd, amount := amt, quantity := q } { date := TaxKernel.Global.DateIn.ofString d })).map
    (fun e => e.duty y { good := gd, amount := amt, quantity := q } { date := TaxKernel.Global.DateIn.ofString d })
def r26 : List ExciseRule := mmSgt25to26 ++ mmSgt26

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard families.map (·.name) == MmGlobal.Consumption.families.map (·.name)
#guard mmSgt26.length == 31
-- cigarettes from 1.4.2026: pack of 20 at 1 000 (before tax 652: tier a, 15), 2 000 (1 344: tier b, 28), 3 000 (2 237: tier c, 31)
#guard [1000, 2000, 3000].map (fun a => sel r26 2026 a 20000 .cigarettes "2026-07-01") == [[15], [28], [31]]
#guard dut r26 2026 1000 20000 .cigarettes "2026-07-01" == [300]
-- the same packs on 15.3.2026: UTL 2025 (14, 30, 30); through the 2025 definition on 1.7.2025: the same
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [1000, 2000, 3000].map (fun a => sel r26 2026 a 20000 .cigarettes "2026-03-15") == [[14], [30], [30]]
#guard [1000, 2000, 3000].map (fun a => sel (mmSgt24 ++ mmSgt25) 2025 a 20000 .cigarettes "2025-07-01") == [[14], [30], [30]]
-- liquor, 1 litre at 3 943 (before tax 3 000 in 2026: tier b, 755; 2025 table: tier b, 686)
#guard sel r26 2026 3943 1000 .spirits "2026-07-01" == [755]
#guard sel r26 2026 3943 1000 .spirits "2026-03-15" == [686]
#guard sel (mmSgt24 ++ mmSgt25) 2025 3943 1000 .spirits "2025-07-01" == [686]
-- liquor floor moved 400 -> 700: 1 litre at 1 000 is in tier a of the 2025 table (952 - 261 = 691 > 399) and in no
-- tier from 1.4.2026 (952 - 287 = 665 <= 699)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sel r26 2026 1000 1000 .spirits "2026-03-15" == [261]
#guard sel r26 2026 1000 1000 .spirits "2026-07-01" == []
-- liquor top: 1 litre at 80 000 (before tax 47 618 > 37 400): 60 %, 28 570 in both tables
#guard dut r26 2026 80000 1000 .spirits "2026-07-01" == [28570]
#guard dut r26 2026 80000 1000 .spirits "2026-03-15" == [28570]
-- wine, 1 litre at 3 000 (before tax 2 607 in 2026: tier a to 3 500, 250; 2025: tier b 2 000-3 500, 510)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sel r26 2026 3000 1000 .wine "2026-07-01" == [250]
#guard sel r26 2026 3000 1000 .wine "2026-03-15" == [510]
#guard sel (mmSgt24 ++ mmSgt25) 2025 3000 1000 .wine "2025-07-01" == [510]
-- provenance: statute (UTL 2026 s. 11 table item 10 (a): wine tier a starts at "၇၀၀" kyats per litre; 1 litre at 800: 800 / 1.05 = 761, less 250 = 511 < 700, so no 2026 tier; UTL 2025 item 10 (a) from 1 kyat: 761 - 210 = 551, tier a, 210)
#guard sel r26 2026 800 1000 .wine "2026-07-01" == []
#guard sel r26 2026 800 1000 .wine "2026-03-15" == [210]
-- beer 60 % unchanged: 1 litre at 1 680 -> 600 on both sides of 1.4.2026
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dut r26 2026 1680 1000 .beer "2026-07-01" == [600]
#guard dut r26 2026 1680 1000 .beer "2026-03-15" == [600]
-- an undated 2026 line: UTL 2025 for 90 days, UTL 2026 for 275 days
#guard (mmSgt25to26.take 1).map (·.windowDays 2026) == [90] && (mmSgt26.take 1).map (·.windowDays 2026) == [275]

end MmGlobal.Y2026.Consumption
