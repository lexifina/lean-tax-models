import LkGlobal.Sub
import LkGlobal.Pit
import TaxKernel.Global2

/-! # Sri Lanka: excise duty (5121; builder 6c, research K c2025/lk.json idx 4)

Two instruments, both read in the gazette (Internet Archive copies of documents.gov.lk; asiapac/lk/law/ARCHIVE_INDEX.tsv):
* **Excise (Special Provisions) Act No. 13 of 1989, s. 3 Order, Gazette Extraordinary 2418/43 of 10.1.2025** (para 3: in
  force 11.1.2025), Schedule I by HS code: cigarettes per 1 000 by length (2402.20.20-.60: 19 350 / 50 150 / 71 450 /
  81 000 / 90 050 rupees), petrol 72 rupees per litre (2710.12.21/.22/.29), super diesel 57 (2710.19.41), other diesel
  50 (2710.19.42). For 1-10 January 2025 the cigarette rates of Order 2364/36 (18 270 / 47 360 / 67 470 / 76 490 /
  85 030) are taken from the Customs tariff guide (grade B: the order itself not read).
* **Excise Notification No. 01/2025 (Excise Ordinance s. 22), Gazette Extraordinary 2418/42 of 10.1.2025**: domestic
  liquor per litre of alcohol: special arrack 7 244, processed arrack 7 752, country-made foreign spirits 7 969, malt
  liquor up to 5 % 5 735 and above 5 % 6 015.
Inputs: cigarettes need the length band in the item's `sub` (le60mm, 60to67mm, 67to72mm, 72to84mm, gt84mm); diesel
`sub` "super" is super diesel, any other diesel is other diesel; spirits `sub` "specialArrack" / "arrack", any other
local spirits are country-made foreign spirits. In 2025, plantFermented/localPlantFermented/countryCider
identify paragraphs6/7/9, milkPunch paragraph8, documentedExport actual exports under paragraph10,
and diplomaticForeignAccount brewery issues under paragraph11. Source: https://www.documents.gov.lk/view/extra-gazettes/2025/1/2418-42_E.pdf .
Not modelled (listed): petrol, diesel and liquor on 1-10 January 2025
(the rates before 2418/42-43 not read), imported liquor (ESPA customs rates), unclassified wine, other tobacco, soft drinks,
vehicles. 2026 (Y2026/Model.lean `.same`): Order 2478/06 of 3.3.2026 recites 2418/43 as last amended by 2434/04
(vehicles only); the Customs tariff guide of 3.11.2026 shows the same cigarette and fuel rates (A); no superseding s. 22
notification in the MoF gazette lists 2025-26 (liquor B). -/

namespace LkGlobal.Excise
open TaxKernel TaxKernel.Global

def espa : String := "Excise (Special Provisions) Act No. 13 of 1989 s. 3, Order in Gazette Extraordinary 2418/43 of 10.1.2025 (in force 11.1.2025), Schedule I"
def notif : String := "Excise Ordinance s. 22, Excise Notification No. 01/2025, Gazette Extraordinary 2418/42 of 10.1.2025"

def cig (sub : String) (perK : Int) (hs : String) (late : Bool) : ExciseRule :=
  if late then
    { good := .cigarettes, name := "Excise duty (cigarettes)", sub, perUnitNum := perK, perUnitDen := 1000,
      validFrom := some (TaxKernel.Global.CalDay.ymd 2025 1 11), statute := s!"{espa}, HS {hs}: Rs. {perK} per 1000 cigarettes" }
  else
    { good := .cigarettes, name := "Excise duty (cigarettes)", sub, perUnitNum := perK, perUnitDen := 1000,
      validTo := some (TaxKernel.Global.CalDay.ymd 2025 1 11),
      statute := s!"Order 2364/36 of 31.12.2023 (rescinded by 2418/43 para 2), HS {hs}: Rs. {perK} per 1000 cigarettes (1-10 Jan 2025; Customs tariff guide 08/2024, grade B)" }

def liquor (good : Good) (sub : String) (perL : Int) (item : String) (minAbv maxAbv : Int := -1) : ExciseRule :=
  { good, name := "Excise duty (liquor)", sub, perUnitNum := perL, perUnitDen := 1, onPureAlcohol := true,
    imported := some false, validFrom := some (TaxKernel.Global.CalDay.ymd 2025 1 11), minAbvBp := minAbv,
    maxAbvBp := if maxAbv < 0 then 100000 else maxAbv,
    statute := s!"{notif}, {item}: Rs. {perL} per litre of alcohol" }

/-- First matching rule per item (specific `sub` rules before the open ones). -/
def rules : List ExciseRule :=
  [cig "le60mm" 19350 "2402.20.20" true, cig "60to67mm" 50150 "2402.20.30" true, cig "67to72mm" 71450 "2402.20.40" true,
   cig "72to84mm" 81000 "2402.20.50" true, cig "gt84mm" 90050 "2402.20.60" true,
   cig "le60mm" 18270 "2402.20.20" false, cig "60to67mm" 47360 "2402.20.30" false, cig "67to72mm" 67470 "2402.20.40" false,
   cig "72to84mm" 76490 "2402.20.50" false, cig "gt84mm" 85030 "2402.20.60" false,
   { good := .petrol, name := "Excise duty (petrol)", perUnitNum := 72, validFrom := some (TaxKernel.Global.CalDay.ymd 2025 1 11),
     statute := s!"{espa}, HS 2710.12.21/.22/.29: Rs. 72 per litre" },
   { good := .diesel, name := "Excise duty (diesel)", sub := LkGlobal.LkSub.«super».text, perUnitNum := 57, validFrom := some (TaxKernel.Global.CalDay.ymd 2025 1 11),
     statute := s!"{espa}, HS 2710.19.41 (super diesel, low sulphur): Rs. 57 per litre" },
   { good := .diesel, name := "Excise duty (diesel)", perUnitNum := 50, validFrom := some (TaxKernel.Global.CalDay.ymd 2025 1 11),
     statute := s!"{espa}, HS 2710.19.42 (other diesel; a diesel item without sub 'super'): Rs. 50 per litre" },
   -- Gazette 2418/42 paras 6-11; sub establishes the stated production or relief conditions.
   liquor .beer "documentedExport" 0 "para (10), actual export",
   liquor .spirits "documentedExport" 0 "para (10), actual export",
   liquor .wine "documentedExport" 0 "para (10), actual export",
   liquor .beer "diplomaticForeignAccount" 0 "para (11), brewery issue to diplomatic mission paid from its foreign account",
   liquor .wine "plantFermented" 5735 "para (6), non-distilled non-cereal plant liquor other than toddy",
   liquor .wine "localPlantFermented" 1567 "para (7), solely local plants or potable local animal milk, non-distilled" (-1) 1800,
   liquor .spirits "milkPunch" 3982 "para (8), country-made milk punch",
   liquor .wine "countryCider" 4347 "para (9), country-made cider" (-1) 400,
   liquor .spirits "specialArrack" 7244 "item (1) special arrack",
   liquor .spirits "arrack" 7752 "item (2) molasses, palmyrah, coconut and processed arrack",
   liquor .spirits "" 7969 "item (3) country-made foreign spirits (local spirits without sub specialArrack/arrack)",
   liquor .beer "" 5735 "item (4) malt liquor not exceeding 5 % alcohol" (-1) 500,
   liquor .beer "" 6015 "item (5) malt liquor exceeding 5 % alcohol" 500 100000]

def families : List Family :=
  [{ exciseRuleFamily "Excise duty" rules true with run := fun _ g _ => (exciseRuleCharges rules g true).filter (0 < ·.base) }]

def unsupported (g : CanonGlobal) : List String :=
  let xs := consumptionX g
  (if xs.any (fun (s, x) => s.good == .cigarettes && !([LkGlobal.LkSub.«le60mm», LkGlobal.LkSub.«60to67mm», LkGlobal.LkSub.«67to72mm», LkGlobal.LkSub.«72to84mm», LkGlobal.LkSub.«gt84mm»].contains (LkGlobal.LkSub.ofText x.sub))) then
    ["5121 Excise duty (cigarettes): length band not given (consumption sub le60mm, 60to67mm, 67to72mm, 72to84mm or gt84mm); not computed"] else [])
  ++ (if g.year == 2025 && xs.any (fun (s, x) => [Good.petrol, .diesel, .beer, .spirits].contains s.good && (x.date == TaxKernel.Global.DateIn.absent || x.date.text < "2025-01-11")) then
    ["5121 Excise duty (petrol, diesel, liquor): 1-10 January 2025 (rates before Gazette 2418/42-43) not modelled (grade C); an undated item is charged for 355/365 of the year"] else [])
  ++ (if xs.any (fun (s, x) => (s.good == .beer || s.good == .spirits) && x.imported) then
    ["5121 Excise duty on imported liquor (ESPA customs rates, ch. 22): not modelled (grade C)"] else [])
  ++ (if xs.any (fun (s, x) => s.good == .tobaccoOther || (s.good == .wine && !((g.year == 2025 || g.year == 2026) && x.date.text >= "2025-01-11" && [LkGlobal.LkSub.«plantFermented», LkGlobal.LkSub.«localPlantFermented», LkGlobal.LkSub.«countryCider», LkGlobal.LkSub.«documentedExport»].contains (LkGlobal.LkSub.ofText x.sub)))) then
    ["5121 Excise duty (unclassified wine, other tobacco): not modelled (grade C)"] else [])
  ++ (if xs.any (fun (s, _) => s.good == .beer || s.good == .spirits) then
    ["5121 Excise duty: soft drinks, vehicles (ESPA Schedule I) and other liquor items of Notification 01/2025 not modelled"] else [])

def d (y : Nat) (s : Spend) (x : SpendX) : List Int :=
  ((rules.filter (·.appliesTo y s x)).take 1).map (·.duty y s x)
-- 200 cigarettes of 72-84 mm on 1.6.2025: 200 x 81.000 = 16 200; on 5.1.2025 (Order 2364/36): 200 x 76.490 = 15 298
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard d 2025 { good := .cigarettes, amount := 0, quantity := 200000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 6 1)), sub := "72to84mm" } == [16200]
#guard d 2025 { good := .cigarettes, amount := 0, quantity := 200000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 1 5)), sub := "72to84mm" } == [15298]
#guard d 2025 { good := .cigarettes, amount := 0, quantity := 200000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 6 1)) } == []
-- 10 l of petrol 720, other diesel 500, super diesel 570; petrol on 5.1.2025 not modelled
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard d 2025 { good := .petrol, amount := 0, quantity := 10000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 6 1)) } == [720]
#guard d 2025 { good := .petrol, amount := 0, quantity := 10000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 1 5)) } == []
#guard d 2025 { good := .diesel, amount := 0, quantity := 10000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 6 1)) } == [500]
#guard d 2025 { good := .diesel, amount := 0, quantity := 10000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 6 1)), sub := "super" } == [570]
-- 1 l of local spirits at 40 %: 0.4 x 7 969 = 3 187.6; processed arrack at 33.5 %: 0.335 x 7 752 = 2 596.9
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard d 2025 { good := .spirits, amount := 0, quantity := 1000, abvBp := 4000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 6 1)) } == [3187]
#guard d 2025 { good := .spirits, amount := 0, quantity := 1000, abvBp := 3350 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 6 1)), sub := "arrack" } == [2596]
#guard d 2025 { good := .spirits, amount := 0, quantity := 1000, abvBp := 4000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 6 1)), imported := true } == []
-- 10 l of beer: 5 % -> 0.5 x 5 735 = 2 867.5; 6 % -> 0.6 x 6 015 = 3 609
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard d 2025 { good := .beer, amount := 0, quantity := 10000, abvBp := 500 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 6 1)) } == [2867]
#guard d 2025 { good := .beer, amount := 0, quantity := 10000, abvBp := 600 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 6 1)) } == [3609]
-- the same rules in 2026 (key 2026 .same)
#guard d 2026 { good := .cigarettes, amount := 0, quantity := 200000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2026 3 1)), sub := "72to84mm" } == [16200]
#guard d 2026 { good := .petrol, amount := 0, quantity := 10000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2026 3 1)) } == [720]

end LkGlobal.Excise
