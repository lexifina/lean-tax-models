import TrGlobal.Consumption
import TrGlobal.Y2026.FuelNotices

/-! # Türkiye 2026: KDV and ÖTV (5111, 5121; builder 6, research reviewer H5 tr 10, 11)

**KDV**: no rate decision after CK 9126 (2024) in GİB's list to 1.10.2026, KDV art. 28 untouched (errata reviewer H4, A):
the 2025 charges, with the 2026 evidence on each statute.

**(III) (A) alcohol**: CK 10799 art. 2 (1) (RG 31/12/2025 5. Mük., in force that day; `research/src/tr/20251231M5-5_ocr.txt`)
sets the amounts used from 1/1/2026: beer 63 % / 12,4849 per degree-litre; 22.04 wine 61,3914; 2204.10 sparkling 414,7770;
22.05 626,0018; 2205.10.10 (≤ 18 %) 497,1163; 2206.00 135,4355; 2205.10.90.00.12, 2207.20, 22.08 1.919,1384 per litre of
alcohol; rakı (2208.90.48.00.11, 2208.90.71.00.11) 1.705,9025 (TR-specific sub `"raki"`). Art. 2 (2) keeps art. 12 (3)
off for January-June 2026; no other (III) (A) decision in 2026 (GİB list, 244 items), CK 11489 art. 2 suspends 12 (3) for
the cigarette goods only. TÜİK's June 2026 Yİ-ÜFE bulletin (3/7/2026, id 58032) prints the six-month +16,09 % change;
Law 4760 art. 12(3) applies it from announcement day. GİB's official 3/7/2026 list III(A), PDF SHA-256
3a0b3f32c9eec5c65fe3cbd63cf622e136ff170fccdff520906e712e5cabd9a4, directly prints the amounts below. The
old CK 10799 amounts apply to 2/7/2026; the printed new amounts apply from 3/7/2026. Undated annual lines use the
kernel's effective-window share, not an asserted transaction date.

**(III) (B) cigarettes**: CK 10799 45 %, asgari 1,9750, maktu 17,2720 to 2/7/2026 (12 (3) off January-June); **CK 11489**
(in force 3/7/2026; `research/src/tr/ck_11489_ocr.txt`): 42 %, asgari 2,2953 per stick, maktu 23,7404 per pack
(12 (3) off July-December 2026).

**(I) fuels**: CK 10799 amounts (95 oktan 14,8277, 98 oktan 15,5437, motorin 13,9006) to 4/3/2026; art. 12 (5) off for
all of 2026 (CK 10799 art. 1 (2), CK 11488 art. 3). From 5/3/2026, CK 10995 sliding-scale amounts for 95/98-octane petrol
and motorin are read from 53 dated official GİB notices (owner FUEL_NOTICES_2026.jsonl; each source URL, SHA-256, effective
date and Turkish figure is quoted beside its generated rule). Undated fuel remains unread. For motorin CK 11606 sets monthly amounts
from 13/8/2026 (0; 3; 6; 9; 12 TL/l from 1/9, 1/10, 1/11, 1/12/2026), for petrol CK 11488 art. 2 ends CK 10995 on 1/10/2026
and CK 11822 sets 7,90 / 8,90 (95 / 98 oktan) to 31/10/2026, 11,36 / 12,36 in November and the CK 10799 amounts from
1/12/2026. Separately listed plain/fruit soda 10 % and cola 35 %: restated by CK 10799 art. 2 (1); broad 20.09/22.02 categories require packaged/wholesale and exclusion-class facts (owners/TR/DRINK_SCOPE_2025_2026.md). -/

namespace TrGlobal.Y2026
open TaxKernel TaxKernel.Global R5Common TrGlobal

def kdvEvidence26 : String :=
  "; 2026: KDV: no rate decision after CK 9126 (2024) in GİB's list to 1.10.2026, KDV art. 28 untouched (errata reviewer H4, A)"

/-! ## (III) (A) alcohol -/

/-! Official GİB list III(A), effective 3/7/2026:
https://cdn.gib.gov.tr/api/gibportal-file/file/getFileResources?objectKey=arsiv/yardim-kaynaklar/yararli-bilgiler/ozel-tuketim-vergisi-oranlari/03072026_3sayili.pdf
SHA-256 3a0b3f32c9eec5c65fe3cbd63cf622e136ff170fccdff520906e712e5cabd9a4.
Each figure below is printed in the original Turkish beside its GTIP. Amounts are 1/10000 TL;
beer is per degree-litre, wine classes per litre, spirits/rakı per litre of contained alcohol.
-/
def alk20260703 : AlkAmounts :=
  { beer := 144937,      -- “2203.00 Malttan üretilen biralar” 14,4937 TL; 63 %
    wine := 712692,      -- “22.04 Taze üzüm şarabı” 71,2692 TL
    sparkling := 4815146, -- “2204.10 Köpüklü şaraplar” 481,5146 TL
    vermouth := 7267254, -- “22.05 Vermut ve diğer taze üzüm şarapları” 726,7254 TL
    vermouth18 := 5771023, -- “2205.10.10.00.00 Alkol derecesi hacim itibariyle % 18 veya daha az olanlar” 577,1023 TL
    fermented := 1572270, -- “2206.00 Fermente edilmiş diğer içecekler” 157,2270 TL
    spirits := 22279277, -- “2207.20 ...”; “22.08 ... damıtım yoluyla elde edilen alkollü içkiler” 2.227,9277 TL
    raki := 19803822 }   -- “2208.90.48.00.11 Rakı”; “2208.90.71.00.11 Rakı” 1.980,3822 TL

def alkWindows26 : List (Option TaxKernel.Global.CalDay × Option TaxKernel.Global.CalDay × AlkAmounts × String) :=
  [(none, (some (TaxKernel.Global.CalDay.ymd 2026 7 3)), alk10799, "CK 10799 art. 2 (1), (2); Law 4760 art. 12(3) before TÜİK 3/7/2026 announcement"),
   ((some (TaxKernel.Global.CalDay.ymd 2026 7 3)), none, alk20260703, "GİB list III(A) 3/7/2026, Law 4760 art. 12(3), TÜİK June Yİ-ÜFE +16,09 % announced 3/7/2026")]

def biraCharges26 (g : CanonGlobal) : List Charge :=
  biraChargesW alkWindows26 g

def alcoholCharges26 (g : CanonGlobal) : List Charge :=
  biraCharges26 g ++ alkWindows26.flatMap (fun w => exciseRuleCharges (ickiIn26 w) g (firstOnly := true))

-- 1 litre of 5 % beer at 120 TL in Jan-Jun 2026: asgari 12,4849 × 5 = 62,42 (63 % case 38): 62
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (biraAsgari26 (alkWindows26.getD 0 default)).dutyOn { good := .beer, amount := 120, quantity := 1000, abvBp := 500 } {} == 62
#guard (biraOran26 (alkWindows26.getD 0 default)).dutyOn { good := .beer, amount := 120, quantity := 1000, abvBp := 500 } {} == 38
-- year boundary: the same beer in the 2025 model's last window (3/7/2025, 11,5661 × 5 = 57,83)
#guard (biraAsgari (alkWindows.getD 2 default)).dutyOn { good := .beer, amount := 120, quantity := 1000, abvBp := 500 } {} == 57
-- 0,7 l of 40 % spirits in Jan-Jun 2026: 0,28 × 1.919,1384 = 537,36; 2025 (3/7/2025): 497
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((ickiIn26 (alkWindows26.getD 0 default)).getD 7 default).dutyOn { good := .spirits, amount := 1500, quantity := 700, abvBp := 4000 } {} == 537
#guard ((ickiIn (alkWindows.getD 2 default)).getD 7 default).dutyOn { good := .spirits, amount := 1500, quantity := 700, abvBp := 4000 } {} == 497
-- 0,7 l of 45 % rakı: 0,315 × 1.705,9025 = 537,36
#guard ((ickiIn26 (alkWindows26.getD 0 default)).getD 6 default).dutyOn { good := .spirits, amount := 1500, quantity := 700, abvBp := 4500 } { sub := "raki" } == 537
-- 1 litre of 12 % wine: 61,3914 in Jan-Jun 2026; 2025 (3/7/2025): 56,87
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((ickiIn26 (alkWindows26.getD 0 default)).getD 5 default).dutyOn { good := .wine, amount := 500, quantity := 1000, abvBp := 1200 } {} == 61
#guard ((ickiIn (alkWindows.getD 2 default)).getD 5 default).dutyOn { good := .wine, amount := 500, quantity := 1000, abvBp := 1200 } {} == 56
-- 2026 announcement boundary: 1 litre wine is 61 through 2/7, 71 from 3/7; 2025 guard above stays 56.
#guard ((ickiIn26 (alkWindows26.getD 1 default)).getD 5 default).dutyOn { good := .wine, amount := 500, quantity := 1000, abvBp := 1200 } {} == 71
#guard (biraAsgari26 (alkWindows26.getD 1 default)).dutyOn { good := .beer, amount := 120, quantity := 1000, abvBp := 500 } {} == 72
#guard ((ickiIn26 (alkWindows26.getD 1 default)).getD 7 default).dutyOn { good := .spirits, amount := 1500, quantity := 700, abvBp := 4000 } {} == 623
#guard ((ickiIn26 (alkWindows26.getD 1 default)).getD 6 default).dutyOn { good := .spirits, amount := 1500, quantity := 700, abvBp := 4500 } { sub := "raki" } == 623

/-! ## (III) (B) cigarettes -/

def tobacco26 : List ExciseRule :=
  [sigara none (some (TaxKernel.Global.CalDay.ymd 2026 7 3)) 4500 19750 172720 "CK 10799 45 %, asgari 1,9750, maktu 17,2720 (12 (3) off Jan-Jun 2026, CK 10799 art. 2 (2))",
   sigara (some (TaxKernel.Global.CalDay.ymd 2026 7 3)) none 4200 22953 237404 "CK 11489 42 %, asgari 2,2953, maktu 23,7404 from 3/7/2026 (12 (3) off Jul-Dec 2026, art. 2)"]

-- 20 sticks at 100 TL: to 2/7/2026 17,272 + max(45, 39,5) = 62,27; from 3/7/2026 the minimum 2,2953 × 20 + 23,7404 = 69,65
-- binds (23,7404 + 42 = 65,74); 2025 (24/10/2025, CK 10520): 16 + 45 = 61
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((tobacco26.getD 0 default).dutyOn { good := .cigarettes, amount := 100, quantity := 20000 } {}) == 62
#guard ((tobacco26.getD 1 default).dutyOn { good := .cigarettes, amount := 100, quantity := 20000 } {}) == 69
#guard ((tobacco.getD 4 default).dutyOn { good := .cigarettes, amount := 100, quantity := 20000 } {}) == 61
-- a 150 TL pack from 3/7/2026: 23,7404 + 63 = 86,74 (above the minimum)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((tobacco26.getD 1 default).dutyOn { good := .cigarettes, amount := 150, quantity := 20000 } {}) == 86

/-! ## (I) fuels -/

/-- petrol `(validFrom, validTo, 95 oktan, 98 oktan)` in 1/10000 TL per litre; CK10995 windows are appended from GİB notices -/
def benzinWindows26 : List (Option TaxKernel.Global.CalDay × Option TaxKernel.Global.CalDay × Int × Int × String) :=
  [(none, (some (TaxKernel.Global.CalDay.ymd 2026 3 5)), 148277, 155437, "CK 10799; 12 (5) off Jan-Jun 2026"),
   ((some (TaxKernel.Global.CalDay.ymd 2026 10 1)), (some (TaxKernel.Global.CalDay.ymd 2026 11 1)), 79000, 89000, "CK 11822 art. 1, 2 (to 31/10/2026)"),
   ((some (TaxKernel.Global.CalDay.ymd 2026 11 1)), (some (TaxKernel.Global.CalDay.ymd 2026 12 1)), 113600, 123600, "CK 11822 art. 1, 2 (1/11-30/11/2026)"),
   ((some (TaxKernel.Global.CalDay.ymd 2026 12 1)), none, 148277, 155437, "CK 11822 art. 1, 2 (from 1/12/2026)")]

/-- motorin `(validFrom, validTo, amount, source)`; CK10995 windows are appended from GİB notices -/
def motorinWindows26 : List (Option TaxKernel.Global.CalDay × Option TaxKernel.Global.CalDay × Int × String) :=
  [(none, (some (TaxKernel.Global.CalDay.ymd 2026 3 5)), 139006, "CK 10799; 12 (5) off Jan-Jun 2026"),
   ((some (TaxKernel.Global.CalDay.ymd 2026 8 13)), (some (TaxKernel.Global.CalDay.ymd 2026 9 1)), 0, "CK 11606 art. 1 (13/8-31/8/2026)"),
   ((some (TaxKernel.Global.CalDay.ymd 2026 9 1)), (some (TaxKernel.Global.CalDay.ymd 2026 10 1)), 30000, "CK 11606 art. 1 (September 2026)"),
   ((some (TaxKernel.Global.CalDay.ymd 2026 10 1)), (some (TaxKernel.Global.CalDay.ymd 2026 11 1)), 60000, "CK 11606 art. 1 (October 2026)"),
   ((some (TaxKernel.Global.CalDay.ymd 2026 11 1)), (some (TaxKernel.Global.CalDay.ymd 2026 12 1)), 90000, "CK 11606 art. 1 (November 2026)"),
   ((some (TaxKernel.Global.CalDay.ymd 2026 12 1)), none, 120000, "CK 11606 art. 1 (December 2026; 13,9006 from 1/1/2027)")]

def fuelRules26 : List ExciseRule :=
  (benzinWindows26.flatMap fun (f, t, b95, b98, src) =>
    [yakitRule .petrol "98" b98 f t s!"2710.12.49 kurşunsuz benzin 98 oktan ({src})",
     yakitRule .petrol "" b95 f t s!"2710.12.45 kurşunsuz benzin 95 oktan ({src})"])
  ++ (motorinWindows26.map fun (f, t, m, src) => yakitRule .diesel "" m f t s!"2710.19.43.00.11 motorin ({src})")
  ++ (gib10995PetrolWindows.flatMap fun (f, t, b95, b98, src) =>
    [yakitRule .petrol "98" b98 f t s!"2710.12.49 kurşunsuz benzin 98 oktan ({src})",
     yakitRule .petrol "" b95 f t s!"2710.12.45 kurşunsuz benzin 95 oktan ({src})"])
  ++ (gib10995DieselWindows.map fun (f, t, m, src) =>
    yakitRule .diesel "" m f t s!"2710.19.43.00.11 motorin ({src})")

/-- a dated line has at most one applicable duty; an undated line has no established period -/
def fuelCharges26 (g : CanonGlobal) : List Charge :=
  (consumptionX g).flatMap fun (s, x) =>
    if (dayOfYear? g.year x.date.text).isSome then
      let ms := fuelRules26.filter (·.appliesTo g.year s x)
      (ms.take 1).map (·.toCharge g.year s x)
    else []

-- 40 l of 95 octane: 593 (January), 316 (October), 454 (November); 98 octane in October 356
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((fuelRules26.getD 1 default).dutyOn { good := .petrol, amount := 2400, quantity := 40000 } {}) == 593
#guard ((fuelRules26.getD 3 default).dutyOn { good := .petrol, amount := 2400, quantity := 40000 } {}) == 316
#guard ((fuelRules26.getD 5 default).dutyOn { good := .petrol, amount := 2400, quantity := 40000 } {}) == 454
#guard ((fuelRules26.getD 2 default).dutyOn { good := .petrol, amount := 2400, quantity := 40000 } { sub := "98" }) == 356
-- 50 l of motorin: 695 (January), 0 (13/8-31/8), 150 (September), 600 (December); 2025 (3/7/2025): 649
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((fuelRules26.getD 8 default).dutyOn { good := .diesel, amount := 2800, quantity := 50000 } {}) == 695
#guard ((fuelRules26.getD 9 default).dutyOn { good := .diesel, amount := 2800, quantity := 50000 } {}) == 0
#guard ((fuelRules26.getD 10 default).dutyOn { good := .diesel, amount := 2800, quantity := 50000 } {}) == 150
#guard ((fuelRules26.getD 13 default).dutyOn { good := .diesel, amount := 2800, quantity := 50000 } {}) == 600
#guard ((yakitIn (yakitWindows.getD 1 default)).getD 2 default).dutyOn { good := .diesel, amount := 2800, quantity := 50000 } {} == 649
#guard fuelRules26.length == 168

/-- a fuel line with no established dated amount in the CK10995 period, or with no date -/
def slidingScale (year : Nat) (s : Spend) (x : SpendX) : Bool :=
  (s.good == .petrol || s.good == .diesel) && decide (0 < s.quantity) &&
    match dayOfYear? year x.date.text with
    | some d => decide (startDay year "2026-03-05" ≤ d) &&
        decide (d < startDay year (if s.good == .petrol then "2026-10-01" else "2026-08-13")) &&
        !(fuelRules26.any (·.appliesTo year s x))
    | none => true

/-! ## The family -/

def otv26 : List ExciseRule :=
  otv.map fun r => { r with statute := r.statute ++ "; 2026: restated unchanged by CK 10799 art. 2 (1)" }

def consumption26 : Family :=
  { name := "5111 KDV, 5121 ÖTV", covers := [.vat, .excise],
    run := fun a g p =>
      ((TrGlobal.consumption.run a g p).filter fun ch => ch.oecd != .excise).map
        (fun ch => { ch with statute := ch.statute ++ kdvEvidence26 })
      ++ exciseRuleCharges otv26 g ++ exciseRuleCharges tobacco26 g ++ alcoholCharges26 g ++ fuelCharges26 g }

/-- L057 (reviewer D14 2026-12-12): consumption inputs for the typed-drop guard below: every good, a household and a company
selling it, 2025 and 2026 (60 lines, all parsed). -/
private def d14Probe : List TaxKernel.Global.CanonGlobal :=
  (["food", "nonAlcoholic", "beer", "wine", "spirits", "cigarettes", "tobaccoOther", "clothing", "electricity", "gas", "petrol", "diesel", "heatingOil", "restaurants", "other"].flatMap fun good =>
    [2025, 2026].flatMap fun y => ["household", "company"].map fun e =>
      s!"\{\"schema\":\"global/2.0\",\"entity\":\"{e}\",\"year\":{y},\"id\":\"p\",\"household\":\{\"id\":\"h\",\"adults\":[\{\"age\":40,\"wages\":60000}],\"children\":[]},\"company\":\{\"turnover\":1300000,\"profit\":200000,\"sales\":[\{\"good\":\"{good}\",\"net\":100000}]},\"consumption\":[\{\"good\":\"{good}\",\"amount\":200000,\"quantity\":100000,\"abvBp\":{if good == "beer" then 500 else if good == "spirits" then 4000 else if good == "wine" then 1200 else 0}}]}").filterMap fun l =>
    match (Lean.Json.parse l).bind TaxKernel.Global.parseGlobal with
    | .ok g => some g
    | .error _ => none

-- provenance: property (L057 reviewer D14: on d14Probe the typed excise test (kernel ExciseRule.toCharge_oecd, filter_excise_eq_prefix) and the tax-prefix test it replaced agree on every charge of the family; the probe makes excise charges)
#guard d14Probe.length == 60 && ([TrGlobal.consumption]).all (fun f => d14Probe.all fun g => (f.run [] g []).all fun ch => (ch.oecd == .excise) == (["Özel Tüketim Vergisi"].any fun t => ch.tax.startsWith t)) && ([TrGlobal.consumption]).any (fun f => d14Probe.any fun g => (f.run [] g []).any (·.oecd == .excise))

def consumptionUnsupported26 (g : CanonGlobal) : List String :=
  consumptionUnsupported g
  ++ (if (consumptionX g).any (fun (s, x) => slidingScale g.year s x) then
    ["ÖTV list (I) fuels: an event date and a supported GİB CK10995 product class are needed to select the applicable official duty; the missing or unmatched amount is not computed"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard !slidingScale 2026 { good := .petrol, amount := 100, quantity := 1000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2026 9 30)) }
#guard !slidingScale 2026 { good := .petrol, amount := 100, quantity := 1000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2026 10 1)) }
#guard !slidingScale 2026 { good := .diesel, amount := 100, quantity := 1000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2026 8 12)) }
#guard !slidingScale 2026 { good := .diesel, amount := 100, quantity := 1000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2026 8 13)) }
#guard !slidingScale 2026 { good := .diesel, amount := 100, quantity := 1000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2026 3 3)) }

end TrGlobal.Y2026

-- B9 statute tests: begin (ÖTV (III) (A) 2026 at large quantities, wrong-number detection)
/- B9: the existing 2026 guards use 1 litre of beer and 0.7 litre of spirits, so the kuruş of each amount round away (5 x
12,4849 = 62,42 -> 62). ÖTV Law 4760 list (III) (A) amounts by CK 10799 art. 2 (1) to 2/7/2026 (law/ck10799_ocr.txt: beer
12,4849 TL per degree-litre, 22.08 spirits 1.919,1384 TL and rakı 1.705,9025 TL per litre of alcohol) and by GİB's list of
3/7/2026 (law/gib_otv3a_list_03072026_20261211.txt: 14,4937; 2.227,9277; 1.980,3822): 1 000 000 litres of beer at 5 % ->
5 000 000 degree-litres -> 62 424 500 / 72 468 500; of spirits at 40 % -> 400 000 l of alcohol -> 767 655 360 / 891 171 080;
of rakı at 45 % -> 450 000 l -> 767 656 125 / 891 171 990 (TL, the asgari amounts; rounded down). -/
-- provenance: statute (Law 4760 list (III) (A), CK 10799 art. 2 (1), GİB list III(A) 3/7/2026, law/ck10799_ocr.txt, law/gib_otv3a_list_03072026_20261211.txt)
#guard [0, 1].map (fun i => (TrGlobal.biraAsgari26 (TrGlobal.Y2026.alkWindows26.getD i default)).dutyOn { good := .beer, amount := 1, quantity := 1000000000, abvBp := 500 } {}) == [62424500, 72468500]
#guard [0, 1].map (fun i => ((TrGlobal.ickiIn26 (TrGlobal.Y2026.alkWindows26.getD i default)).getD 7 default).dutyOn { good := .spirits, amount := 1, quantity := 1000000000, abvBp := 4000 } {}) == [767655360, 891171080]
#guard [0, 1].map (fun i => ((TrGlobal.ickiIn26 (TrGlobal.Y2026.alkWindows26.getD i default)).getD 6 default).dutyOn { good := .spirits, amount := 1, quantity := 1000000000, abvBp := 4500 } { sub := "raki" }) == [767656125, 891171990]
-- B9 statute tests: end
