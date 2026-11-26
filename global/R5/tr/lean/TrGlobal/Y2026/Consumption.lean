import TrGlobal.Consumption

/-! # Türkiye 2026: KDV and ÖTV (5111, 5121)

**KDV**: no rate decision after CK 9126 (2024) in GİB's list to 1.10.2026, KDV art. 28 untouched:
the 2025 charges, with the 2026 evidence on each statute.

**(III) (A) alcohol**: CK 10799 art. 2 (1) (RG 31/12/2025 5. Mük., in force that day)
sets the amounts used from 1/1/2026: beer 63 % / 12,4849 per degree-litre; 22.04 wine 61,3914; 2204.10 sparkling 414,7770;
22.05 626,0018; 2205.10.10 (≤ 18 %) 497,1163; 2206.00 135,4355; 2205.10.90.00.12, 2207.20, 22.08 1.919,1384 per litre of
alcohol; rakı (2208.90.48.00.11, 2208.90.71.00.11) 1.705,9025 (TR-specific sub `"raki"`). Art. 2 (2) keeps art. 12 (3)
off for January-June 2026; no other (III) (A) decision in 2026 (GİB list, 244 items), CK 11489 art. 2 suspends 12 (3) for
the cigarette goods only, so the statutory revaluation applies on **3/7/2026**: +16,09 % (TÜİK Yİ-ÜFE June 2026 from a
secondary bulletin only), 4 decimals half up as for 2025.

**(III) (B) cigarettes**: CK 10799 45 %, asgari 1,9750, maktu 17,2720 to 2/7/2026 (12 (3) off January-June); **CK 11489**
(in force 3/7/2026): 42 %, asgari 2,2953 per stick, maktu 23,7404 per pack
(12 (3) off July-December 2026).

**(I) fuels**: CK 10799 amounts (95 oktan 14,8277, 98 oktan 15,5437, motorin 13,9006) to 3/3/2026; art. 12 (5) off for
all of 2026 (CK 10799 art. 1 (2), CK 11488 art. 3). From 4/3/2026 the CK 10995 sliding scale (eşel mobil; daily amounts
in GİB notices, not extracted): **not computed, incomplete** (a note) until it ends: for motorin CK 11606 sets monthly amounts
from 13/8/2026 (0; 3; 6; 9; 12 TL/l from 1/9, 1/10, 1/11, 1/12/2026), for petrol CK 11488 art. 2 ends CK 10995 on 1/10/2026
and CK 11822 sets 7,90 / 8,90 (95 / 98 oktan) to 31/10/2026, 11,36 / 12,36 in November and the CK 10799 amounts from
1/12/2026. Soft drinks 10 % / 35 %: restated unchanged by CK 10799 art. 2 (1). -/

namespace TrGlobal.Y2026
open TaxKernel TaxKernel.Global R5Common TrGlobal

def kdvEvidence26 : String :=
  "; 2026: KDV: no rate decision after CK 9126 (2024) in GİB's list to 1.10.2026, KDV art. 28 untouched"

/-! ## (III) (A) alcohol -/

/-- art. 12 (3) on 3/7/2026: TÜİK Yİ-ÜFE six-month change +16,09 % (secondary bulletin) -/
def alkUp (a : AlkAmounts) (pctE2 : Int) : AlkAmounts :=
  { beer := reval a.beer pctE2, wine := reval a.wine pctE2, sparkling := reval a.sparkling pctE2,
    vermouth := reval a.vermouth pctE2, vermouth18 := reval a.vermouth18 pctE2, fermented := reval a.fermented pctE2,
    spirits := reval a.spirits pctE2, raki := reval a.raki pctE2 }

def alkWindows26 : List (String × String × AlkAmounts × String) :=
  [("", "2026-07-03", alk10799, "CK 10799 art. 2 (1); 12 (3) off Jan-Jun 2026"),
   ("2026-07-03", "", alkUp alk10799 1609, "CK 10799 amount + 16,09 % (art. 12 (3), 3/7/2026; PPI from a secondary bulletin)")]

#guard alkUp alk10799 1609 ==
  { beer := 144937, wine := 712693, sparkling := 4815146, vermouth := 7267255, vermouth18 := 5771023,
    fermented := 1572271, spirits := 22279278, raki := 19803822 }

def biraCharges26 (g : CanonGlobal) : List Charge :=
  biraChargesW alkWindows26 g

def alcoholCharges26 (g : CanonGlobal) : List Charge :=
  biraCharges26 g ++ alkWindows26.flatMap (fun w => exciseRuleCharges (ickiIn26 w) g (firstOnly := true))

-- 1 litre of 5 % beer at 120 TL: to 2/7/2026 asgari 12,4849 × 5 = 62,42 (63 % case 38): 62; from 3/7/2026 14,4937 × 5 = 72,47
#guard (biraAsgari26 (alkWindows26.getD 0 default)).dutyOn { good := .beer, amount := 120, quantity := 1000, abvBp := 500 } {} == 62
#guard (biraAsgari26 (alkWindows26.getD 1 default)).dutyOn { good := .beer, amount := 120, quantity := 1000, abvBp := 500 } {} == 72
#guard (biraOran26 (alkWindows26.getD 0 default)).dutyOn { good := .beer, amount := 120, quantity := 1000, abvBp := 500 } {} == 38
-- year boundary: the same beer in the 2025 model's last window (3/7/2025, 11,5661 × 5 = 57,83)
#guard (biraAsgari (alkWindows.getD 2 default)).dutyOn { good := .beer, amount := 120, quantity := 1000, abvBp := 500 } {} == 57
-- 0,7 l of 40 % spirits: 0,28 × 1.919,1384 = 537,36; from 3/7/2026 0,28 × 2.227,9278 = 623,82; 2025 (3/7/2025): 497
#guard ((ickiIn26 (alkWindows26.getD 0 default)).getD 7 default).dutyOn { good := .spirits, amount := 1500, quantity := 700, abvBp := 4000 } {} == 537
#guard ((ickiIn26 (alkWindows26.getD 1 default)).getD 7 default).dutyOn { good := .spirits, amount := 1500, quantity := 700, abvBp := 4000 } {} == 623
#guard ((ickiIn (alkWindows.getD 2 default)).getD 7 default).dutyOn { good := .spirits, amount := 1500, quantity := 700, abvBp := 4000 } {} == 497
-- 0,7 l of 45 % rakı: 0,315 × 1.705,9025 = 537,36
#guard ((ickiIn26 (alkWindows26.getD 0 default)).getD 6 default).dutyOn { good := .spirits, amount := 1500, quantity := 700, abvBp := 4500 } { sub := "raki" } == 537
-- 1 litre of 12 % wine: 61,3914 to 2/7/2026, 71,2693 after; 2025 (3/7/2025): 56,87
#guard ((ickiIn26 (alkWindows26.getD 0 default)).getD 5 default).dutyOn { good := .wine, amount := 500, quantity := 1000, abvBp := 1200 } {} == 61
#guard ((ickiIn26 (alkWindows26.getD 1 default)).getD 5 default).dutyOn { good := .wine, amount := 500, quantity := 1000, abvBp := 1200 } {} == 71
#guard ((ickiIn (alkWindows.getD 2 default)).getD 5 default).dutyOn { good := .wine, amount := 500, quantity := 1000, abvBp := 1200 } {} == 56

/-! ## (III) (B) cigarettes -/

def tobacco26 : List ExciseRule :=
  [sigara "" "2026-07-03" 4500 19750 172720 "CK 10799 45 %, asgari 1,9750, maktu 17,2720 (12 (3) off Jan-Jun 2026, CK 10799 art. 2 (2))",
   sigara "2026-07-03" "" 4200 22953 237404 "CK 11489 42 %, asgari 2,2953, maktu 23,7404 from 3/7/2026 (12 (3) off Jul-Dec 2026, art. 2)"]

-- 20 sticks at 100 TL: to 2/7/2026 17,272 + max(45, 39,5) = 62,27; from 3/7/2026 the minimum 2,2953 × 20 + 23,7404 = 69,65
-- binds (23,7404 + 42 = 65,74); 2025 (24/10/2025, CK 10520): 16 + 45 = 61
#guard ((tobacco26.getD 0 default).dutyOn { good := .cigarettes, amount := 100, quantity := 20000 } {}) == 62
#guard ((tobacco26.getD 1 default).dutyOn { good := .cigarettes, amount := 100, quantity := 20000 } {}) == 69
#guard ((tobacco.getD 4 default).dutyOn { good := .cigarettes, amount := 100, quantity := 20000 } {}) == 61
-- a 150 TL pack from 3/7/2026: 23,7404 + 63 = 86,74 (above the minimum)
#guard ((tobacco26.getD 1 default).dutyOn { good := .cigarettes, amount := 150, quantity := 20000 } {}) == 86

/-! ## (I) fuels -/

/-- petrol `(validFrom, validTo, 95 oktan, 98 oktan)` in 1/10000 TL per litre; no window 5/3-30/9/2026 (sliding scale) -/
def benzinWindows26 : List (String × String × Int × Int × String) :=
  [("", "2026-03-05", 148277, 155437, "CK 10799; 12 (5) off Jan-Jun 2026"),
   ("2026-10-01", "2026-11-01", 79000, 89000, "CK 11822 art. 1, 2 (to 31/10/2026)"),
   ("2026-11-01", "2026-12-01", 113600, 123600, "CK 11822 art. 1, 2 (1/11-30/11/2026)"),
   ("2026-12-01", "", 148277, 155437, "CK 11822 art. 1, 2 (from 1/12/2026)")]

/-- motorin `(validFrom, validTo, amount, source)`; no window 5/3-12/8/2026 (sliding scale) -/
def motorinWindows26 : List (String × String × Int × String) :=
  [("", "2026-03-05", 139006, "CK 10799; 12 (5) off Jan-Jun 2026"),
   ("2026-08-13", "2026-09-01", 0, "CK 11606 art. 1 (13/8-31/8/2026)"),
   ("2026-09-01", "2026-10-01", 30000, "CK 11606 art. 1 (September 2026)"),
   ("2026-10-01", "2026-11-01", 60000, "CK 11606 art. 1 (October 2026)"),
   ("2026-11-01", "2026-12-01", 90000, "CK 11606 art. 1 (November 2026)"),
   ("2026-12-01", "", 120000, "CK 11606 art. 1 (December 2026; 13,9006 from 1/1/2027)")]

def fuelRules26 : List ExciseRule :=
  (benzinWindows26.flatMap fun (f, t, b95, b98, src) =>
    [yakitRule .petrol "98" b98 f t s!"2710.12.49 kurşunsuz benzin 98 oktan ({src})",
     yakitRule .petrol "" b95 f t s!"2710.12.45 kurşunsuz benzin 95 oktan ({src})"])
  ++ motorinWindows26.map fun (f, t, m, src) => yakitRule .diesel "" m f t s!"2710.19.43.00.11 motorin ({src})"

def carriedFuelRules26 : List ExciseRule :=
  ([yakitRule .petrol "98" 155437 "2026-03-05" "2026-10-01" "2025 closing rate, 98 octane",
    yakitRule .petrol "" 148277 "2026-03-05" "2026-10-01" "2025 closing rate, 95 octane",
    yakitRule .diesel "" 139006 "2026-03-05" "2026-08-13" "2025 closing rate, diesel"]).map fun r =>
      { r with statute := r.statute ++ "; carried forward, 2026 unverified (daily sliding-scale amounts unread)" }

/-- each rule's window is disjoint from the others of its good and sub: `firstOnly` picks the line's window -/
def fuelCharges26 (g : CanonGlobal) : List Charge :=
  (consumptionX g).flatMap fun (s, x) =>
    let ms := (fuelRules26 ++ carriedFuelRules26).filter (·.appliesTo g.year s x)
    let ms := if (dayOfYear? g.year x.date).isSome then ms.take 1 else
      (ms.foldl (fun acc r => if acc.any (fun q => q.validFrom == r.validFrom) then acc else acc ++ [r]) [])
    ms.map (·.toCharge g.year s x)

-- 40 l of 95 octane: 593 (January), 316 (October), 454 (November); 98 octane in October 356
#guard ((fuelRules26.getD 1 default).dutyOn { good := .petrol, amount := 2400, quantity := 40000 } {}) == 593
#guard ((fuelRules26.getD 3 default).dutyOn { good := .petrol, amount := 2400, quantity := 40000 } {}) == 316
#guard ((fuelRules26.getD 5 default).dutyOn { good := .petrol, amount := 2400, quantity := 40000 } {}) == 454
#guard ((fuelRules26.getD 2 default).dutyOn { good := .petrol, amount := 2400, quantity := 40000 } { sub := "98" }) == 356
-- 50 l of motorin: 695 (January), 0 (13/8-31/8), 150 (September), 600 (December); 2025 (3/7/2025): 649
#guard ((fuelRules26.getD 8 default).dutyOn { good := .diesel, amount := 2800, quantity := 50000 } {}) == 695
#guard ((fuelRules26.getD 9 default).dutyOn { good := .diesel, amount := 2800, quantity := 50000 } {}) == 0
#guard ((fuelRules26.getD 10 default).dutyOn { good := .diesel, amount := 2800, quantity := 50000 } {}) == 150
#guard ((fuelRules26.getD 13 default).dutyOn { good := .diesel, amount := 2800, quantity := 50000 } {}) == 600
#guard ((yakitIn (yakitWindows.getD 1 default)).getD 2 default).dutyOn { good := .diesel, amount := 2800, quantity := 50000 } {} == 649
#guard fuelRules26.length == 14

/-- a fuel line in the CK 10995 sliding-scale period (petrol 5/3-30/9, motorin 5/3-12/8/2026), or undated -/
def slidingScale (year : Nat) (s : Spend) (x : SpendX) : Bool :=
  (s.good == .petrol || s.good == .diesel) && decide (0 < s.quantity) &&
    match dayOfYear? year x.date with
    | some d => decide (startDay year "2026-03-05" ≤ d) &&
        decide (d < startDay year (if s.good == .petrol then "2026-10-01" else "2026-08-13"))
    | none => true

/-! ## The family -/

def otv26 : List ExciseRule :=
  otv.map fun r => { r with statute := r.statute ++ "; 2026: restated unchanged by CK 10799 art. 2 (1)" }

def consumption26 : Family :=
  { name := "5111 KDV, 5121 ÖTV", covers := [.vat, .excise],
    run := fun a g p =>
      ((TrGlobal.consumption.run a g p).filter fun ch => !ch.tax.startsWith "Özel Tüketim Vergisi").map
        (fun ch => { ch with statute := ch.statute ++ kdvEvidence26 })
      ++ exciseRuleCharges otv26 g ++ exciseRuleCharges tobacco26 g ++ alcoholCharges26 g ++ fuelCharges26 g }

def consumptionUnsupported26 (g : CanonGlobal) : List String :=
  consumptionUnsupported g
  ++ (if (consumptionX g).any (fun (s, x) => slidingScale g.year s x) then
    ["ÖTV list (I) fuels 5/3/2026-30/9/2026 (petrol) and 5/3/2026-12/8/2026 (motorin): CK10995 dated4March2026 published5March2026 RG33187, art6 effectivepublication; sliding scale (daily amounts in GİB notices, not extracted): carried forward, 2026 unverified (2025 closing rates for that period)"] else [])

#guard slidingScale 2026 { good := .petrol, amount := 100, quantity := 1000 } { date := "2026-09-30" }
#guard !slidingScale 2026 { good := .petrol, amount := 100, quantity := 1000 } { date := "2026-10-01" }
#guard slidingScale 2026 { good := .diesel, amount := 100, quantity := 1000 } { date := "2026-08-12" }
#guard !slidingScale 2026 { good := .diesel, amount := 100, quantity := 1000 } { date := "2026-08-13" }
#guard !slidingScale 2026 { good := .diesel, amount := 100, quantity := 1000 } { date := "2026-03-03" }

#guard ((carriedFuelRules26.getD 1 default).dutyOn { good := .petrol, amount := 2400, quantity := 40000 } {}) == 593
#guard ((carriedFuelRules26.getD 2 default).dutyOn { good := .diesel, amount := 2800, quantity := 50000 } {}) == 695
#guard carriedFuelRules26.length == 3

end TrGlobal.Y2026
