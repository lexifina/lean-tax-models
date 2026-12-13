import NpGlobal.Sub
import NpGlobal.Pit
import TaxKernel.Global2

/-! # Nepal: excise duty on cigarettes and beer (5121; builder 6c, research K c2025/np.json idx 3, grade A)

Excise Duty Act 2058 s. 3 and its Schedule (अन्तःशुल्क दरबन्दी), which each Finance Act substitutes whole for the fiscal
year from Shrawan 1:
* **Finance Act 2081** schedule (to 16.7.2025): cigarettes per 1 000 (प्रति एम), HS 2402.20.10-.24: non-filter 755,
  filter up to 70 mm 1 740, 70-75 mm 2 370, 75-85 mm 3 060, above 85 mm 4 200; beer (2203.00.10/.20) 240 per litre.
* **Finance Act 2082** s. 36 (8) (from 17.7.2025): cigarettes 778 / 1 792 / 2 441 / 3 213 / 4 410; beer 240.
* **Finance Act 2083** s. 56 (16) (from 17.7.2026; gazette scan, OCR): cigarettes 780 / 1 845 / 2 490 / 3 275 /
  4 578; beer 255. Dates from 17.7.2026 are in no key of this exe (FY 2083/84 not keyed): the rules are here for a
  later key 2027 and are checked by the guards below.
Input: the cigarette type in the item's `sub` (nonFilter, le70mm, 70to75mm, 75to85mm, gt85mm). Not modelled (listed):
spirits (per litre by strength in UP and per LP litre), wine outside the qualified route below, soft drinks, beedi, cigars, other tobacco, vehicles and
the other rows of the schedule (about 3 500 lines a year). Key 2026 (FY 2082/83 events to 16.7.2026): the FA 2082
schedule, `.same` in Y2026/Model.lean. -/

namespace NpGlobal.Excise
open TaxKernel TaxKernel.Global

def fa : Nat → String
  | 2081 => "Excise Duty Act 2058 Schedule as substituted by Finance Act 2081 (to 16.7.2025)"
  | 2082 => "Excise Duty Act 2058 Schedule as substituted by Finance Act 2082 s. 36 (8) (17.7.2025-16.7.2026)"
  | _ => "Excise Duty Act 2058 Schedule as substituted by Finance Act 2083 s. 56 (16) (from 17.7.2026; gazette scan, OCR)"

def win (act : Nat) : Option TaxKernel.Global.CalDay × Option TaxKernel.Global.CalDay :=
  match act with
  | 2081 => (none, (some (TaxKernel.Global.CalDay.ymd 2025 7 17)))
  | 2082 => (some (TaxKernel.Global.CalDay.ymd 2025 7 17), (some (TaxKernel.Global.CalDay.ymd 2026 7 17)))
  | _ => (some (TaxKernel.Global.CalDay.ymd 2026 7 17), none)

def cig (act : Nat) (sub : String) (perK : Int) (what : String) : ExciseRule :=
  { good := .cigarettes, name := "Excise duty (cigarettes)", sub, perUnitNum := perK, perUnitDen := 1000,
    validFrom := (win act).1, validTo := (win act).2,
    statute := s!"{fa act}, HS 2402.20 ({what}): Rs. {perK} per 1000 cigarettes" }

def beer (act : Nat) (perL : Int) : ExciseRule :=
  { good := .beer, name := "Excise duty (beer)", perUnitNum := perL, validFrom := (win act).1, validTo := (win act).2,
    statute := s!"{fa act}, HS 2203.00.10/.20: Rs. {perL} per litre" }

def cigs (act : Nat) (r : List Int) : List ExciseRule :=
  match r with
  | [a, b, c, d, e] => [cig act "nonFilter" a "non-filter", cig act "le70mm" b "filter, up to 70 mm",
                        cig act "70to75mm" c "filter, 70-75 mm", cig act "75to85mm" d "filter, 75-85 mm",
                        cig act "gt85mm" e "filter, above 85 mm"]
  | _ => []

def rules : List ExciseRule :=
  cigs 2081 [755, 1740, 2370, 3060, 4200] ++ cigs 2082 [778, 1792, 2441, 3213, 4410]
  ++ cigs 2083 [780, 1845, 2490, 3275, 4578] ++ [beer 2081 240, beer 2082 240, beer 2083 255]

/-- Qualified grape wine during the verified late-2025 schedule window.
Finance Act 2082 s. 36(8), Excise Act 2058 Schedule HS 2204.10/.21/.22/.29:
Rs. 460/litre through 17 percent ABV, Rs. 535/litre above 17 percent.
Official Law Commission copy: https://giwmscdnone.gov.np/media/pdf_upload/%E0%A4%86%E0%A4%B0%E0%A5%8D%E0%A4%A5%E0%A4%BF%E0%A4%95%20%E0%A4%90%E0%A4%A8%2C%20%E0%A5%A8%E0%A5%A6%E0%A5%AE%E0%A5%A8_tgydlry.pdf
The July commencement question is unresolved; this route covers explicit August-December2025 dates only. -/
def qualifiedGrapeWine (g : CanonGlobal) (s : Spend) (x : SpendX) : Bool :=
  g.year == 2025 && s.good == .wine && NpGlobal.NpSub.ofText x.sub == NpGlobal.NpSub.«grape» && !x.imported &&
  x.date.text >= "2025-08-01" && x.date.text < "2026-01-01" && s.abvBp > 50 && s.quantity > 0

def grapeWineCharges (g : CanonGlobal) : List Charge :=
  (consumptionX g).flatMap fun (s, x) =>
    if qualifiedGrapeWine g s x then
      let r : ExciseRule :=
        { good := .wine, name := "Excise duty (grape wine)",
          perUnitNum := if s.abvBp <= 1700 then 460 else 535,
          statute := "Finance Act 2082 s.36(8), Excise Duty Act2058 Schedule HS2204: grape wine through17percent Rs460/litre, above17percent Rs535/litre; verified August-December2025 window" }
      [r.toCharge g.year s x]
    else []

def families : List Family :=
  [{ exciseRuleFamily "Excise duty" rules with run := fun _ g _ => (exciseRuleCharges rules g).filter (0 < ·.base) ++ grapeWineCharges g }]

def unsupported (g : CanonGlobal) : List String :=
  let xs := consumptionX g
  (if xs.any (fun (s, x) => s.good == .cigarettes && !([NpGlobal.NpSub.«nonFilter», NpGlobal.NpSub.«le70mm», NpGlobal.NpSub.«70to75mm», NpGlobal.NpSub.«75to85mm», NpGlobal.NpSub.«gt85mm»].contains (NpGlobal.NpSub.ofText x.sub))) then
    ["5121 Excise duty (cigarettes): type not given (consumption sub nonFilter, le70mm, 70to75mm, 75to85mm or gt85mm); not computed"] else [])
  ++ (if xs.any (fun (s, x) => [Good.spirits, .wine, .tobaccoOther, .petrol, .diesel].contains s.good && !qualifiedGrapeWine g s x) then
    ["5121 Excise duty (spirits by strength, wine, other tobacco, fuel and the other schedule rows): not modelled (grade C)"] else [])

def d (y : Nat) (s : Spend) (x : SpendX) : List Int :=
  (rules.filter (·.appliesTo y s x)).map (·.duty y s x)
-- 200 filter cigarettes up to 70 mm: FA 2081 200 x 1.740 = 348; FA 2082 200 x 1.792 = 358.4; FA 2083 200 x 1.845 = 369
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard d 2025 { good := .cigarettes, amount := 0, quantity := 200000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 3 1)), sub := "le70mm" } == [348]
#guard d 2025 { good := .cigarettes, amount := 0, quantity := 200000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 9 1)), sub := "le70mm" } == [358]
#guard d 2026 { good := .cigarettes, amount := 0, quantity := 200000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2026 3 1)), sub := "le70mm" } == [358]
#guard d 2026 { good := .cigarettes, amount := 0, quantity := 200000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2026 9 1)), sub := "le70mm" } == [369]
-- the boundary: 16.7.2025 FA 2081, 17.7.2025 FA 2082 (1 000 non-filter: 755 / 778)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard d 2025 { good := .cigarettes, amount := 0, quantity := 1000000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 7 16)), sub := "nonFilter" } == [755]
#guard d 2025 { good := .cigarettes, amount := 0, quantity := 1000000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 7 17)), sub := "nonFilter" } == [778]
#guard d 2025 { good := .cigarettes, amount := 0, quantity := 1000000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 7 17)), sub := "gt85mm" } == [4410]
#guard d 2025 { good := .cigarettes, amount := 0, quantity := 200000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 9 1)) } == []
-- 10 l of beer: 2 400 in 2025 and to 16.7.2026, 2 550 from 17.7.2026
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard d 2025 { good := .beer, amount := 0, quantity := 10000, abvBp := 500 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 9 1)) } == [2400]
#guard d 2026 { good := .beer, amount := 0, quantity := 10000, abvBp := 500 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2026 7 16)) } == [2400]
#guard d 2026 { good := .beer, amount := 0, quantity := 10000, abvBp := 500 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2026 7 17)) } == [2550]

end NpGlobal.Excise
