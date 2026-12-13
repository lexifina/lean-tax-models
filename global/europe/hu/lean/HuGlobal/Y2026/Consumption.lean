import HuGlobal.Consumption
import TaxKernel.Global2.Dated
import TaxKernel.WellFormed

/-!
# HU 2026: általános forgalmi adó (5111), jövedéki adó (5121) (builder 2, y2026 S3)

* **ÁFA**: research `y2026/research/hu.json` entry 1 (B): TEDB VAT situation 1. 7. 2026: 27 % / 18 % / 5 % as in 2025.
  From **2026-09-01** the 3/B. számú melléklet (0 %, 82. § (4)) holds "2. Kizárólag orvosi rendelvényhez kötött
  gyógyszerek" and "3. Humán gyógyászati célú magisztrális készítmények", both "Beiktatta: 2026. évi XL. törvény 2. §,
  2. melléklet. Hatályos: 2026. IX. 1-től" (net.jogtar.hu consolidated text read by the 2025 model, `hu/law/afa.html`,
  footnotes lbj953/lbj954; the 3. melléklet I. 1. 5 % line now excepts "a 3/B. számú melléklet 2. sora alá tartozó
  termékeket"). The model's `medicines` good is read as prescription-only medicines (0 % from 1. 9. 2026);
  non-prescription medicines stay 5 % and are not separated (flagged).
* **Excise** (research entry 2, B, TEDB record 4085 situation 1. 7. 2026, `y2026/research/src/tedb/HU`): beer 1 870 ->
  1 950 HUF per hl and % vol, ethyl alcohol 589 040 -> 614 370 HUF per hl of pure alcohol, from 2026-01-01 (research);
  still wine 0 HUF (TEDB 2026). Cigarettes (TEDB 4088 shows 33 690 HUF + 24 %, minimum 47 140 HUF on 1. 7. 2026, the
  date of the step not read) are not modelled for 2026 (grade C). Petrol follows NAV 2026 quarterly published rates under Jöt. 110. §; diesel and heating oil are not modelled.
-/

namespace HuGlobal.Y2026.Consumption
open TaxKernel TaxKernel.Global HuGlobal.Consumption

/-- From 2026-09-01: 82. § (4) with 3/B. számú melléklet 2.-3. (2026. évi XL. törvény): medicines 0 %. -/
def vatSep : Vat :=
  { vat with classOf := fun gd => match gd with
      | .medicines => .zero
      | g => vat.classOf g }

-- provenance: property (well-formedness of the parameter record)
theorem vatSep_valid : TaxKernel.Global.Vat.wf vatSep = true := by decide

def statuteJan : String := vatStatute ++ "; 2026: TEDB VAT 1. 7. 2026 unchanged (B)"
def statuteSep : String := vatStatute ++ "; from 2026-09-01 3/B. számú melléklet 2.-3. (vényköteles gyógyszerek, magisztrális készítmények) 0 % (2026. évi XL. törvény 2. §, 2. melléklet)"

/-- 2026 alcohol duties (TEDB HU 4085, 1. 7. 2026; research hu.json entry 2: from 2026-01-01). -/
def excise26 : Excise :=
  { rates := [
      { good := .petrol, name := "Excise duty on petrol", perUnitNum := 1588, perUnitDen := 10, statute := "Jöt. 110. § (1) a) aa), (4)-(5); NAV 2026 I-II: 158 800 Ft/ezer liter benzin" }, -- Jöt. 110. §; NAV 2026 I-II: "158 800 Ft/ezer liter benzin"
      { good := .beer, name := "Excise duty on beer", perUnitNum := 1950, onPureAlcohol := true, statute := "Jöt. (2016. évi LXVIII.) beer: 1 950 HUF per hl and % vol from 2026-01-01 (TEDB HU 4085, 1. 7. 2026, B)" },
      { good := .wine, name := "Excise duty on still wine", statute := "TEDB HU still wine (1. 7. 2026): 0 HUF per hl of product (B)" },
      { good := .spirits, name := "Excise duty on ethyl alcohol", perUnitNum := 61437, perUnitDen := 10, onPureAlcohol := true, statute := "Jöt. ethyl alcohol: 614 370 HUF per hl of pure alcohol from 2026-01-01 (TEDB HU 4085, 1. 7. 2026, B)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem excise26_valid : TaxKernel.Global.Excise.wf excise26 = true := by decide

/-- Jöt. 110. § (1) a) aa), (4)-(5); NAV 2026 III-IV: "165 630 Ft/ezer liter benzin". -/
def excise26Jul : Excise :=
  { rates := { good := .petrol, name := "Excise duty on petrol", perUnitNum := 16563, perUnitDen := 100, statute := "Jöt. 110. § (1) a) aa), (4)-(5); NAV 2026 III-IV: 165 630 Ft/ezer liter benzin" }
      :: (excise26.rates.filter fun r => r.good != .petrol) }

-- provenance: property (well-formedness of the parameter record)
theorem excise26Jul_valid : TaxKernel.Global.Excise.wf excise26Jul = true := by decide

set_option linter.unusedVariables false in
def fam (v : Vat) (st : String) (e : Excise) : Family :=
  { name := "5111 Általános forgalmi adó", covers := [.vat, .excise],
    run := fun args g prev =>
      (if g.consumption.isEmpty then [] else [v.basketCharge g.consumption st])
      ++ businessChargesFor v st g -- Áfa tv. 188. § (1)-(2), 191. § (2); 2026 HUF20m valid domestic election.
      ++ e.charges g.consumption }

def families : List Family :=
  [Family.dated "5111 Általános forgalmi adó" [.vat, .excise]
    (versions [((TaxKernel.Global.CalDay.ymd 2026 1 1), fam vat statuteJan excise26),
               ((TaxKernel.Global.CalDay.ymd 2026 7 1), fam vat statuteJan excise26Jul),
               ((TaxKernel.Global.CalDay.ymd 2026 9 1), fam vatSep statuteSep excise26Jul)])]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => s.good == .food) then ["food at 27 %; milk, eggs, pork, poultry, bovine meat and other 3. melléklet foods are 5 %"] else [])
  ++ (if smallActive g && !smallReady g && (businessChargesFor vat vatStatute g).isEmpty then
        ["Áfa tv. 188. §, 191. § (2): qualifying prior/current turnover, election or transaction sequence missing; domestic status unresolved"] else [])
  ++ (if g.consumption.any (fun s => s.good == .medicines) then ["medicines: 5 % to 2026-08-31, 0 % from 2026-09-01 read as prescription-only (3/B. 2.); non-prescription medicines stay 5 % (not separated)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .newspapers) then ["newspapers read as daily newspapers (0 %, 3/B. 1.); periodicals 5 % (3. melléklet I. 16.) not distinguished"] else [])
  ++ (if g.consumption.any (fun s => s.good == .cigarettes || s.good == .tobaccoOther) then ["5121 HU tobacco excise: carried forward, 2026 unverified (grade C; TEDB 1. 7. 2026: 33 690 HUF / 1 000 + 24 %, minimum 47 140 HUF, date of the step not read)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .diesel || s.good == .heatingOil) then ["5121 HU diesel/heating-oil excise not modelled: Jöt. 110. §"] else [])
  ++ (if g.consumption.any (fun s => s.good == .electricity || s.good == .gas) then ["5121 HU: excise on electricity and natural gas not modelled"] else [])

-- medicines: 5 % to 31. 8. 2026 (and in 2025), 0 % from 1. 9. 2026
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .medicines, amount := 10500 } == 500
#guard vatSep.embedded { good := .medicines, amount := 10500 } == 0
#guard vatSep.embedded { good := .clothing, amount := 12700 } == 2700 && vatSep.embedded { good := .hotels, amount := 10500 } == 500
-- beer 100 l at 5 %: 5 l of alcohol x 1 950 = 9 750 (2025: 9 350); spirits 100 l at 40 %: 40 x 6 143,7 = 245 748 (2025: 235 616)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard excise26.duty { good := .petrol, amount := 281850, quantity := 1000000 } == 158800 -- NAV 2026 I-II: "158 800 Ft/ezer liter benzin"
#guard excise26Jul.duty { good := .petrol, amount := 281850, quantity := 1000000 } == 165630 -- NAV 2026 III-IV: "165 630 Ft/ezer liter benzin"
#guard excise26.duty { good := .beer, amount := 300, quantity := 100000, abvBp := 500 } == 9750
#guard excise.duty { good := .beer, amount := 300, quantity := 100000, abvBp := 500 } == 9350
#guard excise26.duty { good := .spirits, amount := 2000, quantity := 100000, abvBp := 4000 } == 245748
#guard excise.duty { good := .spirits, amount := 2000, quantity := 100000, abvBp := 4000 } == 235616
#guard excise26.duty { good := .cigarettes, amount := 5000, quantity := 1000000 } == 0

end HuGlobal.Y2026.Consumption
