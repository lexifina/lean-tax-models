import TaxKernel
import TaxKernel.WellFormed

-- Copied from the vendored 1.x `NOTax/Params.lean` by y2026/tools/pit_copy.py (namespace NOTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# NOTax26.Params: every 2025 amount and rate, with its provision

Income year 2025 (inntektsåret 2025 = calendar year 2025), a resident of Oslo. Money in whole kroner, rates in
basis points (kernel convention). Sources and URLs: `refs/PARAMS.md` (P1-P26).

* **sktl.** skatteloven (lov 26. mars 1999 nr. 14), read in the Global law record (Lovdata consolidated text).
* **SV 2025** Stortingets skattevedtak for inntektsåret 2025, FOR-2024-12-13-3203 (amended FOR-2025-12-18-2746).
* **ftrl.** folketrygdloven (lov 28. februar 1997 nr. 19); **TA 2025** the Storting's resolution on contributions
  to the National Insurance for 2025 (Innst. 3 S (2024–2025) III).
-/

namespace NOTax26
open TaxKernel

/-! ## Tax on alminnelig inntekt (22 %): three taxes on one base -/

/-- SV 2025 § 3-8: "Den kommunale inntektsskattøren for personlige skattytere og dødsbo skal være maksimum
12,75 pst." (Oslo assumed at the maximum). -/
def kommuneRate : Int := 1275
/-- SV 2025 § 3-8: "Den fylkeskommunale inntektsskattøren ... skal være maksimum 2,65 pst." -/
def fylkeRate : Int := 265
/-- SV 2025 § 3-2 (2): "For personlig skattepliktig og dødsbo ellers: 6,6 pst."; (1) "Fellesskatten skal
beregnes på samme grunnlag som inntektsskatten til kommunene." -/
def fellesRate : Int := 660
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem alminnelig_22 : kommuneRate + fylkeRate + fellesRate = 2200 := by decide

/-! ## Trinnskatt on personinntekt -/

/-- SV 2025 § 3-1: "1,7 pst. for den delen av inntekten som overstiger 217 400 kroner, 4,0 pst. ... 306 050
kroner, 13,7 pst. ... 697 150 kroner, 16,7 pst. ... 942 400 kroner, og 17,7 pst. ... 1 410 750 kroner". -/
def trinnskatt : Schedule :=
  Schedule.ofList [(0, 0), (217400, 170), (306050, 400), (697150, 1370), (942400, 1670), (1410750, 1770)]

-- provenance: property (well-formedness of the parameter record)
theorem trinnskatt_valid : TaxKernel.Schedule.wf trinnskatt = true := by decide

/-- sktl. § 17-1 (2) d: "trinnskatt til staten fastsatt etter de to laveste prosentsatsene" (the part of the
trinnskatt charged in trinn 1 and 2). -/
def trinnskattLow2 : Schedule :=
  Schedule.ofList [(0, 0), (217400, 170), (306050, 400), (697150, 0)]

-- provenance: property (well-formedness of the parameter record)
theorem trinnskattLow2_valid : TaxKernel.Schedule.wf trinnskattLow2 = true := by decide

/-! ## Minstefradrag and personfradrag -/

/-- sktl. § 6-32 (1) a: "gis med 46 prosent av summen av slik inntekt". -/
def minstWageRate : Int := 4600
/-- SV 2025 § 6-1: "skal ikke settes høyere enn 92 000 kroner". -/
def minstWageMax : Int := 92000
/-- sktl. § 6-32 (1) b: "Minstefradrag i pensjonsinntekt ... gis med 40 prosent". -/
def minstPensionRate : Int := 4000
/-- SV 2025 § 6-1 annet ledd: "skal ikke settes høyere enn 73 150 kroner". -/
def minstPensionMax : Int := 73150
/-- sktl. § 15-4; SV 2025 § 6-3: "Fradrag etter skatteloven § 15-4 er 108 550 kroner i klasse 1." -/
def personfradrag : Int := 108550

/-! ## Trygdeavgift (ftrl. § 23-3, TA 2025 §§ 6-8) -/

/-- TA 2025 § 6 (low rate: pensions, persons under 17 or over 69): "beregnes trygdeavgift med 5,1 pst." -/
def taLow : Int := 510
/-- TA 2025 § 7 (middle rate: wages, ftrl. § 23-3 annet ledd nr. 2): "med 7,7 pst." -/
def taMid : Int := 770
/-- TA 2025 § 8 (high rate: business income, nr. 3): "med 10,9 pst." -/
def taHigh : Int := 1090
/-- ftrl. § 23-3 (4): "Det skal ikke betales avgift når inntekten er inntil 99 650 kroner." -/
def taFloor : Int := 99650
/-- ftrl. § 23-3 (4): "Avgiften må ikke utgjøre mer enn 25 prosent av den del av inntekten som overstiger
99 650 kroner." -/
def taCapRate : Int := 2500

/-! ## Owner income (aksjonærmodellen) -/

/-- sktl. § 10-11 (1) and § 10-31 (1)-(2): "oppjusteres med 1,72" (as a fraction 172/100). -/
def oppNum : Int := 172
def oppDen : Int := 100
/-- FSFIN § 10-12-1; Skatteetaten satser 2025: "3,6 prosent for inntektsåret 2025". -/
def skjermingsrente : Int := 360

/-! ## Deductions in alminnelig inntekt -/

/-- sktl. § 6-48 (3); SV 2025 § 6-2: "ikke settes høyere enn 25 000 kroner for ett barn. Fradragsgrensen økes
med inntil 15 000 kroner for hvert ytterligere barn." -/
def foreldreFirst : Int := 25000
def foreldreNext : Int := 15000
/-- sktl. § 6-48 (1): "hjemmeboende barn som er under 12 år i inntektsåret". -/
def foreldreAge : Nat := 12
/-- sktl. § 6-47 (1) c-d (2025 limit; the 2026 text reads 25 000): Skatteetaten satser 2025 "15 000 kroner". -/
def ipsMax : Int := 15000
/-- sktl. § 6-50 (5): "bare når gaven utgjør minst 500 kroner ... maksimalt fradrag ... 25 000 kroner". -/
def giftMin : Int := 500
def giftMax : Int := 25000

/-! ## Tax credits (skattefradrag) and the low-income limit -/

/-- SV 2025 § 6-5: "Fradraget som nevnt i skatteloven § 16-1 første ledd skal være 36 000 kroner." -/
def pensionCreditFull : Int := 36000
/-- 2025 pension-income-credit taper: the official Skatteetaten 2025 table says “Sats 16,7 %” in trinn 1 and
“Sats 6,0 %” in trinn 2, at NOK 276 400 and 422 950; fetched 2026-11-26, page selected for income year 2025,
https://www.skatteetaten.no/satser/skattefradrag-for-pensjonsinntekt/?year=2025, SHA-256
6f4dc414240d1104513b37a8e004abb697d5e916615eed4b4356bf8c0ee9f450. 2025 maximum NOK 36 000 and thresholds are
also in Stortingets skattevedtak 2025 § 6-5: “Fradraget som nevnt i skatteloven § 16-1 første ledd skal være
36 000 kroner” and “276 400 kroner i trinn 1 og 422 950 kroner i trinn 2”; held
global/europe/no/law/stv_skatt2025.txt, SHA-256
7a370ebd85f9e242689fe50109ac804bd15533d1265c17208005115b3de337e4. -/
def pensionCreditTaper : Schedule := Schedule.ofList [(0, 0), (276400, 1670), (422950, 600)]

-- provenance: property (well-formedness of the parameter record)
theorem pensionCreditTaper_valid : TaxKernel.Schedule.wf pensionCreditTaper = true := by decide
/-- Skatteloven § 16-10 (2)-(3), income years 2025 and 2026: “10 prosent av innbetalt sparebeløp”; annual
maximum “kan ikke overstige 27 500 kroner per inntektsår”; account total “300 000 kroner”. Current consolidated
official Lovdata text, https://lovdata.no/lov/1999-03-26-14/%C2%A716-10, fetched 2026-11-26, SHA-256
7d8d1a93c64a4f8e5a0183dfd7b2512c2335f9bb1bfa84b108bd53a4ab29af73. -/
def bsuRate : Int := 1000
def bsuMax : Int := 27500
/-- Skatteloven § 16-10 (1), income years 2025 and 2026: “til og med det inntektsåret vedkommende fyller 33
år”. Current consolidated official Lovdata text, https://lovdata.no/lov/1999-03-26-14/%C2%A716-10, fetched
2026-11-26, SHA-256 7d8d1a93c64a4f8e5a0183dfd7b2512c2335f9bb1bfa84b108bd53a4ab29af73. -/
def bsuLastAge : Nat := 33
/-- SV 2025 § 6-4 as amended 18 Dec 2025 (FOR-2025-12-18-2746): "157 450 kroner for enslige og 145 550 kroner for
hver ektefelle" (original resolution: 147 450 and 135 550). -/
def sbSingle : Int := 157450
def sbSpouse : Int := 145550
/-- sktl. § 17-1 (2): "ikke utgjøre mer enn 55 prosent av overstigende beløp". -/
def sbRate : Int := 5500
/-- sktl. § 17-1 (3): "en og en halv prosent av skattyters nettoformue ... utover 200 000 kroner for enslige og
100 000 kroner for hver ektefelle". -/
def sbWealthRate : Int := 150
def sbWealthFreeSingle : Int := 200000
def sbWealthFreeSpouse : Int := 100000

/-! ## Benefits (NAV) — 2026 -/

/-- Barnetrygd per eligible child under 18 for 2026. NAV lists “Fra og med 1. oktober 2025 til og med 31. januar
2026” with “Ordinær barnetrygd, barn 0-18 år” at “1 968 kroner”; from 1 February 2026 it lists “Ordinær barnetrygd,
barn 0-18 år” at “2 012 kroner”. Annual amount: 1 968 + 11 ×
2 012. Official NAV https://www.nav.no/barnetrygd (page modified 2026-06-22, fetched 2026-11-26, SHA-256
4ace982e2953718bb01ff5ed3f9ae59f6ae43420ea05679dfe6c5b8359ecb859); Barnetrygdloven § 10: “Barnetrygd gis med de
beløp som fastsettes av Stortinget.” -/
def barnetrygdYear : Int := 1968 + 11 * 2012
/-- Utvidet barnetrygd per eligible single parent for 2026: NAV's history says “Fra og med 1. juli 2023 til og med
31. januar 2026” and lists “Utvidet barnetrygd” at “2516 kroner”; its current amount is “2 572 kroner i måneden”.
Annual amount: 2 516 + 11 × 2 572. Official NAV
https://www.nav.no/utvidet-barnetrygd (page modified 2026-06-22, fetched 2026-11-26, SHA-256
90df41b02fd6abd76979b74103025c036f576887e319da3b564ffdd3ac66abe4); Barnetrygdloven § 10 delegates annual amounts
to Stortinget. -/
def utvidetYear : Int := 2516 + 11 * 2572
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem barnetrygd_value : barnetrygdYear = 24100 := by decide
theorem utvidet_value : utvidetYear = 30808 := by decide

/-! ## Company side (owner-manager comparisons only) -/

/-- SV 2025 § 3-3: "svarer skatt til staten med 22 pst. av inntekten". -/
def corpRate : Int := 2200
/-- TA 2025 § 3: "Sone I: 14,1 pst." (arbeidsgiveravgift, Oslo). -/
def agaRate : Int := 1410

end NOTax26
