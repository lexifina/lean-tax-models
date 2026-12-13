import UsGlobal.Consumption

/-!
# United States 2026: 5121 federal and California excises

* **Federal** (26 U.S.C. §§ 4081, 5001, 5041, 5051, 5701): not amended 2025-01-01..2026-11-22 (united-states-law, the
  Title 26 amending commits of that window are Pub. L. 119-21 and six procedural acts; none touches these sections;
  research `y2026/research/us.json`). Same rates as 2025. The current TTB table (fetched 2026-11-26), headed Calendar Years 2018 to Present, reads still wine 16% and under $1.07, over 16-21% $1.57, over 21-24% $3.15 per wine gallon; 26 USC 5041(b)(1)-(3). The strength bands use the separately read 2025 implementation. Ordinary still wine and general rates are supplied facts; carbonation, cider classes and producer credits are outside this representation.
* **California fuel** (R&TC § 7360 (d) annual adjustment, § 60050), CDTFA "Sales tax rates for fuels" (fetched
  2026-11-22): gasoline "$0.612" for 07/2025-06/2026 and "07/2026–06/2027 … $0.634"; diesel "$0.466" and "$0.482".
  Aviation gasoline is separately $0.190 and $0.197 per gallon in the same periods.
  Dated: the 2025-26 rates up to 30 June 2026, the 2026-27 rates from 1 July 2026 (`Family.dated`). Grade B (CDTFA
  determinations; gasoline annual adjustment in § 7360 (d) read from the held official CDTFA lawguide,
  2026-11-28; diesel adjustment and settlement rounding not newly verified).
* **California cigarettes and alcohol**: CDTFA "Tax rates for special taxes and fees": "$0.1435/cigarette ($2.87/pack
  of 20s)" from July 1, 2026; alcoholic beverage rates "July 15, 1991 – Present": unchanged.
-/

namespace UsGlobal.Y2026.Consumption
open TaxKernel TaxKernel.Global AmerCommon UsGlobal UsGlobal.Consumption

def federal26 : List ExLine :=
  UsGlobal.Consumption.federal.map fun l =>
    { l with statute := l.statute ++ "; 2026: not amended (Title 26 amending acts 2025-01-01..2026-11-22 read)" }

def caOther : List ExLine :=
  (UsGlobal.Consumption.california.filter fun l => l.good != .petrol && l.good != .diesel).map fun l =>
    { l with statute := l.statute ++ " (unchanged in 2026: CDTFA tax rates for special taxes and fees, 2026-11-22)" }

/-- California fuel lines: `petrol`, `diesel` are $ per gallon × 10^9 (the 2025 lines' unit). -/
def caFuel (petrol diesel : Int) (period : String) : List ExLine :=
  [{ good := .petrol, name := "California motor vehicle fuel tax", num := petrol, den := galL,
     statute := s!"R&TC § 7360 (d); CDTFA sales tax rates for fuels: {period}" },
   { good := .diesel, name := "California diesel fuel tax", num := diesel, den := galL,
     statute := s!"R&TC § 60050; CDTFA sales tax rates for fuels: {period}" }]

-- Y2026: CDTFA, 07/2025-06/2026: gasoline $0.612, diesel $0.466 per gallon
def caH1 : List ExLine := caFuel 612000000 466000000 "07/2025-06/2026, gasoline $0.612, diesel $0.466 per gallon" ++ caOther
-- Y2026: CDTFA, "07/2026–06/2027 … $0.634" (gasoline), "$0.482" (diesel)
def caH2 : List ExLine := caFuel 634000000 482000000 "07/2026-06/2027, gasoline $0.634, diesel $0.482 per gallon" ++ caOther
def caAviationH1 : ExLine := UsGlobal.Consumption.caAviationFuel 190000000 "07/2025-06/2026 $0.190 per gallon"
def caAviationH2 : ExLine := UsGlobal.Consumption.caAviationFuel 197000000 "07/2026-06/2027 $0.197 per gallon"

def exciseWith (ca : List ExLine) (aviation : ExLine) : Family :=
  { name := "5121 federal and California excises", covers := [.excise],
    run := fun _ g _ => exciseCharges (federal26.filter (fun e => e.good != .wine)) (UsGlobal.Consumption.nonAviationGasolineSpends g)
      ++ exciseCharges [UsGlobal.Consumption.federalAviation] (UsGlobal.Consumption.federalAviationSpends g)
      ++ exciseRuleCharges UsGlobal.Consumption.federalWine g
      ++ ((exciseCharges (ca.filter fun e => e.good == .petrol || e.good == .diesel) (UsGlobal.Consumption.californiaFuelSpends g)).map fun c => { c with level := .state })
      ++ ((exciseCharges [aviation] (UsGlobal.Consumption.californiaAviationFuelSpends g)).map fun c => { c with level := .state })
      ++ ((exciseCharges (ca.filter fun e => e.good == .wine || e.good == .beer) (UsGlobal.Consumption.californiaBeerWineSpends g)).map fun c => { c with level := .state })
      ++ ((exciseCharges (ca.filter fun e => e.good == .spirits) (UsGlobal.Consumption.californiaSpiritsSpends g)).map fun c => { c with level := .state })
      ++ ((exciseCharges (ca.filter fun e => e.good == .cigarettes) (UsGlobal.Consumption.californiaCigaretteSpends g)).map fun c => { c with level := .state })
      -- AS 43.50.090/190: the same 38 + 62 mills base levy applies in 2026.
      ++ ((exciseCharges [UsGlobal.Consumption.alaskaCigaretteBase] (UsGlobal.Consumption.alaskaCigaretteSpends g)).map fun c => { c with level := .state })
      -- AS43.60.010(a)(3)-(4),43.60.020: unchanged nonindexed rates in 2026.
      ++ UsGlobal.Consumption.alaskaAlcoholCharges g }

def exciseF : Family :=
  Family.dated "5121 federal and California excises" [.excise]
    (versions [((TaxKernel.Global.CalDay.ymd 2026 1 1), exciseWith caH1 caAviationH1), ((TaxKernel.Global.CalDay.ymd 2026 7 1), exciseWith caH2 caAviationH2)])

def families : List Family := [exciseF]

def unsupported (args : List String) (g : CanonGlobal) : List String :=
  ((UsGlobal.Consumption.unsupported args g).filter fun s => !s.startsWith "California fuel:")
  ++ (if g.consumption.any (fun s => s.good == .petrol || s.good == .diesel)
      then ["California fuel: excise requires an identified California terminal-rack removal, refinery-rack removal or non-bulk state entry; rates follow the event date (R&TC §§ 7362-7364, 60051-60052; CDTFA tables); other taxable events and exceptions need further facts; the sales tax on fuel is taken at the general rate"]
      else [])

-- 1 000 litres = 264.17 gallons
def thousandL (gd : Good) : Spend := { good := gd, amount := 1000, quantity := 1000000 }
def fuelDuty (xs : List ExLine) (gd : Good) : Int := ((xs.find? (·.good == gd)).map fun e => e.duty (thousandL gd)).getD 0
-- 2026 values: gasoline 264.17 × 0.612 = 161.67 (H1), × 0.634 = 167.48 (H2); diesel × 0.466 = 123.10, × 0.482 = 127.33
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard fuelDuty caH1 .petrol == 161
#guard fuelDuty caH2 .petrol == 167
#guard fuelDuty caH1 .diesel == 123
#guard fuelDuty caH2 .diesel == 127
-- year boundary: the 2025 model's line ($0.596, $0.454)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard fuelDuty UsGlobal.Consumption.california .petrol == 157
#guard fuelDuty UsGlobal.Consumption.california .diesel == 119
-- federal and the other California lines are the 2025 amounts
#guard fuelDuty federal26 .petrol == fuelDuty UsGlobal.Consumption.federal .petrol
#guard (caOther.map (·.num)) == ((UsGlobal.Consumption.california.filter fun l => l.good != .petrol && l.good != .diesel).map (·.num))

/-! ## 5112 sales tax, City of Los Angeles, by the event date (builder 4, research reviewer H errata)
CDTFA-823 (rev. 10-26) and the CDTFA rate API (10.25 % for the City of Los Angeles): the Los Angeles County General
Retail Transactions and Use Tax 0.50 % is operative 1.10.2026 to 30.9.2031 (R&TC Part 1.6, district tax). To 30.9.2026
the 2025 rate (9.750 %) applies unchanged; from 1.10.2026 10.250 %. A basket without a date is taken on 1 July. -/

def salesVat : Dated Vat :=
  versions [((TaxKernel.Global.CalDay.ymd 2026 1 1), UsGlobal.Consumption.vat), ((TaxKernel.Global.CalDay.ymd 2026 10 1), { UsGlobal.Consumption.vat with standard := 1025 })]

def salesStatute1 : String :=
  UsGlobal.Consumption.vatStatute ++ "; 2026: unchanged to 30.9.2026 (CDTFA-823 rev. 10-26: the 0.50 % Los Angeles County General Retail Transactions and Use Tax is operative from 1.10.2026)"
def salesStatute2 : String :=
  "CDTFA-823 rev. 10-26 and CDTFA rate API: Los Angeles County General Retail Transactions and Use Tax 0.50 % operative 1.10.2026 (R&TC Part 1.6): City of Los Angeles 10.250 %"

def salesF : Family :=
  UsGlobal.Consumption.citySalesFamily
    (Family.dated "5112 California sales and use tax" UsGlobal.Consumption.vatF.covers
      (versions [((TaxKernel.Global.CalDay.ymd 2026 1 1), vatFamily "5112 California sales and use tax" UsGlobal.Consumption.vat salesStatute1 .salesTax .state),
                 ((TaxKernel.Global.CalDay.ymd 2026 10 1), vatFamily "5112 California sales and use tax" { UsGlobal.Consumption.vat with standard := 1025 } salesStatute2 .salesTax .state)]))

def salesFamilies : List Family := [salesF]

-- 9.750 % to 30.9.2026, 10.250 % from 1.10.2026; food exempt in both
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((salesVat.at "2026-09-30").map (·.standard)) == some 975
#guard ((salesVat.at "2026-10-01").map (·.standard)) == some 1025
#guard ((salesVat.at "2026-10-01").map fun v => v.embedded { good := .clothing, amount := 11025 }) == some 1025
#guard ((salesVat.at "2026-10-01").map fun v => v.embedded { good := .food, amount := 11025 }) == some 0
-- year boundary: the 2025 rate
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard UsGlobal.Consumption.vat.embedded { good := .clothing, amount := 10975 } == 975

end UsGlobal.Y2026.Consumption

-- B7 statute tests: begin (dollars, 2026; expected values by arithmetic from the anchored CDTFA rates (UsGlobal/Anchors.lean); not the model's output)
section B7Aviation
private def b7g (s : String) : TaxKernel.Global.CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match TaxKernel.Global.parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
private def b7avg (date : String) : TaxKernel.Global.CanonGlobal :=
  b7g s!"\{\"id\":\"u\",\"year\":2026,\"date\":\"{date}\",\"household\":\{\"usState\":\"CA\",\"adults\":[\{\"age\":40}]},\"consumption\":[\{\"good\":\"petrol\",\"amount\":2000,\"quantity\":3785412,\"sub\":\"aviationGasoline\",\"fuelTaxState\":\"CA\",\"fuelTaxEvent\":\"terminalRackRemoval\"}]}"
private def b7av (date : String) : List Int :=
  ((UsGlobal.Y2026.Consumption.exciseF.run [] (b7g s!"\{\"id\":\"u\",\"year\":2026,\"date\":\"{date}\",\"household\":\{\"usState\":\"CA\",\"adults\":[\{\"age\":40}]},\"consumption\":[\{\"good\":\"petrol\",\"amount\":2000,\"quantity\":3785412,\"sub\":\"aviationGasoline\",\"fuelTaxState\":\"CA\",\"fuelTaxEvent\":\"terminalRackRemoval\"}]}") []).filter (·.tax == "California aviation gasoline tax")).map (·.due)
/- Cal. R&TC § 7360 with the CDTFA excise tax rate for aviation gasoline: $0.190 a gallon for 07/2025-06/2026 and $0.197
   for 07/2026-06/2027. 3,785,412 ml (1,000.00006 gallons): removal on 1 March 2026 -> 190; on 1 August 2026 -> 197. -/
-- provenance: statute (Cal. R&TC § 7360, CDTFA aviation gasoline rates, via anchors anchor_UsGlobal_Y2026_Consumption_caAviationH1 / _caAviationH2)
#guard ((UsGlobal.Y2026.Consumption.exciseF.run [] (b7avg "2026-03-01") []).filter (·.tax == "California aviation gasoline tax")).map (·.due) == [190]
#guard ((UsGlobal.Y2026.Consumption.exciseF.run [] (b7avg "2026-08-01") []).filter (·.tax == "California aviation gasoline tax")).map (·.due) == [197]
-- provenance: regression (L057 reviewer D16: the helper b7av, otherwise unused, gives the same figures as the guards above)
#guard b7av "2026-03-01" == [190] && b7av "2026-08-01" == [197]
end B7Aviation
-- B7 statute tests: end

-- B9 statute tests: begin (federal excise 2026 at large quantities, wrong-number detection)
/- B9: the existing guards use 100 gallons and 1,000 cigarettes, so the cents of each rate round away (18.4 cents a gallon on
100 gallons -> 18). Federal excise as in force in 2026 (law/usc26_4081.txt, usc26_5701.txt, usc26_5001.txt, usc26_5041.txt,
usc26_5051.txt), on 1,000,000 gallons (3,785,411,784 ml), 1,000,000 litres and 1,000,000 cigarettes (dollars, rounded down):
§ 4081 (a)(2)(A)(i), (iii), (B) gasoline 18.3 + 0.1 cents -> 184,000, diesel 24.3 + 0.1 cents -> 244,000 (on 1,000,000 litres = 264,172.05 gallons: 48,607.66 -> 48,607 and
64,457.98 -> 64,457); § 5701 (b)(1)
$50.33 per thousand -> 50,330; § 5001 (a)(1) $13.50 per proof gallon: 1,000,000 l at 40 % = 264,172.05 gallons x 0.8 =
211,337.64 proof gallons -> 2,853,058.17 -> 2,853,058; § 5041 (b)(1) $1.07 per wine gallon (not over 16 %) -> 282,664.10 ->
282,664; § 5051 (a)(1)(A) $18 per barrel of 31 gallons -> 8,521.68 barrels -> 153,390.03 -> 153,390. -/
-- provenance: statute (26 U.S.C. §§ 4081 (a)(2), 5001 (a)(1), 5041 (b)(1), 5051 (a)(1)(A), 5701 (b)(1), law/usc26_4081.txt, law/usc26_5701.txt)
#guard (UsGlobal.Y2026.Consumption.federal26.map fun l => l.duty { good := l.good, amount := 1, quantity := 3785411784 }).take 2 == [184000, 244000]
#guard UsGlobal.Y2026.Consumption.federal26.map (fun l => l.duty { good := l.good, amount := 1, quantity := 1000000000, abvBp := if l.good == .spirits then 4000 else 1200 })
  == [48607, 64457, 50330, 2853058, 282664, 153390]
-- B9 statute tests: end
