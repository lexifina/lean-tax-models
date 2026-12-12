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
    (versions [("2026-01-01", exciseWith caH1 caAviationH1), ("2026-07-01", exciseWith caH2 caAviationH2)])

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
  versions [("2026-01-01", UsGlobal.Consumption.vat), ("2026-10-01", { UsGlobal.Consumption.vat with standard := 1025 })]

def salesStatute1 : String :=
  UsGlobal.Consumption.vatStatute ++ "; 2026: unchanged to 30.9.2026 (CDTFA-823 rev. 10-26: the 0.50 % Los Angeles County General Retail Transactions and Use Tax is operative from 1.10.2026)"
def salesStatute2 : String :=
  "CDTFA-823 rev. 10-26 and CDTFA rate API: Los Angeles County General Retail Transactions and Use Tax 0.50 % operative 1.10.2026 (R&TC Part 1.6): City of Los Angeles 10.250 %"

def salesF : Family :=
  UsGlobal.Consumption.citySalesFamily
    (Family.dated "5112 California sales and use tax" UsGlobal.Consumption.vatF.covers
      (versions [("2026-01-01", vatFamily "5112 California sales and use tax" UsGlobal.Consumption.vat salesStatute1 .salesTax .state),
                 ("2026-10-01", vatFamily "5112 California sales and use tax" { UsGlobal.Consumption.vat with standard := 1025 } salesStatute2 .salesTax .state)]))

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
