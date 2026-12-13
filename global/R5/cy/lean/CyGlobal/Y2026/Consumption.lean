import CyGlobal.Consumption
import TaxKernel.Global2

/-! # Cyprus 2026: VAT (5111) and excise (5121) by the line's event date (builder B2, agents R3 cy 6, 7)

* VAT (A): CyLaw consolidated VAT Law captured 1.10.2026 (reviewer R3): art. 17 19 %; the schedule items used are the 2025 ones
  (the 2025 audit read the consolidation to ΚΔΠ 103/2026); household electricity (tariffs 01, 02, 08, 56) 19 % to 31.3.2026,
  9 % for metering 1.-30.4.2026 (Twelfth Schedule para 6, ΚΔΠ 82/2026; deleted from 30.4.2026 by ΚΔΠ 167/2026), 5 % for
  metering 1.5.2026-31.3.2027 (Fifth Schedule para 14, ΚΔΠ 167/2026). The metering date is read as the line's event date.
* Excise: Ν. 46(Ι)/2026 (Gazette 3.4.2026, A): unleaded petrol €359 and gas oil €330 per 1 000 l from 4.4 to 30.6.2026;
  extended to 17.9 by Ν. 120(Ι)/2026 and to 30.11.2026 by Ν. 125(Ι)/2026 (secondary note only, B); €429 / €400 again from
  1.12.2026. Alcohol, tobacco and heating gas oil: no 2026 amending law (2026 laws 2-118 read by title; Ν. 46(Ι)/2026 is
  the first amendment since 16(Ι)/2024) (B); the reported heating-oil cut from 1.11.2026 is not confirmed (not applied).
-/

namespace CyGlobal.Y2026.Consumption
open TaxKernel TaxKernel.Global R5Common CyGlobal

/-- VAT 2026: the 2025 classes, household electricity at `ec`. -/
def fpa26 (ec : RateClass) : Vat :=
  { CyGlobal.fpa with classOf := fun g => if g == .electricity then ec else CyGlobal.fpa.classOf g }

/-- Excise 2026: petrol and gas oil (motor fuel) per 1 000 l as given; the other rates as 2025 with the 2026 citation. -/
def efk26 (pet dsl : Int) (fuelSt : String) : Excise :=
  { rates := CyGlobal.efk.rates.map fun r =>
      if r.good == .petrol then { r with perUnitNum := pet, perUnitDen := 1000, statute := s!"Law 91(Ι)/2004 First Schedule classes 1)-4) (unleaded petrol €{pet} per 1 000 l); 2026: {fuelSt}" }
      else if r.good == .diesel then { r with perUnitNum := dsl, perUnitDen := 1000, statute := s!"Law 91(Ι)/2004 First Schedule classes 6), 10) (gas oil as motor fuel €{dsl} per 1 000 l); 2026: {fuelSt}" }
      else { r with statute := r.statute ++ "; 2026: no amending law in 2026 (laws 2-118 read by title; reviewer R3 cy 7, B)" } }

def vatSt : String := "VAT Law 95(Ι)/2000 art. 17 (19 %), 18 (5 %), 18Α (9 %), 18Β (3 %); Seventh Schedule; 2026: CyLaw consolidation of 1.10.2026 (reviewer R3 cy 6, A)"

/-- Excise Duties Law 91(I)/2004 art. 82 and Third Schedule item 1 (Cyprus
Customs consolidation, October 2026): "€1,10 τα 20 τσιγάρα και 34% επί της
ανώτερης τιμής λιανικής πώλησης"; minimum "€2,43 τα 20 τσιγάρα". Apply the
minimum to the combined specific and ad-valorem amount, before whole-euro
output rounding. `amount` is the total declared maximum retail price; `quantity`
is in thousandths of a cigarette. The 2025 family has the same calculation. -/
def cigaretteCharges26 (g : CanonGlobal) : List Charge :=
  (g.consumption.filter (fun s => s.good == .cigarettes)).map fun s =>
    let ordinary := divR .down (pos s.quantity * 110 * 10000 + pos s.amount * 3400 * 2000 * 1000) (2000 * 1000 * 10000)
    let minimum := divR .down (pos s.quantity * 243) (2000 * 1000)
    charge .excise "Ειδικός φόρος κατανάλωσης" s.quantity id
      (fun _ => max ordinary minimum) (event := "cigarettes") (bearer := .consumer)
      (statute := "Law 91(I)/2004 art. 82, Third Schedule item 1 (2026): €1.10/20 plus 34% maximum retail price, minimum €2.43/20; Cyprus Customs consolidation October 2026")

def fam (ec : RateClass) (ecSt : String) (pet dsl : Int) (fuelSt : String) : Family :=
  { CyGlobal.consumption with
    run := fun _ g _ =>
      (if g.consumption.isEmpty then [] else [(fpa26 ec).basketCharge g.consumption (vatSt ++ "; " ++ ecSt)])
      ++ (if g.entity == .company && !g.company.sales.isEmpty then
            [CyGlobal.businessVat (fpa26 ec) g.company "VAT Law 95(Ι)/2000 art. 17, First Schedule (€15.600); 2026: unchanged (CyLaw consolidation of 1.10.2026, reviewer R3 cy 6)"] else [])
      ++ (efk26 pet dsl fuelSt).charges (g.consumption.filter (fun s => s.good != .cigarettes))
      ++ cigaretteCharges26 g }

def el19 : String := "household electricity 19 % (metering to 31.3.2026)"
def el9 : String := "household electricity 9 % (Twelfth Schedule para 6, ΚΔΠ 82/2026; metering 1.-30.4.2026)"
def el5 : String := "household electricity 5 % (Fifth Schedule para 14, ΚΔΠ 167/2026; metering 1.5.2026-31.3.2027)"
def fuel25 : String := "the 2025 rate (Ν. 46(Ι)/2026 provisos not in force on this date)"
def fuel46 : String := "Ν. 46(Ι)/2026 art. 2: €359 / €330 from 4.4 to 30.6.2026 (A)"
def fuelExt : String := "the Ν. 46(Ι)/2026 rates extended to 17.9.2026 (Ν. 120(Ι)/2026) and 30.11.2026 (Ν. 125(Ι)/2026): secondary note only (B)"

def versions26 : Dated Family := versions [
  ((TaxKernel.Global.CalDay.ymd 2026 1 1), fam .standard el19 429 400 fuel25),
  ((TaxKernel.Global.CalDay.ymd 2026 4 1), fam .reduced el9 429 400 fuel25),
  ((TaxKernel.Global.CalDay.ymd 2026 4 4), fam .reduced el9 359 330 fuel46),
  ((TaxKernel.Global.CalDay.ymd 2026 5 1), fam .reduced2 el5 359 330 fuel46),
  ((TaxKernel.Global.CalDay.ymd 2026 7 1), fam .reduced2 el5 359 330 fuelExt),
  ((TaxKernel.Global.CalDay.ymd 2026 12 1), fam .reduced2 el5 429 400 "the provisos ended on 30.11.2026")]

def consumption26 : Family :=
  Family.dated "5111 ΦΠΑ, 5121 ειδικοί φόροι κατανάλωσης" [.vat, .excise] versions26

def unsupported26 (g : CanonGlobal) : List String :=
  CyGlobal.consumptionUnsupported g
  ++ (if g.consumption.any (·.good == .electricity) then ["5111 CY 2026: household electricity by the event date of the line, read as the metering date (19 % to 31.3, 9 % in April, 5 % from 1.5.2026); business tariffs 19 %"] else [])
  ++ (if g.consumption.any (·.good == .food) then ["5111 CY 2026: fresh meat and offal zero-rated 6.4-30.9.2026 (ΚΔΠ 168/2026): not applied (food not split; 5 %)"] else [])
  ++ (if g.consumption.any (·.good == .heatingOil) then ["5121 CY 2026: heating gas oil €74,73 per 1 000 l all year (a cut to €21 from 1.11.2026 is reported but its enactment was not confirmed)"] else [])

-- electricity: 119 at 19 % (Jan-Mar), 109 at 9 % (April), 105 at 5 % (from May) -> 19 / 9 / 5; 2025: 19
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fpa26 .standard).embedded { good := .electricity, amount := 11900 } == 1900
#guard (fpa26 .reduced).embedded { good := .electricity, amount := 10900 } == 900
#guard (fpa26 .reduced2).embedded { good := .electricity, amount := 10500 } == 500
#guard CyGlobal.fpa.embedded { good := .electricity, amount := 11900 } == 1900
#guard (fpa26 .reduced2).embedded { good := .food, amount := 10500 } == 500
-- fuel: 1 000 l petrol €429 (2025 and to 3.4.2026), €359 (4.4-30.11.2026); gas oil €400 / €330; spirits as 2025
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (efk26 359 330 "").duty { good := .petrol, amount := 1500, quantity := 1000000 } == 359
#guard (efk26 359 330 "").duty { good := .diesel, amount := 1500, quantity := 1000000 } == 330
#guard (efk26 429 400 "").duty { good := .petrol, amount := 1500, quantity := 1000000 } == 429
#guard CyGlobal.efk.duty { good := .petrol, amount := 1500, quantity := 1000000 } == 429
#guard CyGlobal.efk.duty { good := .diesel, amount := 1500, quantity := 1000000 } == 400
#guard (efk26 359 330 "").duty { good := .spirits, amount := 20, quantity := 1000, abvBp := 4000 } == 3
-- the version boundaries
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
/- Excise Duties Law 91(I)/2004 Third Schedule item 1 (law/cy_exc.html.txt, sha256 2100de0b99244d90…, Cyprus Customs
consolidation, in force 2026): "€1,10 τα 20 τσιγάρα και 34% επί της ανώτερης τιμής λιανικής πώλησης"; minimum "€2,43 τα 20
τσιγάρα". Quantity 13 473 000 thousandths = 13 473 cigarettes = 673,65 packs of 20.
- Specific duty: 673,65 × 1,10 = 741,015.
- Retail price 5 129: 34 % = 1 743,86; total 2 484,875 → 2 484. The minimum 673,65 × 2,43 = 1 636,9695 is lower.
- Retail price 1 000: 741,015 + 340 = 1 081,015, below the minimum 1 636,9695 → 1 636. -/
-- provenance: statute (Law 91(I)/2004 art. 82, Third Schedule item 1; arithmetic above)
#guard (cigaretteCharges26 { id := "t", household := { id := "t" }, consumption := [{ good := .cigarettes, amount := 5129, quantity := 13473000 }] }).map (·.due) == [2484]
#guard (cigaretteCharges26 { id := "t", household := { id := "t" }, consumption := [{ good := .cigarettes, amount := 1000, quantity := 13473000 }] }).map (·.due) == [1636]
#guard (versions26.at "2026-04-03").isSome && (versions26.at "2025-12-31").isNone
#guard ((versions [((TaxKernel.Global.CalDay.ymd 2026 4 1), 1), ((TaxKernel.Global.CalDay.ymd 2026 4 4), 2), ((TaxKernel.Global.CalDay.ymd 2026 12 1), 3)] : Dated Nat).at "2026-04-03") == some 1
#guard ((versions [((TaxKernel.Global.CalDay.ymd 2026 4 1), 1), ((TaxKernel.Global.CalDay.ymd 2026 4 4), 2), ((TaxKernel.Global.CalDay.ymd 2026 12 1), 3)] : Dated Nat).at "2026-11-30") == some 2

end CyGlobal.Y2026.Consumption
