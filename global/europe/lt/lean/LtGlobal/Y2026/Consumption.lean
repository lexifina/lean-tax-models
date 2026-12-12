import LtGlobal.Consumption
import TaxKernel.Global2
import TaxKernel.Global2.Basket
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# LT 2026: PVM (5111) and excise (5121) (builder 2, y2026 S3)

* PVM įstatymas 19 str. as from 1. 1. 2026 (TEDB VAT LT 1501, situation 26.6.2026 vs 4.6.2025; secondary, B): hotels and
  domestic passenger transport 9 % -> 12 %; books 9 % -> 5 %; 21 % and 5 % (medicines, newspapers) unchanged. No good of
  the model stays at 9 %, so the reduced rate of this model is 12 %. Threshold 45 000 EUR not shown changed (B).
* Akcizų įstatymas, TEDB LT situation 1.7.2026 (secondary, B; the date inside 2026 not read: the 1.7.2026 value is used for the whole year, as the 2025 model used 1.7.2025): cigarettes 100,5 EUR / 1 000 + 25 %,
  minimum 162,4 EUR; beer 12,74 EUR per hl and % vol; still wine 296 EUR / hl; ethyl alcohol 3 130 EUR / hl pure alcohol;
  unleaded petrol 562 EUR / 1 000 l (466 + CO2 96); gas oil propellant 553,6 EUR (500 + CO2 53,6); heating gas oil 113,6
  unchanged.
-/

namespace LtGlobal.Y2026.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { LtGlobal.Consumption.vat with
    reduced := 1200
    classOf := fun gd => match gd with
      | .health | .education | .financial | .insurance | .rent => .exempt
      | .hotels | .transport => .reduced
      | .books | .medicines | .newspapers => .superReduced
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "PVM įstatymas (IX-751) 19 str. as from 1. 1. 2026: 21 %, 12 % (hotels, passenger transport), 5 % (books, medicines, newspapers); 71 str. 2 d. (45 000 eurų) (TEDB VAT LT 2026, B)"

/-- Declared charging and on-demand ride-sharing are outside regular-route passenger transport. -/
def transportStandard (gd : Good) (sub : String) : Good :=
  if gd == .transport && ["evCharging", "rideSharing"].contains sub then .other else gd

def vatBasket (g : CanonGlobal) : List Spend :=
  (consumptionX g).map fun (sp, x) => { sp with good := transportStandard sp.good x.sub }

def vatSupplies (g : CanonGlobal) (field : String) (xs : List Supply) : List Supply :=
  let co := match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Lean.Json.null
  let js := (arrField co field).toList
  xs.zipIdx.map fun (sp, i) =>
    { sp with good := transportStandard sp.good (TaxKernel.K.«sub».str (js.getD i Lean.Json.null)) }

def vatCompany (g : CanonGlobal) : Company :=
  { g.company with sales := vatSupplies g "sales" g.company.sales,
                   inputs := vatSupplies g "inputs" g.company.inputs }

def transportNote : String := "; VMI Mokesčių įstatymo pakeitimai nuo 2026-01-01, held official PDF pages 78-80, read 2026-11-26: 12% only passenger/baggage regular routes; declared evCharging and on-demand rideSharing use standard 21%. Generic transport regular-route eligibility assumed: carried forward, 2026 unverified. The 2025 generic transport mapping remains a known comparison limitation; no saving is established by those outputs. Domestic taxable place and business credit/registration eligibility are assumed input facts."

def tedb : String := "TEDB LT situation 1.7.2026 (secondary, B; the date inside 2026 not read: the 1.7.2026 value is used for the whole year, as the 2025 model used 1.7.2025)"

def excise : Excise :=
  { rates := LtGlobal.Consumption.excise.rates.map fun r => match r.good with
      | .cigarettes => { r with perUnitNum := 201, perUnitDen := 2000, minNum := 203, minDen := 1250, statute := "Akcizų įstatymas: 100.5 EUR per 1 000 cigarettes + 25.0 %, minimum 162.4 EUR; " ++ tedb }
      | .beer => { r with perUnitNum := 1274, perUnitDen := 100, statute := "Akcizų įstatymas: beer 12.74 EUR per hl and % vol; " ++ tedb }
      | .wine => { r with perUnitNum := 74, perUnitDen := 25, statute := "Akcizų įstatymas: still wine 296 EUR per hl; " ++ tedb }
      | .spirits => { r with perUnitNum := 313, perUnitDen := 10, statute := "Akcizų įstatymas: ethyl alcohol 3 130 EUR per hl of pure alcohol; " ++ tedb }
      | .petrol => { r with perUnitNum := 562, perUnitDen := 1000, statute := "Akcizų įstatymas: unleaded petrol 562 EUR per 1 000 l (466 + CO2 96); " ++ tedb }
      | .diesel => { r with perUnitNum := 692, perUnitDen := 1250, statute := "Akcizų įstatymas: gas oil used as propellant 553.6 EUR per 1 000 l (500 + CO2 53.6); " ++ tedb }
      | _ => { r with statute := r.statute ++ "; 2026: unchanged, " ++ tedb } }

-- provenance: property (well-formedness of the parameter record)
theorem excise_valid : TaxKernel.Global.Excise.wf excise = true := by decide

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5111 Pridėtinės vertės mokestis", covers := [.vat, .excise],
     run := fun args g prev =>
       (if g.consumption.isEmpty then [] else [vat.basketCharge (vatBasket g) (vatStatute ++ transportNote)])
       ++ (if g.entity == .company && !g.company.sales.isEmpty then [vat.businessCharge (vatCompany g) (vatStatute ++ transportNote)] else [])
       ++ LtGlobal.Consumption.exciseCharges excise g.consumption }]

-- every changed value, and the 2025 definitions on the same cases (year boundary)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .hotels, amount := 11200 } == 1200
#guard LtGlobal.Consumption.vat.embedded { good := .hotels, amount := 10900 } == 900
#guard vat.embedded { good := .books, amount := 10500 } == 500
#guard LtGlobal.Consumption.vat.embedded { good := .books, amount := 10900 } == 900
#guard vat.embedded { good := .clothing, amount := 12100 } == 2100
#guard excise.duty { good := .cigarettes, amount := 5000, quantity := 1000000 } == 1350
#guard (LtGlobal.Consumption.exciseCharges excise [{ good := .cigarettes, amount := 10, quantity := 15000 }]).map (·.due) == [4]
#guard LtGlobal.Consumption.excise.duty { good := .cigarettes, amount := 5000, quantity := 1000000 } == 1342
#guard excise.duty { good := .beer, amount := 300, quantity := 100000, abvBp := 500 } == 63
#guard excise.duty { good := .wine, amount := 800, quantity := 100000, abvBp := 1200 } == 296
#guard excise.duty { good := .spirits, amount := 2000, quantity := 100000, abvBp := 4000 } == 1252
#guard excise.duty { good := .petrol, amount := 1700, quantity := 1000000 } == 562
#guard excise.duty { good := .diesel, amount := 1600, quantity := 1000000 } == 553
#guard excise.duty { good := .heatingOil, amount := 1000, quantity := 1000000 } == 113

end LtGlobal.Y2026.Consumption
