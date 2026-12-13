import GeGlobal.Consumption
import TaxKernel.Global2
import TaxKernel.WellFormed

/-!
# Georgia 2026: 5111 დღგ (VAT)

Source: `y2026/research/ge.json` (georgia-law, Tax Code matsne 1043717, versions in force 2025-07-01 and 2026-11-22):
arts. 165, 166, 177 identical; art. 171 changed only in თ) (privatisation of state property, not in the model's
classes): VAT unchanged.
Excise (builder 6, reviewer M2 ge 6; georgia-law HEAD 04466700, Tax Code code/2010/3591): **art. 188(1)** HS 2402 20 cigarettes
1.9 -> **2.75 ლარი per 20** and **art. 188(11) ა)** 30 % -> **20 %** of the retail price from **2 March 2026** (Law №1296 of
17.12.2025, art. 2); the new 188(11) ა¹) row (1.3 ლარი + 15 % for domestic producers up to 35 million packs) is not applied.
Petrol 500 / diesel 400 ლარი per tonne and art. 188¹ (beer, spirits) unchanged. The family is dated: 1.1-1.3.2026 the
2025 rates, from 2.3.2026 the new cigarette rates.
-/

namespace GeGlobal.Y2026
open TaxKernel TaxKernel.Global R5Common GeGlobal

def consumption26 : Family :=
  { name := "5111 დღგ, 5121 აქციზი", covers := [.vat, .excise],
    run := fun _ g _ =>
      (if g.consumption.isEmpty then [] else
        [dgg.basketCharge g.consumption "Tax Code art. 166 (18 %), art. 15(2)(თ), art. 170(1)(ა),(ბ),(ე),(ვ), art. 171(1)(ა),(ვ),(ლ),(ღ), art. 173(ბ); 2026: unchanged (matsne 28/10/2026)"])
      ++ (if g.entity == .company && !g.company.sales.isEmpty then
            [GeGlobal.dggBusinessCharge g "Tax Code art. 165(1) (100 000 ლარი), art. 166, art. 177; 2026: unchanged"] else []) }


def ev26 : String := "; 2026: unchanged (georgia-law code/2010/3591, reviewer M2, A)"

/-- the 2025 excise rows with their 2026 evidence (cigarettes to 1.3.2026) -/
def aqcizi26a : Excise :=
  { rates := aqcizi.rates.map fun r => { r with statute := r.statute ++ (if r.good == .cigarettes then "; 2026: in force to 1.3.2026 (Law №1296 art. 2)" else ev26) } }

-- provenance: property (well-formedness of the parameter record)
theorem aqcizi26a_valid : TaxKernel.Global.Excise.wf aqcizi26a = true := by decide

/-- from 2.3.2026: art. 188(1) HS 2402 20 2.75 ლარი per 20, art. 188(11) ა) 20 % of the retail price (Law №1296) -/
def aqcizi26b : Excise :=
  { rates := aqcizi.rates.map fun r => if r.good == .cigarettes then
      { r with perUnitNum := 275, perUnitDen := 2000, adValoremBp := 2000,
               statute := "Tax Code art. 188(1) HS 2402 20 (2.75 ლარი per 20) + art. 188(11) ა) (20 % of the retail price), Law №1296 of 17.12.2025, from 2.3.2026" }
    else { r with statute := r.statute ++ ev26 } }

-- provenance: property (well-formedness of the parameter record)
theorem aqcizi26b_valid : TaxKernel.Global.Excise.wf aqcizi26b = true := by decide

def fuel26 : List ExciseRule := fuel.map fun r => { r with statute := r.statute ++ ev26 }

def excise26 (e : Excise) : Family :=
  { consumption26 with run := fun a g p => consumption26.run a g p ++ GeGlobal.aqciziChargesFor e g ev26 ++ GeGlobal.wineAndFermentedCharges ev26 g ++ GeGlobal.cigarCharges ev26 g ++ GeGlobal.massExciseCharges fuel26 g }

def consumptionDated : Family :=
  Family.dated "5111 დღგ, 5121 აქციზი" [.vat, .excise] (versions [((TaxKernel.Global.CalDay.ymd 2026 1 1), excise26 aqcizi26a), ((TaxKernel.Global.CalDay.ymd 2026 3 2), excise26 aqcizi26b)])

def consumptionFamilies : List Family := [consumptionDated]

def exciseNote (g : CanonGlobal) : List String :=
  consumptionUnsupported g
  ++ (if g.consumption.any (fun s => s.good == .cigarettes) then ["5121 აქციზი on cigarettes from 2.3.2026: the 1.3 ლარი + 15 % rate of domestic producers up to 35 million packs (art. 188(11) ა¹)) not applied"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dgg.embedded { good := .clothing, amount := 118 } == 18
#guard dgg.embedded { good := .health, amount := 118 } == 0
#guard dgg.embedded { good := .education, amount := 118 } == 0
#guard dgg.embedded { good := .medicines, amount := 118 } == 0
#guard dgg.embedded { good := .insurance, amount := 118 } == 0
-- 400 cigarettes for 100 ლარი: from 2.3.2026 20 x 2.75 + 20 % = 75; to 1.3.2026 and in 2025 20 x 1.9 + 30 % = 68
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard aqcizi26b.duty { good := .cigarettes, amount := 100, quantity := 400000 } == 75
#guard aqcizi26a.duty { good := .cigarettes, amount := 100, quantity := 400000 } == 68
#guard aqcizi.duty { good := .cigarettes, amount := 100, quantity := 400000 } == 68
-- beer and spirits unchanged in both versions
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard aqcizi26b.duty { good := .spirits, amount := 60, quantity := 2000, abvBp := 4000 } == 18
#guard aqcizi26b.duty { good := .beer, amount := 30, quantity := 10000, abvBp := 500 } == 6
#guard (fuel26.getD 2 default).dutyOn { good := .heatingOil, amount := 3000, quantity := 1190000 } { massG := 1000000 } == 400
#guard (fuel26.getD 3 default).dutyOn { good := .tobaccoOther, amount := 200, quantity := 0 } { massG := 1000 } == 30

-- provenance: statute (Tax Code art. 188(1) HS 2402 20 2.75 GEL per 20 + art. 188(1¹)(ა) 20 %, Law 1296 of 17.12.2025 from 2.3.2026; floor(123000*275/2000000)=16, floor(2000*12345/10000)=2469; 2485)
#guard (aqcizi26b.rates.getD 2 default).duty { good := .cigarettes, amount := 12345, quantity := 123000 } == 2485

end GeGlobal.Y2026
