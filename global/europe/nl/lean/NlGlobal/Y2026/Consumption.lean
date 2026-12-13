import NlGlobal.Consumption
import TaxKernel.WellFormed

/-!
# NL 2026: accijns (5121) (builder 5, errata H3 nl 2)

Source: Wet op de accijns (BWBR0005251) art. 27 lid 1, versions in force 1.1.2025, 1.1.2026 and 20.6.2026
(wetten.overheid.nl; research `y2026/research/nl.json` entry 2): from 1.1.2026 (Belastingplan 2026, Stb. 2025, 444, with
Stcrt. 2025, 40375) ongelode lichte olie 844,69 EUR per 1000 L (2025: 789,10) and gasolie 552,29 EUR per 1000 L (2025:
516,25; the model applies the gas-oil rate to heating oil as in 2025). Beer, still wine, ethyl alcohol and cigarettes:
the same rates in every 2026 version. Electricity, natural gas and tobacco other than cigarettes stay not modelled.
-/

namespace NlGlobal.Y2026.Consumption
open TaxKernel TaxKernel.Global

def excise26 : Excise :=
  { rates := NlGlobal.Consumption.excise.rates.map fun r =>
      if r.good == .petrol then
        { r with perUnitNum := 84469, perUnitDen := 100000,
                 statute := "Wet op de accijns art. 27 lid 1 onderdeel a as in force from 1.1.2026 (Belastingplan 2026, Stb. 2025, 444; Stcrt. 2025, 40375): unleaded petrol 844,69 EUR per 1000 L" }
      else if r.good == .diesel || r.good == .heatingOil then
        { r with perUnitNum := 55229, perUnitDen := 100000,
                 statute := "Wet op de accijns art. 27 lid 1 onderdeel b as in force from 1.1.2026 (Belastingplan 2026, Stb. 2025, 444; Stcrt. 2025, 40375): gas oil 552,29 EUR per 1000 L" }
      else { r with statute := r.statute ++ "; 2026: Wet op de accijns, versions in force 1.1.2026 and 20.6.2026: rate unchanged (errata H3 nl 2)" } }

-- provenance: property (well-formedness of the parameter record)
theorem excise26_valid : TaxKernel.Global.Excise.wf excise26 = true := by decide

/-- Art35(1)b/35(2),2026: same sourced combined calculation as2025.
Other excise rates and charges remain those in excise26. -/
def excise26Charges (xs : List Spend) : List Charge :=
  xs.flatMap fun s =>
    if s.good == .cigarettes then [NlGlobal.Consumption.cigaretteCharge 2026 s]
    else NlGlobal.Consumption.wineRateCharges 2026 excise26 [s]

def unsupported26 (g : CanonGlobal) : List String :=
  NlGlobal.Consumption.smallWarnings g ++
  (if g.consumption.any (fun s => s.good == .electricity || s.good == .gas || s.good == .tobaccoOther) then
    ["5121 NL: excise on electricity, natural gas and tobacco other than cigarettes not modelled (grade C)"] else [])

-- 100 000 L: petrol 84 469 in 2026 (78 910 in 2025); gas oil and heating oil 55 229 (51 625)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard excise26.duty { good := .petrol, amount := 170000, quantity := 100000000 } == 84469
#guard NlGlobal.Consumption.excise.duty { good := .petrol, amount := 170000, quantity := 100000000 } == 78910
#guard excise26.duty { good := .diesel, amount := 160000, quantity := 100000000 } == 55229
#guard NlGlobal.Consumption.excise.duty { good := .diesel, amount := 160000, quantity := 100000000 } == 51625
#guard excise26.duty { good := .heatingOil, amount := 100000, quantity := 100000000 } == 55229
-- unchanged: cigarettes, beer, wine, ethyl alcohol give the 2025 duty
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard excise26.duty { good := .cigarettes, amount := 5000, quantity := 1000000 } == 612
#guard excise26.duty { good := .beer, amount := 300, quantity := 100000, abvBp := 500 } == 40
#guard excise26.duty { good := .wine, amount := 800, quantity := 100000, abvBp := 1200 } == 95
#guard excise26.duty { good := .spirits, amount := 2000, quantity := 100000, abvBp := 4000 } == 730

end NlGlobal.Y2026.Consumption

-- B9 statute tests: begin (accijns 2026 at large quantities, wrong-number detection)
/- B9: the existing 2026 guards use 100 litres and 1 000 cigarettes, so the cents of each rate round away. Wet op de accijns
as in force in 2026 (law/accijns_art007/010/013/035_gl_b9_20261212.md): art. 7 beer € 8,12 per hl and % vol; art. 10 b wine
above 8,5 % vol € 95,69 per hl; art. 13 € 18,27 per hl and % vol; art. 35 cigarettes 5 % of the retail price plus € 362,12
per 1 000, at least € 390,42. On 1 000 000 litres (10 000 hl) and 1 000 000 cigarettes, through the 2026 charges:
cigarettes at € 987 654 -> 362 120 + 49 382,70 -> 411 502; at € 500 000 -> 362 120 + 25 000 = 387 120 < minimum 390 420;
beer 5 % -> 10 000 x 5 x 8,12 = 406 000; wine 12 % -> 10 000 x 95,69 = 956 900; ethyl alcohol 40 % -> 10 000 x 40 x 18,27 =
7 308 000 (euros, rounded down). -/
-- provenance: statute (Wet op de accijns arts. 7, 10, 13, 35, law/accijns_art007_gl_b9_20261212.md and art010 / art013 / art035)
#guard (NlGlobal.Y2026.Consumption.excise26Charges [{ good := .cigarettes, amount := 987654, quantity := 1000000000 },
    { good := .cigarettes, amount := 500000, quantity := 1000000000 }, { good := .beer, amount := 1, quantity := 1000000000, abvBp := 500 },
    { good := .wine, amount := 1, quantity := 1000000000, abvBp := 1200 }, { good := .spirits, amount := 1, quantity := 1000000000, abvBp := 4000 }]).map (·.due)
  == [411502, 390420, 406000, 956900, 7308000]
-- B9 statute tests: end
