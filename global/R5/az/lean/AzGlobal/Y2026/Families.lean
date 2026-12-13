import AzGlobal.Model
import AzGlobal.Y2026.Pit
import TaxKernel.WellFormed

/-!
# Azerbaijan 2026: VAT and excise (5111, 5121), road tax on motor fuel (5200), employer contributions (2200), routed
capital income (1100)

Builder 6 (errata reviewer M2 az 0, 2, 5, 6, 7). Texts as in force in 2026 in azerbaijan-law (HEAD 7a8578b47; e-qanun
editions to 2026-08-27): Law 297-VIIQD of 9.12.2025 (`qanun/2025/297-VIIQD`), in force 1.1.2026 (art. 19.6).
* **Tax Code art. 190.3** (297-VIIQD): 190.3.1-190.3.3 spirits 4,8 -> **5,0** manat per litre; 190.3.7-190.3.8 cigars,
  cigarillos and cigarettes 45,5 -> **55,0** manat per 1 000; wine 0,2, beer 0,4 unchanged. **art. 173.1** VAT 18 % and
  **155.1** threshold 200 000 unchanged; new **155.1-1** counts POS-card retail turnover at 0,5 for the threshold (no
  such input: noted).
* **art. 211.1.2** road tax on domestic and imported motor fuel 0,02 -> **0,07** manat per litre.
* **Law 250-IQ art. 14.4** as restated by 297-VIIQD (`qanun/1997/250-IQ/madde-14.md`): non-oil, non-state employer
  "200 manatadək | 22 faiz", "44 manat + 200 manatdan 8000 manatadək olan hissənin 15 faizi", above 8 000
  "1214 manat + 8000 manatdan çox olan hissənin 11 faizi" (2025: 15 % on all above 200); 14.3.1 (22 %) and Law 765-VQ
  9.0.1 (0,5 %) unchanged. **Law 725-IQ art. 15-10.1.2-1** (new): in the non-oil private sector the medical 2 % band ends
  at 2 500 manat a month (8 000 before), 0,5 % above, employer and employee (the employee side is in `Y2026/Pit.lean`).
  Annual wages are read as twelve equal months, as in 2025.
* **art. 124.1** second paragraph (new): rent from letting dwellings of individuals to individuals withheld at 10 % (was
  14 % under 101.2): in the 2026 PIT line (`Y2026/Pit.lean`); the routed capital family prices detail items on that line.
-/

namespace AzGlobal.Y2026.Consumption
open TaxKernel TaxKernel.Global R5Common

def ev26 : String := "; 2026: unchanged (azerbaijan-law mecelle/2000/46948 as in force in 2026; reviewer M2, A)"

def aksiz26 : Excise :=
  { rates := [
      perUnit .spirits "Aksiz" 50 10 "Tax Code art. 190.3.1-190.3.3 as amended by Law 297-VIIQD (5,0 manat per litre from 1.1.2026)",
      perUnit .wine "Aksiz" 2 10 "Tax Code art. 190.3.5 (0,2 manat per litre); 2026: unchanged",
      perUnit .beer "Aksiz" 4 10 "Tax Code art. 190.3.6 (0,4 manat per litre); 2026: unchanged",
      perUnit .cigarettes "Aksiz" 550 10000 "Tax Code art. 190.3.8 as amended by Law 297-VIIQD (55,0 manat per 1 000 from 1.1.2026)"] }

-- provenance: property (well-formedness of the parameter record)
theorem aksiz26_valid : TaxKernel.Global.Excise.wf aksiz26 = true := by decide

def consumption26 : Family :=
  { name := "5111 ƏDV, 5121 aksiz", covers := [.vat, .excise],
    run := fun _ g _ =>
      (if g.consumption.isEmpty then [] else
        [AzGlobal.edv.basketCharge g.consumption ("Tax Code art. 173.1 (18 %), art. 164.1.2, 164.1.8" ++ ev26)])
      ++ (if g.entity == .company && !g.company.sales.isEmpty then
            [AzGlobal.edv.businessCharge g.company ("Tax Code art. 155.1 (200 000 manat), art. 173.1, art. 175.4 (pro rata)" ++ ev26)] else [])
      ++ aksiz26.charges g.consumption }

def families26 : List Family := [consumption26]

def unsupported26 (g : CanonGlobal) : List String :=
  AzGlobal.consumptionUnsupported g
  ++ (if g.entity == .company && !g.company.sales.isEmpty then
        ["ƏDV registration: POS-card retail turnover counts at 0,5 from 2026 (art. 155.1-1, Law 297-VIIQD); no such input: all turnover counted in full"] else [])

-- 10 litres of spirits: 50 manat in 2026, 48 in 2025; 2 000 cigarettes 110 (91); beer and wine unchanged
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard aksiz26.duty { good := .spirits, amount := 0, quantity := 10000 } == 50
#guard AzGlobal.aksiz.duty { good := .spirits, amount := 0, quantity := 10000 } == 48
#guard aksiz26.duty { good := .cigarettes, amount := 0, quantity := 2000000 } == 110
#guard AzGlobal.aksiz.duty { good := .cigarettes, amount := 0, quantity := 2000000 } == 91
#guard aksiz26.duty { good := .beer, amount := 0, quantity := 10000 } == AzGlobal.aksiz.duty { good := .beer, amount := 0, quantity := 10000 }

end AzGlobal.Y2026.Consumption

namespace AzGlobal.Y2026.Vehicles
open TaxKernel TaxKernel.Global R5Common

def yolVergisi26 : Excise :=
  { rates := [
      perUnit .petrol "Yol vergisi (road tax on motor fuel)" 7 100 "Tax Code art. 209, 210, 211.1.2 as amended by Law 297-VIIQD of 09/12/2025: 0,07 manat per litre from 1.1.2026",
      perUnit .diesel "Yol vergisi (road tax on motor fuel)" 7 100 "Tax Code art. 209, 210, 211.1.2 as amended by Law 297-VIIQD of 09/12/2025: 0,07 manat per litre from 1.1.2026"] }

-- provenance: property (well-formedness of the parameter record)
theorem yolVergisi26_valid : TaxKernel.Global.Excise.wf yolVergisi26 = true := by decide

def vehicles26 : Family :=
  { name := "5200 yol vergisi (road tax)", covers := [.excise],
    run := fun _ g _ => yolVergisi26.charges g.consumption }

-- 1 000 litres of petrol: 70 manat in 2026, 20 in 2025; 500 l of diesel 35 (10)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard yolVergisi26.duty { good := .petrol, amount := 1500, quantity := 1000000 } == 70
#guard AzGlobal.yolVergisi.duty { good := .petrol, amount := 1500, quantity := 1000000 } == 20
#guard yolVergisi26.duty { good := .diesel, amount := 600, quantity := 500000 } == 35

end AzGlobal.Y2026.Vehicles

namespace AzGlobal.Y2026.Social
open TaxKernel TaxKernel.Global R5Common

/-- Annual employer social insurance (Law 250-IQ art. 14.4 as restated by 297-VIIQD; 14.3.1 when `flat`). -/
def ssiEmployer26 (flat : Bool) (w : Int) : Int :=
  let w := pos w
  if flat || w ≤ 2400 then divR .down (2200 * w) BP
  else if w ≤ 96000 then 528 + divR .down (1500 * (w - 2400)) BP
  else 14568 + divR .down (1100 * (w - 96000)) BP

/-- Annual employer medical insurance: non-oil private 2 % to 2 500 a month (art. 15-10.1.2-1), else 2 % to 8 000. -/
def medEmployer26 (flat : Bool) (w : Int) : Int :=
  if flat then AzGlobal.medEmployer w else (Schedule.ofList [(0, 200), (30000, 50)]).tax {} (pos w)

def social26 : Family :=
  { name := "2200 employer social contributions", covers := [.sscEmployer],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      (g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).flatMap fun (a, i) =>
        [charge .sscEmployer "Məcburi dövlət sosial sığorta haqqı (sığortaedən)" a.wages pos (ssiEmployer26 (AzGlobal.oilGasOrState g))
           (event := s!"adult {i + 1}") (level := .social) (bearer := .employer)
           (statute := if AzGlobal.oilGasOrState g then "Law 250-IQ art. 14.3.1 (22 %); 2026: unchanged" else "Law 250-IQ art. 14.4 as restated by Law 297-VIIQD (22 % to 200 manat a month, 44 + 15 % to 8 000, 1214 + 11 % above)"),
         charge .sscEmployer "İşsizlikdən sığorta haqqı (sığortaedən)" a.wages pos (fun b => divR .down (50 * b) BP)
           (event := s!"adult {i + 1}") (level := .social) (bearer := .employer) (statute := "Law 765-VQ art. 9.0.1 (0,5 %); 2026: unchanged"),
         charge .sscEmployer "İcbari tibbi sığorta haqqı (sığortalı)" a.wages pos (medEmployer26 (AzGlobal.oilGasOrState g))
           (event := s!"adult {i + 1}") (level := .social) (bearer := .employer)
           (statute := if AzGlobal.oilGasOrState g then "Law 725-IQ art. 15-10.1.2 (2 % to 8000 manat a month, 0,5 % above)" else "Law 725-IQ art. 15-10.1.2-1 (non-oil private sector, from 1.1.2026: 2 % to 2500 manat a month, 0,5 % above)")] }

-- both sides of 8 000 a month (96 000 a year); 2025 15 % above it
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ssiEmployer26 false 96000 == 14568
#guard AzGlobal.ssiEmployer false 96000 == 14568
#guard ssiEmployer26 false 120000 == 17208
#guard AzGlobal.ssiEmployer false 120000 == 18168
#guard ssiEmployer26 false 12000 == AzGlobal.ssiEmployer false 12000
#guard ssiEmployer26 true 120000 == 26400
-- medical: 10 000 a month: 2026 600 + 0.5 % of 90 000 = 1 050; 2025 2 040; at 2 500 a month both 600
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard medEmployer26 false 120000 == 1050
#guard AzGlobal.medEmployer 120000 == 2040
#guard medEmployer26 false 30000 == 600
#guard AzGlobal.medEmployer 30000 == 600
#guard medEmployer26 true 120000 == 2040

end AzGlobal.Y2026.Social

namespace AzGlobal.Y2026.Capital
open TaxKernel TaxKernel.Global R5Common

def pitOf26 (args : List String) (c : HouseholdLine) : Int := jsonIncomeTax (AzGlobal.Y2026.Pit.k26.computeWith args c).toJson

def capital26 : Family := stackedCapital pitOf26 "Income tax on capital income and gains (routed)" "Tax Code art.101-102,122-124 as applied by2026 PIT: art.124.1 held official24Aug2026 edition read26Nov, rent10% only declared privateDwelling/natural-person tenant; other or missing facts retain14%, carried forward, 2026 unverified for scope/market valuation and primary commencement instrument"

end AzGlobal.Y2026.Capital

-- O3b literal pins: begin (hand arithmetic from the statute; not model output)
-- provenance: statute (Tax Code art. 190.3.8, 2025 text gl_vat_excise_2025-07-01.txt sha 9812b7dc: "1000 ədədinə 45,5 manat")
-- 987654321 * 45.5 / 1000 = 44938.27 -> 44938
#guard AzGlobal.aksiz.duty { good := .cigarettes, amount := 0, quantity := 987654321 } == 44938
-- provenance: statute (Tax Code art. 190.3.8 as amended by Law 297-VIIQD: "1000 ədədinə 55,0 manat", from 1.1.2026)
-- 987654321 * 55.0 / 1000 = 54320.98 -> 54320
#guard AzGlobal.Y2026.Consumption.aksiz26.duty { good := .cigarettes, amount := 0, quantity := 987654321 } == 54320
-- provenance: statute (Tax Code art. 190.3.5 "hər litrinə 0,2 manat"; 2025 and 2026 unchanged)
-- 123.457 l * 0.2 = 24.69 -> 24
#guard AzGlobal.aksiz.duty { good := .wine, amount := 0, quantity := 123457 } == 24
#guard AzGlobal.Y2026.Consumption.aksiz26.duty { good := .wine, amount := 0, quantity := 123457 } == 24
-- provenance: statute (Tax Code art. 190.3.6 0,4 manat per litre; 2025 and 2026 unchanged)
-- 123.457 l * 0.4 = 49.38 -> 49
#guard AzGlobal.aksiz.duty { good := .beer, amount := 0, quantity := 123457 } == 49
#guard AzGlobal.Y2026.Consumption.aksiz26.duty { good := .beer, amount := 0, quantity := 123457 } == 49
-- O3b literal pins: end

-- O3C literal pins: begin (hand arithmetic from the statute; not model output)
-- provenance: statute (Law 250-IQ art. 14.4 as restated by Law 297-VIIQD, law/az_gitlaw_250-IQ_m14_20261213.md: "1214 manat + 8000 manatdan çox olan hissənin 11 faizi"; Law 765-VQ art. 9.0.1 "hesablanmış əməyin ödənişi fondunun 0,5 faizi"; Law 725-IQ art. 15-10.1.2-1 "2500 manatadək olan hissəsindən 2 faiz, 2500 manatdan yuxarı olan hissəsindən 0,5 faiz"; 2026)
-- w = 123397/yr, private non-oil: SSI 14568 + 0.11*27397 = 14568 + 3013.67 -> 17581; unemployment 0.005*123397 = 616.985 -> 616;
-- medical 0.02*30000 + 0.005*93397 = 600 + 466.985 = 1066.985 -> 1066 (with 30001 as the band: 600.02 + 466.98 = 1067.00 -> 1067)
#guard (AzGlobal.Y2026.Social.social26.run [] (TaxKernel.Global.CanonGlobal.ofCanon { id := "o3c", year := 2026, adults := [{ wages := 123397 }] }) []).map (·.due) == [17581, 616, 1066]
#guard AzGlobal.Y2026.Social.medEmployer26 false 123397 == 1066
-- provenance: statute (Law 250-IQ art. 14.4, 2025 text: "44 manat + 200 manatdan çox olan hissənin 15 faizi"; 765-VQ 9.0.1 0,5 %; 725-IQ 15-10.1.2 "8000 manatadək ... 2 faiz", above 0,5 %; in force 2025, state/oil-gas medical unchanged 2026)
-- w = 123397: SSI 528 + 0.15*120997 = 528 + 18149.55 -> 18677; unemployment 616; medical 0.02*96000 + 0.005*27397 = 1920 + 136.985 -> 2056
-- (with 96001 as the band: 1920.02 + 136.98 = 2057.00 -> 2057)
#guard (AzGlobal.social.run [] (TaxKernel.Global.CanonGlobal.ofCanon { id := "o3c", year := 2025, adults := [{ wages := 123397 }] }) []).map (·.due) == [18677, 616, 2056]
#guard AzGlobal.medEmployer 123397 == 2056
-- provenance: statute (Tax Code art. 102.5, law/vm46948_eqanun_20261211.txt: "gündüz təhsil alan 23 yaşınadək şagirdlər və tələbələr", "uşaqların 18 yaşa, tələbələrin və şagirdlərin 23 yaşa çatdığı ilin" end; 2026)
-- a full-time student aged 23 qualifies, aged 24 does not; a non-student aged 19 does not
#guard AzGlobal.Y2026.Pit.childQualifies26 { age := 23 } (some (Lean.Json.mkObj [("fullTimeStudent", Lean.Json.bool true)])) == true
#guard AzGlobal.Y2026.Pit.childQualifies26 { age := 24 } (some (Lean.Json.mkObj [("fullTimeStudent", Lean.Json.bool true)])) == false
#guard AzGlobal.Y2026.Pit.childQualifies26 { age := 19 } none == false
-- provenance: statute (Tax Code art. 101.1 "14 faiz" to 2500 manat a month, art. 102.1.6 "illik gəliri 30000 manatadək olduqda, 2400 manat"; 2025 text, public-sector table)
-- w = 29925: 0.14*(29925-2400) = 0.14*27525 = 3853.5 -> 3854 (half up; with 2401: 3853.36 -> 3853)
-- w = 30001 (above 30000, no 2400): 0.14*30001 = 4200.14 -> 4200
#guard AzTax.annualWageTax true AzTax.table2 29925 == 3854
#guard AzTax.annualWageTax true AzTax.table2 30001 == 4200
-- O3C literal pins: end
