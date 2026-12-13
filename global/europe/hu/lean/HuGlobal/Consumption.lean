import HuGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
import HuGlobal.ChargeIds

/-!
# HU 2025: Általános forgalmi adó (5111) and published excise rates (5121)

Source: 2007. évi CXXVII. törvény az általános forgalmi adóról, net.jogtar.hu (Wolters Kluwer, private publisher of the consolidated text; njt.hu reset the connection), `hu/law/afa.html`; sha256 in `law/SHA256SUMS`.
* 82. § (1): "Az adó mértéke az adó alapjának 27 százaléka"
* (2) "A 3. számú mellékletben felsorolt termékek, szolgáltatások esetében ... 5 százaléka"
* (3) "A 3/A. számú mellékletben ... 18 százaléka"

## FT review (2026-11-21, second pass): daily newspapers and commercial accommodation (ftd_ec_tedb_vat_2025 dev failures)
Same text (`hu/law/afa.txt`, net.jogtar.hu, with its amendment notes in `afa.html`):
* **82. § (4)**: "A 3/B. számú mellékletben felsorolt termékek esetében az adó mértéke az adó alapjának 0 százaléka."
  **3/B. számú melléklet 1.**: "Napilap (hetenként legalább négyszer megjelenő kiadvány)" (vtsz. 4902-ből); inserted
  by 2023. évi LIX. törvény 68. §, 3. melléklet, in force from 2024-01-01 (the transitional rule: "a 3/B. számú
  mellékletben foglalt táblázat 1. pontját ... 2024. január 1-jére vagy azt követő időpontra esik"). The household's
  `newspapers` is read as daily newspapers; periodicals ("Folyóirat, más újság", 3. melléklet I. 16.) stay 5 %.
  Items 2-3 of 3/B (prescription-only medicines) were inserted by 2026. évi XL. törvény from 2026-09-01: not 2025.
* **82. § (2)** with **3. melléklet II. rész 5.**: "Kereskedelmi szálláshely-szolgáltatás" at 5 % (established by
  2018. évi XLI. törvény 88. §, 10. melléklet); the model had accommodation at 18 % (3/A., whose II. 1. is repealed).


## 5121 Excise duties (alcohol, tobacco, motor and heating fuel) (gap pass, grade B)
Source: European Commission, Taxes in Europe Database (TEDB), HU excise records for the situation on 1 July 2025 (tobacco 4088, alcohol 4085; data supplied by the member state; REST service of the TEDB web application, read 2026-11-21, held as `hu/law/tedb_*.json`).
* TEDB HU manufactured tobacco (1.7.2025): 32300 HUF per 1 000 cigarettes + 24.0 % of the retail selling price, at least 45200 HUF per 1 000
* TEDB HU beer (1.7.2025): 1870 HUF per hl and % vol (= per litre of pure alcohol)
* TEDB HU still wine (1.7.2025): 0 HUF per hl of product
* TEDB HU ethyl alcohol (1.7.2025): 589040 HUF per hl of pure alcohol
-/

namespace HuGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { name := "Általános forgalmi adó", standard := 2700, reduced := 1800, superReduced := 500, threshold := 0,
    classOf := fun gd => match gd with
      | .medicines | .books | .restaurants | .hotels => .superReduced
      | .newspapers => .zero
      | .health | .education | .financial | .insurance | .rent => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "2007. évi CXXVII. törvény 82. § (1) 27 %, (2) 5 % (3. melléklet, II. 5. szálláshely), (3) 18 % (3/A. melléklet), (4) 0 % (3/B. melléklet 1. napilap, from 2024-01-01); 85.-86. § (mentes)"

/-- Valid continuing-business domestic election; `vatSmallEnterprise` establishes
status, and the prior/current qualifying turnover inputs establish its limit.
2025: Decree 5/2025 (I.25.) §§ 1-4, 18 million forints.
2026: Áfa tv. 188. § (1)-(2), as amended by 2025. évi LXXXIV. tv. 14. §
from 2026-01-01; NAV 2025-12-11: "sem a 2025. naptári évben ténylegesen,
sem a 2026. naptári évben észszerűen várhatóan, illetve ténylegesen nem haladja
meg a 20 millió forintot".
https://nav.gov.hu/ado/afa/Emelkedik_az_alanyi_adomentesseg_ertekhatara
Áfa tv. 191. § (2): the supply crossing the limit is itself taxable.
New businesses, mixed crossing sequences and special supplies remain unpriced. -/
def smallActive (g : CanonGlobal) : Bool :=
  g.entity == .company && TaxKernel.K.«vatSmallEnterprise».bool (g.raw.getObjValD TaxKernel.K.«company».name) false
def smallPrior (g : CanonGlobal) : Int := TaxKernel.K.«vatPreviousYearTurnover».int (g.raw.getObjValD TaxKernel.K.«company».name) (-1)
def smallLimit (g : CanonGlobal) : Int :=
  if g.year == 2025 then 18000000 else if g.year == 2026 then 20000000 else -1
def smallReady (g : CanonGlobal) : Bool :=
  smallLimit g > 0 && !TaxKernel.K.«vatExemptionWaived».bool (g.raw.getObjValD TaxKernel.K.«company».name) false
  && smallPrior g >= 0 && smallPrior g <= smallLimit g
  && g.company.turnover >= 0 && g.company.turnover <= smallLimit g
  && (g.company.sales ++ g.company.inputs).all (fun s => s.good == .other && !s.exported && decide (s.net >= 0))
def businessChargesFor (v : Vat) (st : String) (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.sales.isEmpty then [] else
  if !smallActive g then [v.businessCharge g.company st] else
  if !smallReady g then
    -- Áfa tv. 188. § (1)-(2), 191. § (2): "amelynek ellenértékével meghaladja"
    -- the limit is taxable; with one complete supply its position is known.
    if smallLimit g > 0 &&
      (smallPrior g > smallLimit g || TaxKernel.K.«vatExemptionWaived».bool (g.raw.getObjValD TaxKernel.K.«company».name) false ||
       (g.company.turnover > smallLimit g && g.company.sales.length == 1 &&
        isum (g.company.sales.map (·.net)) == g.company.turnover)) &&
      (g.company.sales ++ g.company.inputs).all (fun s => s.good == .other && !s.exported && decide (s.net >= 0))
    then [v.businessCharge g.company st] else []
  else
  [charge .vat v.name (isum (g.company.sales.map (·.net))) id (fun _ => 0)
    (eventTag := some .supplies) (bearer := .consumer)
    (statute := "Áfa tv. 188. § (1)-(2), 191. § (2); 2025 Decree 5/2025 (I.25.) §§ 1-4: 18m; 2026 Act LXXXIV/2025 § 14: 20m; valid domestic election, prior/current turnover within limit, no input deduction")]
def businessCharges (g : CanonGlobal) : List Charge := businessChargesFor vat vatStatute g

def excise : Excise :=
  { rates := [
      { good := .petrol, name := "Excise duty on petrol", perUnitNum := 1588, perUnitDen := 10, statute := "Jöt. 110. § (1) a) aa), (4)-(5); NAV 2025 I-IV: 158 800 Ft/ezer liter benzin" }, -- Jöt. 110. §; NAV 2025: "158 800 Ft/ezer liter benzin"
      { good := .cigarettes, name := "Excise duty on cigarettes", chargeId := some HuGlobal.ChargeIds.ExciseDutyOnCigarettes, perUnitNum := 323, perUnitDen := 10, adValoremBp := 2400, minNum := 226, minDen := 5, statute := "TEDB HU manufactured tobacco (1.7.2025): 32300 HUF per 1 000 cigarettes + 24.0 % of the retail selling price, at least 45200 HUF per 1 000" },
      { good := .beer, name := "Excise duty on beer", perUnitNum := 1870, onPureAlcohol := true, statute := "TEDB HU beer (1.7.2025): 1870 HUF per hl and % vol (= per litre of pure alcohol)" },
      { good := .wine, name := "Excise duty on still wine", statute := "TEDB HU still wine (1.7.2025): 0 HUF per hl of product" },
      { good := .spirits, name := "Excise duty on ethyl alcohol", perUnitNum := 29452, perUnitDen := 5, onPureAlcohol := true, statute := "TEDB HU ethyl alcohol (1.7.2025): 589040 HUF per hl of pure alcohol" }] }

-- provenance: property (well-formedness of the parameter record)
theorem excise_valid : TaxKernel.Global.Excise.wf excise = true := by decide

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5111 Általános forgalmi adó", covers := [.vat, .excise],
     run := fun args g prev =>
       (if g.consumption.isEmpty then [] else [vat.basketCharge g.consumption vatStatute])
       ++ businessCharges g
       ++ excise.charges g.consumption }]

def absent : List Absent :=
  []

def notes : List String := ["HU 5111: consolidated text (jogtar), current", "HU 5121: petrol follows the NAV 2025 published rate under Jöt. 110. §; alcohol and cigarettes follow TEDB 1.7.2025; diesel and heating oil are not modelled"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if smallActive g && !smallReady g then
    ["5111 grade C: valid2025 domestic small-enterprise status requires separate nonnegative prior/current qualifying turnover<=18000000 and ordinary domestic supplies; crossing dates/new businesses/special supplies unresolved"] else []) ++
  (if g.consumption.any (fun s => s.good == .food) then ["food at 27 %; milk, eggs, pork, poultry and other 3. melléklet foods are 5 %"] else [])
  ++ (if g.entity == .company && !smallActive g then ["alanyi adómentesség (small-business exemption, 188. §) not read: no threshold applied"] else [])
  ++ (if g.consumption.any (fun s => s.good == .newspapers) then ["newspapers read as daily newspapers (0 %, 3/B. 1.); periodicals 5 % (3. melléklet I. 16.) not distinguished"] else [])
  ++ (if g.consumption.any (fun s => s.good == .diesel || s.good == .heatingOil) then ["5121 HU diesel/heating-oil excise not modelled: Jöt. 110. §"] else [])
  ++ (if g.consumption.any (fun s => s.good == .electricity || s.good == .gas || s.good == .tobaccoOther) then ["5121 HU: excise on electricity, natural gas and tobacco other than cigarettes not modelled (gap pass)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 12700 } == 2700
#guard vat.embedded { good := .medicines, amount := 10500 } == 500
#guard vat.embedded { good := .hotels, amount := 10500 } == 500
#guard vat.embedded { good := .newspapers, amount := 10500 } == 0
#guard vat.embedded { good := .restaurants, amount := 10500 } == 500
#guard vat.embedded { good := .transport, amount := 12700 } == 2700
#guard excise.duty { good := .petrol, amount := 281850, quantity := 1000000 } == 158800 -- NAV 2025 I-IV: "158 800 Ft/ezer liter benzin"
#guard excise.duty { good := .cigarettes, amount := 5000, quantity := 1000000 } == 45200
#guard excise.duty { good := .beer, amount := 300, quantity := 100000, abvBp := 500 } == 9350
#guard excise.duty { good := .wine, amount := 800, quantity := 100000, abvBp := 1200 } == 0
#guard excise.duty { good := .spirits, amount := 2000, quantity := 100000, abvBp := 4000 } == 235616

end HuGlobal.Consumption

-- B7 statute tests: begin (forint, 2026 company lines; expected values by arithmetic from the anchored Áfa tv. 188. § limit (HuGlobal/Anchors.lean); not the model's output)
section B7Small
private def b7g (s : String) : TaxKernel.Global.CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match TaxKernel.Global.parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
/- Áfa tv. 188. § (2) (2026, Act LXXXIV/2025 § 14): alanyi adómentesség up to 20 000 000 Ft of annual supplies (prior and
   current year); 191. § (2): a supply whose consideration exceeds the limit is taxable. Elected exemption, prior year
   15 000 000: supplies of 20 000 000 -> exempt (0); one supply of 20 000 001 -> taxable at the 27 % standard rate
   (Áfa tv. 82. § (1)): 27 % x 20 000 001 = 5 400 000,27 -> 5 400 000. -/
-- provenance: statute (Áfa tv. 188. § (1)-(2), 191. § (2), via anchor anchor_HuGlobal_Consumption_smallLimit_a21)
#guard (HuGlobal.Consumption.businessChargesFor HuGlobal.Consumption.vat HuGlobal.Consumption.vatStatute (b7g "{\"id\":\"h\",\"year\":2026,\"entity\":\"company\",\"company\":{\"turnover\":20000000,\"vatSmallEnterprise\":true,\"vatPreviousYearTurnover\":15000000,\"sales\":[{\"good\":\"other\",\"net\":20000000}]}}")).map (·.due) == [0]
#guard (HuGlobal.Consumption.businessChargesFor HuGlobal.Consumption.vat HuGlobal.Consumption.vatStatute (b7g "{\"id\":\"h\",\"year\":2026,\"entity\":\"company\",\"company\":{\"turnover\":20000001,\"vatSmallEnterprise\":true,\"vatPreviousYearTurnover\":15000000,\"sales\":[{\"good\":\"other\",\"net\":20000001}]}}")).map (·.due) == [5400000]
end B7Small
-- B7 statute tests: end
