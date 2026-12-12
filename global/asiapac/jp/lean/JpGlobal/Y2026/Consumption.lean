import JpGlobal.Consumption
import TaxKernel.WellFormed

/-!
# Japan 2026: 5111 消費税・地方消費税, 5121 揮発油税・地方揮発油税・たばこ税 (国)・酒税

Sources: `y2026/research/jp.json` (e-Gov law API v2, texts as of 2025-07-01 and 2026-07-01).
* **消費税法 29** identical on both dates (7.8 %, 地方消費税 6.24 / 7.8): unchanged.
* **揮発油税**: 租税特別措置法 88の8 (the 48,600 / 5,200 yen special rates) is repealed from 2025-12-31 by 令和7年法律第
  81号, so the base rates apply: 揮発油税法 9 "揮発油一キロリットルにつき二万四千三百円", 地方揮発油税法 4
  "一キロリットルにつき四千四百円".
* **たばこ税法 11, 酒税法 23**: identical on both dates: unchanged.
* Read heldofficiale-Gov2026-03-31/04-01/07-01 texts: localtobacco74-5/468 unchanged1070/6552per1000; diesel144-10 base15000perkl, temporarySupplement12-2-8 32100removedfromApril. Read enacted2017Act4 art7 andSupplement36: beer155000yen/kl fromOctober2026; olderregistrationrules remaincarriedforwardunverified.
* **自動車税・軽自動車税 (5200)** (fifth session, research jp.json entry 5, reviewer C, A): e-Gov 地方税法 2025-07-01 vs
  2026-07-01: the 種別割 rate tables (177の7, 463の15) equal those of the renumbered 154, 448 (from 2026-04-01 simply
  自動車税 / 軽自動車税): same amounts, statutes re-cited (`jpVehicleTaxes26`). 環境性能割 (abolished 2026-04-01) is not modelled.
-/

namespace JpGlobal.Y2026.Consumption
open TaxKernel TaxKernel.Global JpGlobal.Consumption

def excise : Excise :=
  { rates := [
      -- Y2026: 揮発油税法 9 (租税特別措置法 88の8 repealed from 2025-12-31): 24 300円/kl
      { good := .petrol, name := "揮発油税", perUnitNum := 24300, perUnitDen := 1000, statute := "揮発油税法 第9条 (24 300円/kl; 措置法 88の8 repealed from 2025-12-31 by 令和7年法律第81号)" },
      { good := .cigarettes, name := "たばこ税（国）", perUnitNum := 6802, perUnitDen := 1000, statute := "たばこ税法 第11条 (1) (千本につき6 802円; 2026: unchanged)" },
      { good := .wine, name := "酒税（醸造酒類）", perUnitNum := 100000, perUnitDen := 1000, statute := "酒税法 第23条 (1) 二 (10万円/kl; 2026: unchanged)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem excise_valid : TaxKernel.Global.Excise.wf excise = true := by decide

def extraCharges (xs : List Spend) : List Charge :=
  -- Y2026: 地方揮発油税法 4: 4 400円/kl
  (xs.filter (·.good == .petrol)).map (fun s => charge .excise "地方揮発油税" s.quantity id (fun q => divR .down (q * 4400) 1000000)
      (event := "petrol") (bearer := .consumer) (statute := "地方揮発油税法 第4条 (4 400円/kl; 措置法 88の8 repealed from 2025-12-31)"))
  ++ (xs.filter (·.good == .spirits)).map (fun s => charge .excise "酒税（蒸留酒類）" s.quantity id
        (fun q => divR .down (q * spiritsPerKl s.abvBp) 1000000) (event := "spirits") (bearer := .consumer)
        (statute := "酒税法 第23条 (1) 三, (3) (2026: unchanged)"))

/-- 地方税法 154 / 448 from 2026-04-01 (renumbered from 177の7 / 463の15, same standard rates). -/
def jpVehicleTaxes26 : List VehicleTax :=
  [{ jpCarTax with statute := "地方税法 第177条の7 第1項第1号ロ, from 2026-04-01 第154条 (自動車税, 自家用乗用車, 標準税率; same amounts, e-Gov 2025-07-01 vs 2026-07-01)" },
   { jpKeiTax with statute := "地方税法 第463条の15 第1項第2号ハ(1)(ii), from 2026-04-01 第448条 (軽自動車税, 四輪乗用自家用; same amount)" }]


/-- Read e-Gov Local Tax Act74-5/468, versions2026-03-31/04-01/07-01: local cigarette rates1070/6552 yen per1000 unchanged. -/
def localTobacco26 (xs : List Spend) : List Charge :=
  (JpGlobal.Consumption.extraCharges xs).filter (fun c => c.tax == "道府県たばこ税" || c.tax == "市町村たばこ税")

/-- Local Tax Act144-10:15000yen/kl. Supplement12-2-8 retains32100 through2026-03-31; read2026-04-01 text removes that rate. -/
def dieselRules26 : List ExciseRule :=
  [{ good := .diesel, name := "軽油引取税", perUnitNum := 32100, perUnitDen := 1000,
     validTo := "2026-04-01", statute := "地方税法附則12-2-8, e-Gov2026-03-31:32100yen/kl" },
   { good := .diesel, name := "軽油引取税", perUnitNum := 15000, perUnitDen := 1000,
     validFrom := "2026-04-01", statute := "地方税法144-10, e-Gov2026-04-01:15000yen/kl; temporary32100 rate removed" }]

def beerRules26 : List ExciseRule :=
  JpGlobal.Consumption.beerRules
  ++ (JpGlobal.Consumption.beerRules.map fun r =>
      { r with
          validFrom := "2026-10-01", validTo := "",
          perUnitNum := if r.sub == "other_sparkling" then 100000 else 155000,
          maxAbvBp := if r.sub == "other_sparkling" then 1099 else 100000,
          statute := "Read enacted平成29年法律第4号 art7 amendingLiquorTaxAct23(1)(1)/23(2); Supplement36(4),(5) transitionalrates end2026-09-30; foamy155000yen/kl; NTAJuly2026 table5 effective1October2026, 酒税法3(3)(ハ)/23(2): その他の発泡性酒類: ビール、発泡酒以外でアルコール分11度未満であって発泡性を有するもの,100000yen/kl; https://www.nta.go.jp/taxes/sake/shiori-gaikyo/shiori/2026/pdf/05-1.pdf; ordinaryfullytaxedrelease,producerreliefs separate" })

def olderVehicleTaxes26 : List VehicleTax :=
  (JpGlobal.Consumption.jpVehicleTaxes.take 6).map fun r =>
    { r with statute := r.statute ++ "; carried forward, 2026 unverified; older first-registration tables retained" }

def families : List Family :=
  [{ name := "5111 消費税・地方消費税, 5121 揮発油税・地方揮発油税・軽油引取税・たばこ税・酒税", covers := [.vat, .excise, .useOfGoods],
     run := fun _ g _ =>
       basketCharges g
       ++ businessCharges g
       ++ excise.charges g.consumption
       ++ extraCharges (g.consumption.filter (·.good != .spirits))
       ++ localTobacco26 g.consumption
       ++ exciseRuleCharges dieselRules26 g (firstOnly := true)
       ++ exciseRuleCharges beerRules26 g (firstOnly := true)
       ++ JpGlobal.Consumption.distilledCharges g
       ++ vehicleTaxCharges (olderVehicleTaxes26 ++ jpVehicleTaxes26) g }]

def unsupported (args : List String) (g : CanonGlobal) : List String :=
  ((JpGlobal.Consumption.unsupported args g).filter fun s => !s.startsWith "自動車税")
  ++ (if g.consumption.any (fun s => s.good == .diesel) then ["5121 軽油引取税: read32100yen/kl throughMarch,15000fromApril (Local Tax Act144-10 andSupplement12-2-8, datede-Gov texts)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .cigarettes) then ["5121 地方税法74-5/468: readunchanged1070/6552yen per1000cigarettes on2026texts"] else [])

-- 1 000 l of petrol: 24 300 + 4 400 yen (2025: 48 600 + 5 200)
def petrolKl : Spend := { good := .petrol, amount := 170000, quantity := 1000000 }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (excise.charges [petrolKl]).map (·.due) == [24300]
#guard (extraCharges [petrolKl]).map (·.due) == [4400]
#guard (JpGlobal.Consumption.excise.charges [petrolKl]).map (·.due) == [48600]
#guard (JpGlobal.Consumption.extraCharges [petrolKl]).map (·.due) == [5200]

-- 5200: a 2 000 cc car (1 501-2 000 cc band: 36 000 yen) and a kei car (10 800 yen): the same amounts in both years
private def vh : CanonGlobal :=
  match Lean.Json.parse "{\"id\":\"v\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"v\",\"adults\":[{\"age\":40}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":1,\"engineCcm\":2000,\"firstRegYear\":2021},{\"kind\":\"vehicle\",\"value\":1,\"engineCcm\":600,\"firstRegYear\":2021}]}" with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (vehicleTaxCharges jpVehicleTaxes26 vh).map (·.due) == (vehicleTaxCharges jpVehicleTaxes vh).map (·.due)
#guard ((vehicleTaxCharges jpVehicleTaxes26 vh).map (·.due)).foldl (· + ·) 0 == 36000 + 10800

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (localTobacco26 [{ good := .cigarettes, amount := 0, quantity := 1000000 }]).map (·.due) == [1070, 6552]
#guard (dieselRules26.filter (·.appliesTo 2026 { good := .diesel, amount := 0, quantity := 1000000 } { date := "2026-03-31" })).map (fun r => r.dutyOn { good := .diesel, amount := 0, quantity := 1000000 } {}) == [32100]
#guard (dieselRules26.filter (·.appliesTo 2026 { good := .diesel, amount := 0, quantity := 1000000 } { date := "2026-04-01" })).map (fun r => r.dutyOn { good := .diesel, amount := 0, quantity := 1000000 } {}) == [15000]
end JpGlobal.Y2026.Consumption
