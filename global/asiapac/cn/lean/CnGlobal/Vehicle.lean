import CnGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# China 2025-2026: Shanghai vehicle and vessel ownership tax (5200)

The Shanghai municipal schedule is effective from 2019-01-01 and is unchanged for 2025 and 2026. Operative table
words (amounts are CNY per year): “1.0升（含）以下…每辆60元”; “1.0升以上至1.6升（含）…每辆300元”; “1.6升以上至2.0升（含）…每辆360元”; “2.0升以上至2.5升（含）…每辆660元”; “2.5升以上至3.0升（含）…每辆1200元”; “3.0升以上至4.0升（含）…每辆2400元”; “4.0升以上…每辆3600元”. The attached table also states: “货车…整备质量每吨16元”; “挂车…整备质量每吨8元”; “专用作业车…整备质量每吨16元”; “轮式专用机械车…整备质量每吨16元”; “摩托车…每辆36元”. Vessels: “净吨位不超过200吨…每吨3元”; “超过200吨但不超过2000吨…每吨4元”; “超过2000吨但不超过10000吨…每吨5元”; “超过10000吨…每吨6元”; “非机动驳船按照机动船舶税额的50%计算”; “拖船按发动机功率每1千瓦折合净吨位0.67吨计算”. The table's bus rows are 480 yuan annually: “中型客车…480元” and “大型客车…480元”.

Official sources, fetched as a plain client on 2026-11-26:
* Shanghai implementation notice and schedule: https://shanghai.chinatax.gov.cn/zcfw/zcfgk/ccs/201901/t443823.html (沪府规〔2019〕4号, dated 2019-01-19; official table image saved in wo7 evidence).
* Vehicle and Vessel Tax Law: https://fgk.chinatax.gov.cn/zcfgk/c100009/c5193039/content.html, arts. 1-5 and 8.
* Implementing Regulations, 国务院令第611号 (2011-12-05, amended 2019-03-02), arts. 3-6, 10, 19, 21, 23-26.

The annual amount is prorated by `months`, an input of 1–12 taxable months for a current-year acquisition (regulations art. 19 says “应纳税额为年应纳税额除以12再乘以应纳税月份数”). The owner/manager, registration attributes, eligibility, rural-use, public-route, and acquisition month are supplied facts. The Shanghai branch runs only when top-level `region` is `CN-SH`; other municipalities have their own amount schedules. It emits whole CNY units, flooring fractional CNY results because the kernel's money unit is one yuan. Non-motor barges are half-rated; tugs use the converted net tonnage at the motor-vessel rate. The 2026-01-01 technical eligibility change is represented by the existing `cnQualifiedEnergySaving` / `cnQualifiedNewEnergy` input flags, not inferred from fuel; the 2027 schedule change is outside these year keys.

Conditions handled: listed vehicle/vessel categories and registered attributes; annual amount bands; current-year monthly liability; qualifying energy-saving half rate and qualifying new-energy exemption (input flags); national listed exemptions (input flag); Shanghai-authorized public-route exemption (input flag); Shanghai rural-resident motorcycle/tricycle/low-speed-truck exemption (two input flags); temporary foreign/HK/Macau/Taiwan vessel exemption (input flag); vessels shorter than 5 metres. Other regions, missing measurement attributes, and unrecognized categories are grade C. Disaster-related and other individually granted reliefs are not modelled.
-/

namespace CnGlobal.Vehicle
open TaxKernel TaxKernel.Global Lean

def jArr (j : Json) (k : String) : List Json := (arrField j k).toList
def has (j : Json) (k : String) : Bool := match j.getObjVal? k with | .ok _ => true | _ => false
def companyRaw (j : Json) : Json := match j.getObjVal? TaxKernel.K.«company».name with | .ok c => c | .error _ => Json.null

structure Item where
  raw : Json
  source : String

def isVessel (j : Json) : Bool := TaxKernel.K.«kind».str j == "vessel" || TaxKernel.K.«cnVesselKind».hasEntry j
def isVehicle (j : Json) : Bool := TaxKernel.K.«kind».str j == "vehicle" || TaxKernel.K.«vehicleKind».hasEntry j

def items (g : CanonGlobal) : List Item :=
  let assets := (jArr g.raw "assets").zipIdx.filterMap fun (j, i) =>
    if isVessel j || isVehicle j then some { raw := j, source := s!"asset {i + 1}" } else none
  let fleet := (jArr (companyRaw g.raw) "vehicles").zipIdx.map fun (j, i) =>
    { raw := j, source := s!"company vehicle {i + 1}" }
  assets ++ fleet

def nationalExempt (j : Json) (vessel : Bool) : Bool :=
  let code := TaxKernel.K.«cnNationalExemption».str j
  ["military", "police", "foreignMission", "diplomatic"].contains code ||
    (vessel && code == "fishing")

def ruralExempt (j : Json) : Bool :=
  let k := TaxKernel.K.«vehicleKind».str j (TaxKernel.K.«kind».str j)
  ["motorcycle", "tricycle", "lowSpeedCargo"].contains k &&
    TaxKernel.K.«cnRuralResidentOwned».bool j && TaxKernel.K.«cnRuralMainUse».bool j

def exempt (j : Json) (vessel : Bool) : Bool :=
  nationalExempt j vessel ||
  (vessel && TaxKernel.K.«cnTemporaryForeignVessel».bool j) ||
  TaxKernel.K.«cnPublicTransportApproved».bool j || ruralExempt j ||
  TaxKernel.K.«cnQualifiedNewEnergy».bool j

def vehicleRate (ccm : Int) : Int :=
  if ccm ≤ 1000 then 60 else if ccm ≤ 1600 then 300 else if ccm ≤ 2000 then 360
  else if ccm ≤ 2500 then 660 else if ccm ≤ 3000 then 1200 else if ccm ≤ 4000 then 2400 else 3600

def vesselRate (tonnes : Int) : Int :=
  if tonnes ≤ 200 then 3 else if tonnes ≤ 2000 then 4 else if tonnes ≤ 10000 then 5 else 6

def vehicleAnnual (j : Json) : Option Int :=
  let rawKind := TaxKernel.K.«vehicleKind».str j (TaxKernel.K.«kind».str j)
  let seats := TaxKernel.K.«seats».int j (-1)
  let kind := if rawKind == "bus" && 0 ≤ seats && seats ≤ 9 then "car" else rawKind
  if kind == "car" then
    if TaxKernel.K.«fuel».str j == "electric" && !TaxKernel.K.«cnQualifiedNewEnergy».bool j then none
    else if !TaxKernel.K.«engineCcm».hasEntry j then none
    else some (vehicleRate (TaxKernel.K.«engineCcm».int j))
  else if ["bus", "mediumBus", "largeBus"].contains kind then
    if seats < 0 then none else some 480
  else if kind == "motorcycle" then some 36
  else if ["truck", "specialOperation", "wheelSpecial", "tricycle", "lowSpeedCargo"].contains kind then
    if !TaxKernel.K.«massKg».hasEntry j then none else some (max 0 (TaxKernel.K.«massKg».int j) * 16 / 1000)
  else if kind == "trailer" then
    if !TaxKernel.K.«massKg».hasEntry j then none else some (max 0 (TaxKernel.K.«massKg».int j) * 8 / 1000)
  else none

def vesselAnnual (j : Json) : Option Int :=
  let kind := TaxKernel.K.«cnVesselKind».str j
  let length := TaxKernel.K.«hullLengthCm».int j (-1)
  if 0 ≤ length && length < 500 then some 0
  else if ["motor", "foreignMotor", "barge"].contains kind then
    if !TaxKernel.K.«netTonnage».hasEntry j then none
    else
      let tonnes := max 0 (TaxKernel.K.«netTonnage».int j)
      let amount := vesselRate tonnes * tonnes
      some (if kind == "barge" then amount / 2 else amount)
  else if kind == "tug" then
    if !TaxKernel.K.«engineKw».hasEntry j then none
    else
      let kw := max 0 (TaxKernel.K.«engineKw».int j)
      let netTonnesX100 := kw * 67
      let rate := if netTonnesX100 ≤ 20000 then 3 else if netTonnesX100 ≤ 200000 then 4
                  else if netTonnesX100 ≤ 1000000 then 5 else 6
      some (rate * netTonnesX100 / 100)
  else if ["yacht", "sailAux"].contains kind then
    if length < 0 then none
    else
      let rate := if kind == "sailAux" then 600 else if length ≤ 1000 then 600
                  else if length ≤ 1800 then 900 else if length ≤ 3000 then 1300 else 2000
      some (rate * length / 100)
  else if kind == "dinghy" then
    if length < 0 then none else if length < 500 then some 0 else none
  else none

def annual (j : Json) (vessel : Bool) : Option Int :=
  if exempt j vessel then some 0
  else
    let amount := if vessel then vesselAnnual j else vehicleAnnual j
    amount.map fun a => if TaxKernel.K.«cnQualifiedEnergySaving».bool j then a / 2 else a

def due (j : Json) (vessel : Bool) : Option Int :=
  let months := TaxKernel.K.«months».int j 12
  if months < 1 || months > 12 then none
  else (annual j vessel).map fun a => a * months / 12

def active (year : Int) (g : CanonGlobal) : Bool :=
  (year == 2025 || year == 2026) && TaxKernel.K.«region».str g.raw == "CN-SH"

def family0 : Family :=
  { name := "5200 Shanghai vehicle and vessel tax", covers := [.useOfGoods],
    run := fun _ g _ =>
      if !active (TaxKernel.K.«year».int g.raw) g then []
      else (items g).zipIdx.filterMap fun (it, i) =>
        let vessel := isVessel it.raw
        match due it.raw vessel with
        | none => none
        | some amount =>
          some (flatCharge .useOfGoods
            (if vessel then "车船税 (船舶)" else "车船税 (车辆)") amount
            (event := s!"{it.source} {i + 1}") (statute :=
              "车船税法 arts. 1-5, 8; 车船税法实施条例 arts. 3-6, 10, 19, 21, 23-26; 沪府规〔2019〕4号 clauses 一-三; 上海市车船税税额表")) }

def families : List Family := [family0]

def needsFacts (j : Json) (vessel : Bool) : Bool :=
  if nationalExempt j vessel || (vessel && TaxKernel.K.«cnTemporaryForeignVessel».bool j) ||
      TaxKernel.K.«cnPublicTransportApproved».bool j || ruralExempt j || TaxKernel.K.«cnQualifiedNewEnergy».bool j then false
  else if vessel then
    let kind := TaxKernel.K.«cnVesselKind».str j
    if ["motor", "foreignMotor", "barge"].contains kind then !TaxKernel.K.«netTonnage».hasEntry j
    else if kind == "tug" then !TaxKernel.K.«engineKw».hasEntry j
    else if ["yacht", "sailAux", "dinghy"].contains kind then !TaxKernel.K.«hullLengthCm».hasEntry j
    else true
  else
    let kind := TaxKernel.K.«vehicleKind».str j (TaxKernel.K.«kind».str j)
    let seats := TaxKernel.K.«seats».int j (-1)
    if kind == "car" || (kind == "bus" && seats ≤ 9) then
      !TaxKernel.K.«engineCcm».hasEntry j || (TaxKernel.K.«fuel».str j == "electric" && !TaxKernel.K.«cnQualifiedNewEnergy».bool j)
    else if ["bus", "mediumBus", "largeBus"].contains kind then !TaxKernel.K.«seats».hasEntry j
    else if ["truck", "trailer", "specialOperation", "wheelSpecial", "tricycle", "lowSpeedCargo"].contains kind then !TaxKernel.K.«massKg».hasEntry j
    else !(kind == "motorcycle")

def unsupported (_args : List String) (g : CanonGlobal) : List String :=
  let xs := items g
  if xs.isEmpty then []
  else if TaxKernel.K.«region».str g.raw == "" then []
  else if !(TaxKernel.K.«region».str g.raw == "CN-SH") then
    ["5200 vehicle and vessel tax: Shanghai schedule selected only by region CN-SH; other municipal schedules not modelled (grade C)"]
  else if !(TaxKernel.K.«year».int g.raw == 2025 || TaxKernel.K.«year».int g.raw == 2026) then
    ["5200 vehicle and vessel tax: only the 2025 and 2026 schedule keys are modelled (grade C)"]
  else
    xs.zipIdx.filterMap fun (it, i) =>
      let vessel := isVessel it.raw
      if needsFacts it.raw vessel || (due it.raw vessel).isNone then
        some s!"5200 vehicle and vessel tax: {it.source} {i + 1} lacks a supported category or registered measurement (grade C)"
      else none

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vehicleRate 1000 == 60
#guard vehicleRate 1001 == 300
#guard vehicleRate 1601 == 360
#guard vehicleRate 2001 == 660
#guard vehicleRate 2501 == 1200
#guard vehicleRate 3001 == 2400
#guard vehicleRate 4001 == 3600
#guard vesselRate 200 == 3
#guard vesselRate 201 == 4
#guard vesselRate 2000 == 4
#guard vesselRate 2001 == 5
#guard vesselRate 10000 == 5
#guard vesselRate 10001 == 6
#guard due (Json.parse "{\"kind\":\"vehicle\",\"vehicleKind\":\"truck\",\"massKg\":1000,\"months\":12}" |>.toOption.getD Json.null) false == some 16
#guard due (Json.parse "{\"kind\":\"vessel\",\"cnVesselKind\":\"tug\",\"engineKw\":300,\"hullLengthCm\":600,\"months\":12}" |>.toOption.getD Json.null) true == some 804

end CnGlobal.Vehicle
