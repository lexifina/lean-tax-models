import BgGlobal.Pit
import TaxKernel.Global2.Vehicle
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# BG 2025: Other family not reached (grade C)

* 5200 Taxes on use of goods (motor vehicle taxes) (the country's motor-vehicle tax act): tried not read in the P7 pass; would unlock: the vehicle tax act and the 2025 rates (no vehicle field in the canonical entity: an asset of kind vehicle with an annual value would carry it)
* 6000 Other taxes (none recorded by the registry): tried registry row: no other notable tax; no provision read; would unlock: a statement in the statute or the tax authority's list of taxes for 2025

* **5200 triage (pass 7)**: blocked: the canonical input has no vehicle attributes (CO2, engine kW / cm3, mass, fuel, first registration); kernel request filed (R1 Europe pass 7); national vs municipal frame to be recorded with the act

* **6000 triage (pass 7)**: minor: no other national tax recorded by the registry; to confirm against the country's list of taxes

* **6000 not levied (cited, gap pass, grade B)**: European Commission TEDB, BG: list of the taxes in force on 1.7.2025 (types other direct and other indirect; taxIds 58, 739, 1761, 4503, 743) read against the OECD Revenue Statistics Interpretative Guide (Revenue Statistics 2021 edition, Internet Archive 2022-12-15, `tools/in_gap/oecd_interpretative_guide_wb20221215.pdf`) § 85 (6000: taxes on bases other than those of headings 1000-5000): none of the taxes the TEDB lists for 2025 is levied on a base outside headings 1000-5000: transport vehicles tax 5200 (§ 81); tax on donations and onerous acquisition of property 4300 / 4400; immovable property tax 4100; banks' contributions to the deposit guarantee and resolution funds 5126 (§ 73); gambling taxes 5126 (§ 72) (TEDB searches for the situation on 1.7.2025 (held as `tools/in_gap/tedb/search_*`))
-/

namespace BgGlobal.Other
open TaxKernel TaxKernel.Global

def carName := "5200 Данък върху превозните средства"

def carRecords (g : CanonGlobal) : List (String × Lean.Json) :=
  (g.assets.zipIdx.filterMap fun (asset, index) => if asset.kind == .vehicle then
    some (s!"asset {index + 1}", assetJson g index) else none) ++
    (if g.entity != .company then [] else ((TaxKernel.K.«vehicles».arr (g.raw.getObjValD TaxKernel.K.«company».name)).toList.zipIdx.map
      fun (record, index) => (s!"company vehicle {index + 1}", record)))

-- Q49-BG-MRRB-local-taxes.pdf, ЗМДТ чл. 55(1) т. 1, 2025 BGN/kW: „а) до 55 kW включително - от 0,34 до 1,20 ...
-- б) над 55 kW до 74 kW включително - от 0,54 до 1,62 ... в) над 74 kW до 110 kW включително - от 1,10 до 3,30 ...
-- г) над 110 kW до 150 kW включително - от 1,23 до 3,69 ... д) над 150 kW до 245 kW включително - от 1,60 до 4,80 ...
-- е) над 245 kW - от 2,10 до 6,30 лв. за 1 kW“. Bounds only, not a municipality's enacted rate.
def powerBounds (kw : Int) : Int × Int :=
  if kw ≤ 55 then (34,120) else if kw ≤ 74 then (54,162) else if kw ≤ 110 then (110,330)
  else if kw ≤ 150 then (123,369) else if kw ≤ 245 then (160,480) else (210,630)

-- Q49-BG-MRRB-local-taxes.pdf, чл. 55(1) т. 1: „включително годината на производство“;
-- „Над 20 години 1,1 ... Над 15 до 20 години включително 1 ... Над 10 до 15 години включително 1,3 ...
-- Над 5 до 10 години включително 1,5 ... До 5 години включително 2,3“.
def ageTenths (years : Int) : Int :=
  if years ≤ 5 then 23 else if years ≤ 10 then 15 else if years ≤ 15 then 13 else if years ≤ 20 then 10 else 11

-- Q49-BG-MRRB-local-taxes.pdf, чл. 55(1) т. 2: „без екологична категория, с екологични категории
-- «Евро 1» и «Евро 2» 1,10 - 1,40 ... «Евро 3» 1,00 - 1,10 ... «Евро 4» 0,80 - 1,00 ...
-- «Евро 5» 0,60 - 0,80 ... «Евро 6» и «ЕЕV» 0,40 - 0,60“. Absent input is not evidence of absence in the register.
/-- ЗМДТ чл. 55(1) т. 2 eco-component bounds (hundredths) by Euro grade (0 = none, 1..6); 6 also covers „ЕЕV“. -/
def ecoBoundsGrade (grade : Int) : Int × Int :=
  if grade ≤ 2 then (110,140) else if grade == 3 then (100,110) else if grade == 4 then (80,100)
    else if grade == 5 then (60,80) else (40,60)

def ecoBounds (record : Lean.Json) : Option (Int × Int) := do
  if TaxKernel.K.«euroClass».str record == "EEV" then return ecoBoundsGrade 6
  let grade := (euroOfJson record).1
  guard (0 ≤ grade && grade ≤ 6)
  return ecoBoundsGrade grade

/-- ЗМДТ чл. 55(1) „технически допустима максимална маса не повече от 3,5 т“ (kg). -/
def carMaxMassKg : Int := 3500

/-- ЗМДТ чл. 60(1) „На предплатилите до 30 април за цялата година се прави отстъпка 5 на сто“: percent payable. -/
def carEarlyPayPct : Int := 95

def carDue (year : Nat) (record : Lean.Json) : Option Int := do
  -- Q49-BG-MRRB-local-taxes.pdf, чл. 52 т. 1 „регистрирани ... в Република България“; чл. 53 „от собствениците“.
  let registration := TaxKernel.K.«registrationCountry».str record
  let kind := TaxKernel.K.«vehicleKind».str record (TaxKernel.K.«kind».str record)
  guard (["car", "lightTruck"].contains kind)
  guard (registration.length == 2 && registration.toList.all (fun letter => 'A' ≤ letter && letter ≤ 'Z'))
  if registration != "BG" then return 0
  -- Чл. 58(1) enumerated owner exemptions; (2) „Освобождават се от данък електрическите автомобили“;
  -- (3) „ако предишният собственик го е платил за времето до края на календарната година“ (same held PDF).
  let fuel := TaxKernel.K.«fuel».str record
  if fuel == "electric" || TaxKernel.K.«art58OwnerExempt».bool record || TaxKernel.K.«priorOwnerPaidToYearEnd».bool record then return 0
  let integer := fun field => (record.getObjVal? field >>= Lean.Json.getInt?).toOption
  let mass ← integer "maxAuthorisedMassKg"
  -- Чл. 55(1) „технически допустима максимална маса не повече от 3,5 т“; 61 „общината по постоянния адрес,
  -- съответно седалището на собственика“; чл. 1(2) „Общинският съвет определя с наредба размера“ (same PDF).
  guard (0 < mass && mass ≤ carMaxMassKg && !(TaxKernel.K.«region».str record).isEmpty &&
    ["petrol", "gasoline", "diesel", "hybrid", "pluginHybrid", "lpg", "cng"].contains fuel)
  let kw ← integer "engineKw"
  let made ← integer "manufactureYear"
  let rate ← integer "municipalRateStotinkiPerKw"
  let eco ← integer "municipalEcoHundredths"
  let eb ← ecoBounds record
  let pb := powerBounds kw
  guard (kw > 0 && made > 0 && made ≤ (year : Int) && pb.1 ≤ rate && rate ≤ pb.2 && eb.1 ≤ eco && eco ≤ eb.2)
  let months ← integer "taxableMonths"
  guard (0 ≤ months && months ≤ 12)
  -- Чл. 55 „ГДПС = ИмК x ЕК“; 60(2) „1/12 част ... за всеки месец ... включително месеца на придобиването“;
  -- 60(1) „На предплатилите до 30 април за цялата година се прави отстъпка 5 на сто“ (same PDF).
  let early := TaxKernel.K.«fullYearPrepaidByApril30».bool record
  guard (!early || months == 12)
  let den := 100 * 10 * 100 * 12 * 100
  let num := kw * rate * ageTenths ((year : Int) - made + 1) * eco * months * (if early then carEarlyPayPct else 100)
  return (num + den / 2) / den

def carFamily : Family :=
  { name := carName, covers := [.useOfGoods], run := fun _ g _ => (carRecords g).filterMap fun (source, record) => do
      let due ← carDue g.year record
      pure (flatCharge .useOfGoods carName due (level := .local) (event := source ++ " " ++ TaxKernel.K.«region».str record)
        (statute := "ЗМДТ чл. 52–55,58–61, 2025; общинската ставка е вход")) }

def families : List Family := [carFamily]

def absent : List Absent :=
  [{ oecd := .other, why := "none of the taxes the TEDB lists for 2025 is levied on a base outside headings 1000-5000: transport vehicles tax 5200 (§ 81); tax on donations and onerous acquisition of property 4300 / 4400; immovable property tax 4100; banks' contributions to the deposit guarantee and resolution funds 5126 (§ 73); gambling taxes 5126 (§ 72)" }]

def notes : List String := ["BG 6000 gap pass: not levied (cited, B)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (carRecords g).filterMap fun (source, record) => if (carDue g.year record).isSome then none else
    some s!"5200 {source}: ownership tax not assessed. For owned BG road cars/light trucks use register country, fuel, authorised maximum mass, whole kW, manufacture year, Euro class, liable months, competent municipality and both ordinance factors. Other vehicle classes not assessed."


end BgGlobal.Other
