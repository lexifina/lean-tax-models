import UsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Florida corporate income tax, reemployment assistance contributions, and 2026 ad valorem property rules

Official text (CIT & UI, usb3, 30 Nov 2026): Fla. Stat. §§ 220.11, 220.14 (flsenate.gov/Laws/Statutes/2025/220.11,
/2026/220.11, /2025/220.14, /2026/220.14, identical in both years); §§ 443.1217(2)(a)2., 443.131(2)(a)
(flsenate.gov/Laws/Statutes/2026/...); Fla. Const. art. VII, § 5(b). Years 2025 and 2026.

Official text (2026 property tax rules, uso49, 4 Dec 2026, year 2026 only):
- Fla. Stat. § 193.1554(3)-(4) (flsenate.gov/Laws/Statutes/2025/193.1554, SHA256 53f2f15b): "For all levies other
  than school district levies... Any change resulting from such reassessment may not exceed 10 percent of the
  assessed value of the property for the prior year." Capped at just value.
- Fla. Stat. § 193.1555(3)-(4) (flsenate.gov/Laws/Statutes/2025/193.1555, SHA256 aae8f558): same 10% annual cap for
  nonresidential real property for all levies other than school district levies; capped at just value.
- Fla. Const. art. VII, §§ 4(g), 4(h) (leg.state.fl.us, SHA256 fe57dc0b): "a. Before January 1, 2027, ten percent
  (10%). b. Beginning January 1, 2027, five percent (5%)." (2026 cap is 10%, excl. school district levies.)
- Fla. Const. art. VII, § 9(b) (leg.state.fl.us, SHA256 fe57dc0b): "Ad valorem taxes, exclusive of taxes levied for
  the payment of bonds and taxes levied for periods not longer than two years when authorized by vote of the
  electors... shall not be levied in excess of the following millages upon the assessed value of real estate and
  tangible personal property: for all county purposes, ten mills; for all municipal purposes, ten mills; for all
  school purposes, ten mills; for water management purposes for the northwest portion of the state lying west of
  the line between ranges two and three east, 0.05 mill; for water management purposes for the remaining portions
  of the state, 1.0 mill".
- Fla. Stat. § 196.183(1) (leg.state.fl.us, SHA256 0edc25d2): "Each tangible personal property tax return is
  eligible for an exemption from ad valorem taxation of up to $25,000 of assessed value."
- Fla. Stat. § 196.075(2)-(4) (leg.state.fl.us, SHA256 47a866e6) & Florida DOR "Two Additional Homestead Exemptions
  for Persons 65 and Older", Revised January 2026 (floridarevenue.com/property/Documents/AdditionalHomesteadExemptions.pdf,
  SHA256 40fdc238): local-option county/municipal senior exemption of up to $50,000 ((2)(a)) or full assessed value
  where first-year just value < $250,000 and >=25 years permanent residence ((2)(b)), for age >=65 with 2026
  adjusted household income <= $38,686 (2.6% CPI adjustment); applies only to the granting county/municipality.
- Fla. Stat. § 196.031(1) & Florida DOR cpi_homestead_exemption.pdf (Revised Jan 2026, SHA256 b55e7993): 2026 standard
  homestead exemption $25,000 (all levies) plus up to $26,411 on AV > $50,000 (non-school levies).

Optional and absent by default: a company line without `flCit`/`flReemployment`/`flTpp` gets no charge; a household
line without explicit 2026 FL property/TPP inputs gets no charge. Existing `assets[]` rows in `States.lean` are
untouched.
-/
namespace UsGlobal.FloridaTaxes
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

def arr (j : Json) : List Json := match j with | .arr a => a.toList | _ => []

/-- Parse a JSON number representing mills into hundredths of a mill (1 mill = 100, 0.05 mill = 5). -/
def millH (j : Json) (k : String) : Int :=
  match j.getObjVal? k with
  | .ok (.num n) =>
    let raw : Int :=
      if n.exponent == 0 then n.mantissa * 100
      else if n.exponent == 1 then n.mantissa * 10
      else if n.exponent == 2 then n.mantissa
      else divR .halfUp n.mantissa ((10 : Int) ^ (n.exponent - 2))
    pos raw
  | _ => 0

/-- § 220.14(1)-(2), (4): $50,000, prorated for a short year by days to 365, divided equally among the Florida members
of a controlled group (no apportionment plan stated). -/
def exemption (o : Json) : Int :=
  let days := TaxKernel.K.«taxableYearDays».int o 365
  let base : Int := if days ≥ 365 || days ≤ 0 then 50000 else divR .halfUp (50000 * days) 365
  let n := TaxKernel.K.«exemptionMembers».int o 1
  if n ≤ 1 then base else divR .halfUp base n

/-- § 220.11(2)(a): 5 1/2 percent of net income (rate adjustments of s. 220.1105 not stated for 2025-2026 reports). -/
def regularTax (ni ex : Int) : Int := divR .halfUp (pos (ni - ex) * 550) BP

/-- § 220.11(3): 3.3 percent of net income determined under s. 220.13(2)(k). -/
def amtTax (amti ex : Int) : Int := divR .halfUp (pos (amti - ex) * 330) BP

def citCharges (g : CanonGlobal) : List Charge :=
  let c := g.raw.getObjValD TaxKernel.K.«company».name
  if g.entity != .company || !TaxKernel.K.«flCit».has c || !(g.year == 2025 || g.year == 2026) then [] else
  let o := c.getObjValD TaxKernel.K.«flCit».name
  let ni := TaxKernel.K.«netIncome».int o
  let ex := exemption o
  let reg := regularTax ni ex
  let alt := if TaxKernel.K.«amtNetIncome».has o then amtTax (TaxKernel.K.«amtNetIncome».int o) ex else 0
  -- § 220.11(4): where s. 55 IRC applies, the greater of the (2) tax and the (3) tax.
  [charge .cit "Florida corporate income tax" ni (fun b => pos (b - ex)) (fun _ => max reg alt) (level := .state)
    (statute := s!"Fla. Stat. §§ 220.11(1), (2)(a) (5 1/2 %), (3) (3.3 % on s. 220.13(2)(k) net income), (4) (greater of the two), 220.14 ($50,000 exemption{if ex != 50000 then s!", here {ex}" else ""}); {g.year}")]

def uiCharges (g : CanonGlobal) : List Charge :=
  let c := g.raw.getObjValD TaxKernel.K.«company».name
  if g.entity != .company || !TaxKernel.K.«flReemployment».has c || !(g.year == 2025 || g.year == 2026) then [] else
  let o := c.getObjValD TaxKernel.K.«flReemployment».name
  let ws := (arr (o.getObjValD TaxKernel.K.«wages».name)).map (fun w => match w with | .num n => numToInt n | _ => 0)
  -- § 443.1217(2)(a)2.: remuneration above the first $7,000 paid to an individual in a calendar year is exempt.
  let base := ws.foldl (fun s w => s + min 7000 (pos w)) 0
  -- § 443.131(2)(a): initial rate 2.7 percent while chargeable for fewer than 8 calendar quarters; else the stated rate.
  let r := if TaxKernel.K.«rateBp».has o then TaxKernel.K.«rateBp».int o else 270
  [charge .sscEmployer "Florida reemployment assistance tax (employer)" (ws.foldl (fun s w => s + pos w) 0)
    (fun _ => base) (fun b => divR .halfUp (b * r) BP) (level := .state) (bearer := .employer)
    (statute := s!"Fla. Stat. §§ 443.1217(2)(a)2. (first $7,000 per employee), 443.131(2)(a) (initial rate 2.7 %), (3) (experience rate stated: {r} bp); {g.year}")]

/-- Fla. Const. art. VII, § 9(b) millage caps in hundredths of a mill (1 mill = 100).
Returns (countyH, muniH, schoolH, wmH, votedNonSchoolH, otherNonSchoolH). -/
def cappedMillagesH (o : Json) : Int × Int × Int × Int × Int × Int :=
  let hasComponent :=
    TaxKernel.K.«countyMillage».has o || TaxKernel.K.«municipalMillage».has o || TaxKernel.K.«schoolMillage».has o ||
    TaxKernel.K.«waterManagementMillage».has o || TaxKernel.K.«votedBondMillage».has o ||
    TaxKernel.K.«votedShortTermMillage».has o || TaxKernel.K.«nonSchoolMillage».has o
  if hasComponent then
    let countyH := min 1000 (millH o "countyMillage")
    let muniH := min 1000 (millH o "municipalMillage")
    let schoolH := min 1000 (millH o "schoolMillage")
    let wmCapH : Int := if TaxKernel.K.«northwestWaterDistrict».bool o || TaxKernel.K.«nwWaterManagement».bool o then 5 else 100
    let wmH := min wmCapH (millH o "waterManagementMillage")
    let votedH := millH o "votedBondMillage" + millH o "votedShortTermMillage"
    let otherH := millH o "nonSchoolMillage"
    (countyH, muniH, schoolH, wmH, votedH, otherH)
  else if TaxKernel.K.«millage».has o then
    let mH := millH o "millage"
    if TaxKernel.K.«schoolDistrictLevy».bool o then (0, 0, min 1000 mH, 0, 0, 0)
    else (0, 0, 0, 0, 0, mH)
  else
    (0, 0, 0, 0, 0, 0)

/-- 2026 Fla. Stat. §§ 193.1554(3), 193.1555(3); Fla. Const. art. VII, §§ 4(g)-(h):
10% annual nonhomestead assessment cap (excl. school district levies), capped at just value. -/
def nonHomesteadCapAv (o : Json) (justVal baseAv : Int) : Int :=
  if TaxKernel.K.«ownershipChange».bool o then justVal
  else if TaxKernel.K.«priorAssessedValue».has o then
    let prior := pos (TaxKernel.K.«priorAssessedValue».int o)
    min justVal (prior + divR .halfUp (prior * 10) 100)
  else if TaxKernel.K.«baseYearValue».has o && TaxKernel.K.«yearsSinceBase».int o 0 > 0 then
    let b0 := pos (TaxKernel.K.«baseYearValue».int o)
    let yrs := (TaxKernel.K.«yearsSinceBase».nat o 0)
    min justVal (Nat.repeat (fun x => x + divR .halfUp (x * 10) 100) yrs b0)
  else baseAv

/-- 2026 Fla. Stat. § 196.075(2)-(4) & DOR Revised Jan 2026 ($38,686 income limit):
local-option senior additional homestead exemption applied only to the granting county or municipality. -/
def flSenior2026IncomeLimit : Int := 38686

def realPropertyCharge (o : Json) : Option Charge :=
  let hasVal := TaxKernel.K.«assessedValue».has o || TaxKernel.K.«flAssessedValue».has o || TaxKernel.K.«justValue».has o
  let (countyH, muniH, schoolH, wmH, votedH, otherH) := cappedMillagesH o
  let totalH := countyH + muniH + schoolH + wmH + votedH + otherH
  if !hasVal || totalH == 0 then none else
  let justVal := pos (TaxKernel.K.«justValue».int o (TaxKernel.K.«flAssessedValue».int o (TaxKernel.K.«assessedValue».int o)))
  let baseAv := pos (TaxKernel.K.«flAssessedValue».int o (TaxKernel.K.«assessedValue».int o justVal))
  let isHomestead := TaxKernel.K.«homestead».bool o || TaxKernel.K.«flHomesteadApproved».bool o
  if !isHomestead then
    let nonSchoolAv := nonHomesteadCapAv o justVal baseAv
    let schoolAv := justVal
    let num := nonSchoolAv * (countyH + muniH + wmH + votedH + otherH) + schoolAv * schoolH
    let tax := divR .halfUp num 100000
    some (charge .propertyRecurrent "Florida real property tax (2026)" justVal (fun _ => nonSchoolAv) (fun _ => tax)
      (level := .local)
      (statute := s!"Fla. Const. art. VII, §§ 4(g)-(h) (10% nonhomestead cap before 2027, excl. school), 9(b) (millage caps 10 county/10 muni/10 school/0.05 NW or 1.0 other water mgmt, excl. voted bonds); Fla. Stat. §§ 193.1554(3), 193.1555(3); non-school AV {nonSchoolAv}, school AV {schoolAv}, total capped rate {totalH}/100 mills"))
  else
    -- 2026 Fla. Stat. § 196.031(1) + DOR Jan 2026: $25,000 all levies + up to $26,411 non-school on AV > $50,000.
    let ex1 := min 25000 baseAv
    let ex2 := min 26411 (pos (baseAv - 50000))
    let schoolBase := pos (baseAv - ex1)
    let nonSchoolBase := pos (baseAv - ex1 - ex2)
    -- Fla. Stat. § 196.075(2)-(4) local senior exemption (2026 income limit $38,686).
    let age := TaxKernel.K.«age».int o (TaxKernel.K.«flSeniorAge».int o 0)
    let hhInc := TaxKernel.K.«flHouseholdIncome».int o (TaxKernel.K.«householdIncome».int o (TaxKernel.K.«agi».int o 0))
    let seniorOk := age ≥ 65 && hhInc ≤ flSenior2026IncomeLimit
    let firstJust := pos (TaxKernel.K.«firstYearJustValue».int o justVal)
    let longTermOk := seniorOk && firstJust < 250000 && TaxKernel.K.«residencyYears».int o 0 ≥ 25
    let countyBase :=
      if TaxKernel.K.«flSeniorLongTermCounty».bool o && longTermOk then 0
      else if TaxKernel.K.«flSeniorCountyExemption».has o && seniorOk then
        pos (nonSchoolBase - min 50000 (pos (TaxKernel.K.«flSeniorCountyExemption».int o)))
      else nonSchoolBase
    let muniBase :=
      if TaxKernel.K.«flSeniorLongTermMunicipal».bool o && longTermOk then 0
      else if TaxKernel.K.«flSeniorMunicipalExemption».has o && seniorOk then
        pos (nonSchoolBase - min 50000 (pos (TaxKernel.K.«flSeniorMunicipalExemption».int o)))
      else nonSchoolBase
    let num :=
      countyBase * countyH + muniBase * muniH + schoolBase * schoolH +
      nonSchoolBase * (wmH + votedH + otherH)
    let tax := divR .halfUp num 100000
    some (charge .propertyRecurrent "Florida real property tax (homestead, 2026)" baseAv (fun _ => nonSchoolBase) (fun _ => tax)
      (level := .local)
      (statute := s!"Fla. Const. art. VII, §§ 6(a), 6(d), 9(b); Fla. Stat. §§ 196.031(1) ($25,000 + $26,411 non-school, 2026), 196.075(2)-(4) (local senior exemption up to $50,000 or full AV if <$250,000 & >=25 yrs, 2026 income cap $38,686); county base {countyBase}, muni base {muniBase}, school base {schoolBase}"))

def tppCharge (o : Json) : Option Charge :=
  let t := if TaxKernel.K.«flTpp».has o then o.getObjValD TaxKernel.K.«flTpp».name else o
  if !(TaxKernel.K.«tppAssessedValue».has t || TaxKernel.K.«flTppAssessedValue».has t || TaxKernel.K.«flTpp».has o) then none else
  let tppVal := pos (TaxKernel.K.«tppAssessedValue».int t (TaxKernel.K.«flTppAssessedValue».int t (TaxKernel.K.«assessedValue».int t)))
  let (c1, m1, s1, w1, v1, o1) := cappedMillagesH t
  let (c2, m2, s2, w2, v2, o2) := cappedMillagesH o
  let totalH :=
    let h1 := c1 + m1 + s1 + w1 + v1 + o1
    if h1 > 0 then h1 else c2 + m2 + s2 + w2 + v2 + o2
  if tppVal == 0 || totalH == 0 then none else
  -- Fla. Stat. § 196.183(1): each TPP tax return is eligible for up to $25,000 exemption.
  let taxable := pos (tppVal - 25000)
  let tax := divR .halfUp (taxable * totalH) 100000
  some (charge .propertyRecurrent "Florida tangible personal property tax (2026)" tppVal (fun _ => taxable) (fun _ => tax)
    (level := .local)
    (statute := s!"Fla. Stat. § 196.183(1) ($25,000 TPP exemption per return); Fla. Const. art. VII, § 9(b) (millage caps); assessed {tppVal}, taxable {taxable}, rate {totalH}/100 mills"))

def propertyCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let hh := g.raw.getObjValD TaxKernel.K.«household».name
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  let hasAssets := !(arr (g.raw.getObjValD TaxKernel.K.«assets».name)).isEmpty || !(arr (hh.getObjValD TaxKernel.K.«assets».name)).isEmpty
  if g.entity == .household then
    let isFl := TaxKernel.K.«usState».str hh == "FL" || TaxKernel.K.«flProperty».has hh || TaxKernel.K.«flTpp».has hh
    if !isFl then [] else
    let propObj := if TaxKernel.K.«flProperty».has hh then hh.getObjValD TaxKernel.K.«flProperty».name else hh
    let rp := if hasAssets && !TaxKernel.K.«flProperty».has hh then [] else (realPropertyCharge propObj).toList
    let tpp := (tppCharge hh).toList
    rp ++ tpp
  else if g.entity == .company then
    let isFl := TaxKernel.K.«usState».str co == "FL" || TaxKernel.K.«flProperty».has co || TaxKernel.K.«flTpp».has co
    if !isFl then [] else
    let rp := if TaxKernel.K.«flProperty».has co then (realPropertyCharge (co.getObjValD TaxKernel.K.«flProperty».name)).toList else []
    let tpp := (tppCharge co).toList
    rp ++ tpp
  else []

def family : Family :=
  { name := "1200 Florida corporate income tax, 2200 reemployment assistance tax, and 4100 property tax (2026)",
    covers := [.cit, .sscEmployer, .propertyRecurrent],
    run := fun _ g _ => citCharges g ++ uiCharges g ++ propertyCharges g }

def families : List Family := [family]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard regularTax 200000 50000 == 8250
#guard amtTax 500000 50000 == 14850
#guard regularTax 40000 50000 == 0
#guard exemption (Json.mkObj [("taxableYearDays", toJson (73 : Int))]) == 10000
-- 2026 FL property unit guards:
-- Nonhomestead $300k @ 18 mills = $5,400
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (realPropertyCharge (Json.mkObj [("flHomesteadApproved", toJson false), ("assessedValue", toJson (300000 : Int)), ("millage", toJson (18 : Int))])).map (·.due) == some 5400
-- County millage 11 capped to 10 (Fla. Const. art. VII, § 9(b)) on $250k = $2,500
#guard (realPropertyCharge (Json.mkObj [("countyMillage", toJson (11 : Int)), ("flAssessedValue", toJson (250000 : Int))])).map (·.due) == some 2500
-- 10% nonhomestead cap (excl. school): prior $300k, just $350k -> non-school AV $330k @ 12 mills ($3,960) + school AV $350k @ 6 mills ($2,100) = $6,060
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (realPropertyCharge (Json.mkObj [("flHomesteadApproved", toJson false), ("justValue", toJson (350000 : Int)), ("priorAssessedValue", toJson (300000 : Int)), ("nonSchoolMillage", toJson (12 : Int)), ("schoolMillage", toJson (6 : Int))])).map (·.due) == some 6060
-- NW FL water management cap 0.05 mill on $400k = $20; other water management cap 1.0 mill on $400k = $400
#guard (realPropertyCharge (Json.mkObj [("flAssessedValue", toJson (400000 : Int)), ("waterManagementMillage", toJson (1 : Int)), ("northwestWaterDistrict", toJson true)])).map (·.due) == some 20
#guard (realPropertyCharge (Json.mkObj [("flAssessedValue", toJson (400000 : Int)), ("waterManagementMillage", toJson (2 : Int)), ("northwestWaterDistrict", toJson false)])).map (·.due) == some 400
-- TPP $25k exemption: $80k -> $55k @ 18 mills = $990; $20k -> $0
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (tppCharge (Json.mkObj [("tppAssessedValue", toJson (80000 : Int)), ("millage", toJson (18 : Int))])).map (·.due) == some 990
#guard (tppCharge (Json.mkObj [("tppAssessedValue", toJson (20000 : Int)), ("millage", toJson (18 : Int))])).map (·.due) == some 0
-- Local senior exemption § 196.075(2)(a): $200k AV, age 68, income $30k <= $38,686, county $50k ex @ 8 mills + school @ 6 mills = $1,839
#guard (realPropertyCharge (Json.mkObj [("homestead", toJson true), ("assessedValue", toJson (200000 : Int)), ("age", toJson (68 : Int)), ("householdIncome", toJson (30000 : Int)), ("countyMillage", toJson (8 : Int)), ("schoolMillage", toJson (6 : Int)), ("flSeniorCountyExemption", toJson (50000 : Int))])).map (·.due) == some 1839
-- Local senior exemption § 196.075(2)(b): $180k AV, just $220k < $250k, 26 yrs >= 25, age 70, income $35k <= $38,686 -> county $0 + school ($155k @ 6 mills) = $930
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (realPropertyCharge (Json.mkObj [("homestead", toJson true), ("assessedValue", toJson (180000 : Int)), ("justValue", toJson (220000 : Int)), ("residencyYears", toJson (26 : Int)), ("age", toJson (70 : Int)), ("householdIncome", toJson (35000 : Int)), ("countyMillage", toJson (8 : Int)), ("schoolMillage", toJson (6 : Int)), ("flSeniorLongTermCounty", toJson true)])).map (·.due) == some 930
-- Senior income above 2026 limit ($38,687 > $38,686) denied: county ($148,589 @ 8 mills = $1,188.712) + school ($175k @ 6 mills = $1,050) = $2,239
#guard (realPropertyCharge (Json.mkObj [("homestead", toJson true), ("assessedValue", toJson (200000 : Int)), ("age", toJson (68 : Int)), ("householdIncome", toJson (38687 : Int)), ("countyMillage", toJson (8 : Int)), ("schoolMillage", toJson (6 : Int)), ("flSeniorCountyExemption", toJson (50000 : Int))])).map (·.due) == some 2239

end UsGlobal.FloridaTaxes
