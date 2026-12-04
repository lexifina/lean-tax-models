import UsGlobal.StatePitUsb2b
/-!
# Ohio school district income tax (usbaws1, 30 Nov 2026) and Ohio 2026 property tax rules (uso48, 4 Dec 2026)

## Part 1: Ohio school district income tax (usbaws1, 30 Nov 2026)
Official text read (read through archived copies of codes.ohio.gov,
fetched 2026-11-30):
- R.C. 5748.01 (version in force to 31 Dec 2025, "Last updated July 13, 2022"): (E) "Taxable income" means (1) for an
  individual, as specified in the resolution imposing the tax, "(a) Modified adjusted gross income for the taxable
  year, as defined in section 5747.01 of the Revised Code, less the exemptions provided by section 5747.02" or "(b)
  Wages, salaries, tips, and other employee compensation to the extent included in modified adjusted gross income ...
  and net earnings from self-employment, as defined in section 1402(a) of the Internal Revenue Code, to the extent
  included in modified adjusted gross income"; (2) for an estate, taxable income under 5747.01 (S).
  (F) (1) "Resident" of the school district: a resident of this state "during all or a portion of the taxable year"
  who "is domiciled in the school district or lives in and maintains a permanent place of abode in the school
  district". (G) (1) "School district income": "the portion of the taxable income of an individual that is received
  by the individual during the portion of the taxable year that the individual is a resident of the school district".
- R.C. 5748.01 version effective January 1, 2026 (H.B. 96, 136th G.A.): (E) (1) MAGI "less the exemptions provided by
  section 5747.025"; (E) (2) the same earned-income base; the estate limb is removed and (F) defines a resident
  individual only.
- R.C. 5748.02 (A): the rate proposed is the commissioner's estimate "rounded to the nearest one-fourth of one per
  cent"; the rate of each district is set by its resolution and voters.
- R.C. 5748.06: "For a taxpayer sixty-five years of age or older during the taxable year, a credit shall be permitted
  against the tax otherwise due under this chapter for such year equal to fifty dollars for each return ... The
  credit allowed under this section shall not exceed the tax otherwise due."

Conditions: Ohio resident (household `resident` not false) - modelled; resident of a taxing school district
(`schoolDistrict` given, `schoolDistrictResident` default true) - input; the district's rate (`ohSchoolDistrictRateBp`,
basis points; the district rate table was not reachable: tax.ohio.gov rate page 404, The Finder 404) - input; tax
base type (`schoolTaxBase` = "traditional" (default) or "earnedIncome") - input; part-year residence
(`schoolDistrictIncome`, the taxable income received while resident; default the full-year base) - input; age 65 or
older - modelled from adults' ages; estates - not modelled (households only). MAGI and the exemptions are those of the
Ohio income tax module (UsGlobal/StatePitUsb2b.lean, ohCompute); MAGI includes the business income deduction added
back (5747.01 (A) (31) via ohCompute). Net earnings from self-employment: IRC 1402(a) including the (a) (12)
deduction (92.35 %). In force 2025 and 2026.

## Part 2: Ohio 2026 real property, CAUV, and public utility tangible personal property rules (uso48, 4 Dec 2026)
Official primary sources read (fetched 2026-12-04):
1. Ohio Department of Taxation (ODT) FY 2025 Annual Report
   URL: https://dam.assets.ohio.gov/image/upload/v1768508046/tax.ohio.gov/communications/publications/annual_reports/2025annualreport.pdf
   SHA256: 49c261c2b0f2b30da5616c1b02c5ed085a2224b3bd0f393ae30eb79dcb5cc9ac (pp. 125-135)
2. ODT Homestead Means Testing FAQ (official TY 2025 & TY 2026 indexed amounts)
   URL: https://tax.ohio.gov/help-center/faqs/real-property-tax-homestead-means-testing
   SHA256: 4fdf55761a00e5bd810caae4934ed26063cfde139001a4cfdcb9d6a03c84235a
3. ODT Property Tax Guide (Revised January 2025)
   URL: https://dam.assets.ohio.gov/image/upload/tax.ohio.gov/documents/Ohio_Department_of_Taxation_Property_Tax_Guide.pdf
   SHA256: 2854b79c9cb2cd0b3716de278a8b6e16dd703b00df6acb5c14d780fad2617bca
4. ODT CAUV Official Page (https://tax.ohio.gov/government/real-state/cauv) & Form DTE 105A
   SHA256: 6fbb23ecbce5b0f043ebaf67b781311e765fcf1750cb57822b467ebb7d150a2f / 17de61e24742580a738c75400992e1280672622e107e722ccd08987d486469e0

Provisions (tax year 2026 only; all levies local — no state real property levy since 1968):
- R.C. 5713.03, 5715.01: "The taxable value is 35 percent of true (market) value, except for certain land devoted
  exclusively to agricultural use." (ODT FY 2025 Annual Report, p. 130.)
- R.C. 319.301 (H.B. 920 tax reduction factors & 20-mill floor): "Each year, the department calculates effective tax
  rates based on tax reduction factors that eliminate the effect of a change in the valuation of existing real property
  on certain voted taxes... real property is divided into two classes: Class I for residential and agricultural property
  and Class II for all other real property... if tax reduction factors would reduce the effective tax rate of fixed-rate
  levies for current expenses of a school district below 20 mills on property in either class, the reduction factors are
  adjusted to yield a minimum of 20 effective mills. Districts that levy less than 20 mills do not automatically reach
  this 20 mill floor... The reduction factors of joint vocational school districts are adjusted in a similar manner to
  yield a minimum of two effective mills on each class of real property." (ODT FY 2025 Annual Report, p. 131.)
  Conditions: inside unvoted millage (`insideMills`, `schoolInsideMills`) not reduced [modelled]; voted fixed-rate mills
  (`votedSchoolMills`, `votedOtherMills`, `jvsdMills`) reduced by carryover value ratio or `reductionFactorPct`
  [modelled]; 20-mill school floor & 2-mill JVSD floor [modelled]; emergency/substitute fixed-sum levies [not modelled].
- R.C. 319.302 (10% Non-Business Credit): "limited the 10 percent credit to all real property not intended primarily for
  use in a business activity... These two credits do not apply to new local levies or replacement local levies passed
  after Sept. 29, 2013; they will continue to apply only to existing and renewed levies." (ODT FY 2025 Annual Report, p. 131.)
  Conditions: Class I non-business realty [input/modelled]; pre-Sept. 29, 2013 qualifying/renewed levy share
  (`qualifyingLevySharePct`, default 100%, or `post2013Mills`) [input].
- R.C. 323.152(B) (2.5% Owner-Occupancy Credit): "a 2.5 percent credit, called the owner occupancy credit, of real
  property taxes has been available to homesteads - meaning a dwelling plus up to one acre occupied by the homeowner...
  do not apply to new local levies or replacement local levies passed after Sept. 29, 2013" (ODT FY 2025 Annual Report, p. 131.)
  Conditions: owner-occupied homestead (`ownerOccupied`) [input]; pre-Sept. 29, 2013 qualifying/renewed levy share [input].
- R.C. 323.152(A)(1) (2026 Senior/Disabled Homestead Exemption): "Reduction Amount for TY 2026 Real Property:
  Low-income senior citizen or disabled Ohioan (excluding a disabled veteran): $29,700"; "Income Threshold for TY 2026
  Real Property: $41,000" (ODT Homestead Means Testing FAQ). Shields $29,700 true value ($10,395 taxable value at 35%).
  Conditions: age >= 65 OR permanently/totally disabled OR surviving spouse >= 59 [modelled/input]; owner-occupied
  principal residence [input]; Ohio MAGI <= $41,000 (or pre-2014 grandfathered) [modelled/input].
- R.C. 323.152(A)(2) (2026 Enhanced Disabled Veteran / Fallen Officer Surviving Spouse Homestead Exemption):
  "Disabled veteran or the surviving spouse of a public service officer killed in the line of duty: TY 2026 Real
  Property $59,400." "There are no income requirements" (ODT Homestead Means Testing FAQ). Shields $59,400 true value
  ($20,790 taxable value at 35%).
  Conditions: 100% service-connected disabled veteran (or surviving spouse) OR surviving spouse of public service officer
  killed in line of duty [input]; owner-occupied principal residence [input]; no income limit [modelled].
- R.C. 5713.30-5713.36 (CAUV Farmland Valuation & 3-Year Recoupment): "10 acres or more must be devoted to commercial
  agricultural use; or under 10 acres must be devoted to commercial agricultural use and produce an average yearly gross
  income of at least $2,500... when land that is valued according to its commercial agricultural use is converted to a
  different use, a charge is assessed on the land in an amount equal to the difference in the amount of tax levied on
  the converted land during the three tax years immediately preceding the year in which the conversion occurs."
  (ODT FY 2025 Annual Report, p. 132.)
  Conditions: 3-year commercial ag use + >=10 acres or ($2,500 avg gross income) [input/modelled]; CAUV value input
  (`cauvValue` or `farmlandAcres * cauvPerAcre`) [input]; conversion recoupment (`cauvConverted`, `prior3YrTaxSavings`) [modelled/input].
- R.C. 5727.111 (Public Utility Tangible Personal Property): "Public utility personal property is the only personal
  property remaining subject to taxation in Ohio... These total rates, or gross tax rates, apply to personal property."
  Listing percentages (ODT FY 2025 Annual Report, pp. 125-127): electric T&D / energy conversion 85%, electric production/other
  24%; energy production 24%, other 85%; rural electric T&D / energy conversion 50%, other 25%; heating & pipeline 88%;
  natural gas & water transportation 25%; waterworks 25% (pre-2017 property 88%). General business TPP: 0% (repealed).
  Conditions: utility type & property class (`entityType`, `publicUtilityType`, `utilityPropertyClass`, `pre2017Property`)
  [input]; gross local millage (`grossMills`/`localMills`) [input].
-/
namespace UsGlobal.OhSchoolDistrict
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def hr (g : CanonGlobal) : Json := g.household.raw
def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

/-- 5748.01 (E) (1) (b) / (E) (2) (2026): wages plus IRC 1402(a) net earnings from self-employment, at most MAGI. -/
def earnedBase (wages se magi : Int) : Int :=
  min (pos magi) (pos wages + pos (divR .down (se * 9235) 10000))

/-- 5748.06: $50 per return for a taxpayer 65 or older, at most the tax. -/
def seniorCredit (senior : Bool) (tax : Int) : Int := if senior then min 50 (pos tax) else 0

def sdCharges (g : CanonGlobal) : List Charge :=
  let h := hr g
  if !(g.year == 2025 || g.year == 2026) then [] else
  if strField h "usState" != "OH" || !has h "schoolDistrict" then [] else
  if (h.getObjValD "resident") == Json.bool false || (h.getObjValD "schoolDistrictResident") == Json.bool false then [] else
  if !has h "ohSchoolDistrictRateBp" then [] else
  let bp := pos (intField h "ohSchoolDistrictRateBp")
  if bp == 0 then [] else
  match UsGlobal.StatePitB2.ohCompute g with
  | none => []
  | some r =>
    let earned := strField h "schoolTaxBase" == "earnedIncome"
    let wages := isum (g.household.adults.map (·.wages))
    let se := isum (g.household.adults.map (·.selfEmployment))
    let full := if earned then earnedBase wages se r.magi else pos (r.magi - r.exemption)
    let base := if has h "schoolDistrictIncome" then min full (pos (intField h "schoolDistrictIncome")) else full
    let filers := if g.household.married then g.household.adults.take 2 else g.household.adults.take 1
    let tax := divR .halfUp (base * bp) 10000
    let cr := seniorCredit (filers.any (fun a => a.age ≥ 65)) tax
    [charge .pit "Ohio school district income tax" base id (fun x => divR .halfUp (x * bp) 10000)
      (credit := cr) (level := .local)
      (statute := s!"R.C. 5748.01 (E) ({if earned then "(1) (b) / 2026 (2) earned income: wages + IRC 1402(a) net earnings" else "(1) (a) traditional: MAGI " ++ toString r.magi ++ " less exemptions " ++ toString r.exemption}), (F), (G) (school district income {base}); district {strField h "schoolDistrict"} rate {bp} bp (5748.02 resolution; input); 5748.06 senior credit {cr}; {g.year}")]

def family : Family :=
  { name := "1320 US Ohio school district income tax", covers := [.pit], run := fun _ g _ => sdCharges g }

/-! ## Part 2: Ohio 2026 property tax rules (real property, H.B. 920, rollbacks, homestead, CAUV, PU TPP) -/

/-- Parse a JSON number (int or float) scaled by 10^4 (e.g., 52.44 mills -> 524400). -/
def numE4? (j : Json) (k : String) : Option Int :=
  match j.getObjVal? k with
  | .ok (.num n) =>
    let e := n.exponent
    if e ≤ 4 then some (n.mantissa * (10 ^ (4 - e)))
    else some (divR .halfUp n.mantissa (10 ^ (e - 4)))
  | _ => none

def numE4 (j : Json) (k : String) (d : Int := 0) : Int :=
  (numE4? j k).getD d

def boolVal (j : Json) (k : String) (d : Bool := false) : Bool :=
  match j.getObjVal? k with
  | .ok (.bool b) => b
  | _ => d

/-- R.C. 5715.01: 35% assessment ratio on true (or CAUV) value. -/
def ohTaxableValue (trueVal : Int) : Int := divR .halfUp (pos trueVal * 35) 100

/-- R.C. 319.301 (H.B. 920): compute effective millage (scaled x 10^4, so 1 mill = 10000) from inside mills,
voted school mills (with 20-mill floor for current-expense levies, capped at gross school mills if < 20),
JVSD mills (with 2-mill floor, capped at gross JVSD mills if < 2), other voted mills, and carryover ratio / reduction factor. -/
def hb920EffectiveMillsE4 (insideE4 schoolInsideE4 votedSchoolE4 jvsdE4 votedOtherE4 keepNum keepDen : Int) : Int :=
  let den := if keepDen > 0 then keepDen else 1
  let num := min den (pos keepNum)
  let nonSchoolInside := pos (insideE4 - schoolInsideE4)
  let redSchool := schoolInsideE4 + divR .halfUp (pos votedSchoolE4 * num) den
  let schoolGross := schoolInsideE4 + pos votedSchoolE4
  let schoolFloor := min schoolGross 200000 -- 20 mills = 200000 in E4
  let effSchool := max redSchool schoolFloor
  let redJvsd := divR .halfUp (pos jvsdE4 * num) den
  let jvsdFloor := min (pos jvsdE4) 20000 -- 2 mills = 20000 in E4
  let effJvsd := max redJvsd jvsdFloor
  let effOther := divR .halfUp (pos votedOtherE4 * num) den
  nonSchoolInside + effSchool + effJvsd + effOther

/-- Tax in whole dollars for taxable value `tv` at `millsE4` (1 mill = 10^4; 1 mill = 1/1000 of tv -> divide by 10^7). -/
def taxAtMills (tv millsE4 : Int) : Int :=
  divR .halfUp (pos tv * pos millsE4) 10000000

/-- Net tax on taxable value `tv` after R.C. 319.302 (10% non-business) and R.C. 323.152(B) (2.5% owner-occupancy)
credits on `qualMillsE4` (pre-Sept. 29, 2013 & renewed levies). Returns `(gross, nonBusCr, ownerOccCr, net)`. -/
def realTaxWithRollbacks (tv effMillsE4 qualMillsE4 : Int) (nonBusiness ownerOcc : Bool) : Int × Int × Int × Int :=
  let gross := taxAtMills tv effMillsE4
  let qualTax := taxAtMills tv (min effMillsE4 (pos qualMillsE4))
  let nbCr := if nonBusiness then divR .halfUp (qualTax * 10) 100 else 0
  let ooCr := if ownerOcc then divR .halfUp (qualTax * 25) 1000 else 0
  let net := pos (gross - nbCr - ooCr)
  (gross, nbCr, ooCr, net)

/-- R.C. 323.152(A) (TY 2026): exempt true value ($59,400 enhanced disabled veteran / fallen officer surviving spouse,
no income limit; $29,700 standard senior 65+ / permanently disabled / surviving spouse 59+ with Ohio MAGI <= $41,000
or pre-2014 grandfathered). -/
def homesteadExemptTrue2026 (ownerOcc enhanced seniorOrDisabled grandfathered : Bool) (ohioMagi : Int) : Int :=
  if !ownerOcc then 0
  else if enhanced then 59400
  else if seniorOrDisabled && (grandfathered || ohioMagi ≤ 41000) then 29700
  else 0

/-- R.C. 5713.31: CAUV farmland qualification (10+ acres commercial ag, OR <10 acres with >= $2,500 avg gross income). -/
def cauvQualifies (explicitQualified : Bool) (acres grossIncome : Int) : Bool :=
  explicitQualified || acres ≥ 10 || (acres > 0 && grossIncome ≥ 2500)

/-- R.C. 5727.111: Public utility tangible personal property assessment percentage (whole percent, 0-100).
General business TPP is repealed (0%). -/
def puTppAssessmentPct (isPublicUtility : Bool) (utilType propClass : String) (pre2017 : Bool) : Int :=
  if !isPublicUtility then 0
  else
    let ut := utilType.toLower
    let pc := propClass.toLower
    if ut == "electric" || ut == "" then
      if pc == "production" || pc == "other" then 24 else 85
    else if ut == "energy" then
      if pc == "production" then 24 else 85
    else if ut == "ruralelectric" || ut == "rural_electric" then
      if pc == "other" || pc == "production" then 25 else 50
    else if ut == "heating" || ut == "pipeline" then 88
    else if ut == "waterworks" then
      if pre2017 then 88 else 25
    else if ut == "naturalgas" || ut == "natural_gas" || ut == "watertransportation" || ut == "water_transportation" then 25
    else 85

def ohRealPropertyCharges (g : CanonGlobal) (o : Json) : List Charge :=
  let hasReal := has o "homeMarketValue" || has o "realPropertyMarketValue" || has o "farmlandAcres" || has o "cauvValue" || has o "cauvQualified"
  if !hasReal then [] else
  let isClassII := strField o "propertyClass" == "II" || strField o "propertyClass" == "commercial" || boolVal o "businessUse" false
  let ownerOcc := boolVal o "ownerOccupied" (boolVal o "homestead" false)
  let residential := boolVal o "residentialProperty" (ownerOcc || (!isClassII && has o "homeMarketValue"))
  let acres := pos (intField o "farmlandAcres")
  let farmInc := pos (intField o "farmGrossIncome")
  let cauvQual := cauvQualifies (boolVal o "cauvQualified" false) acres farmInc
  let cauvConv := boolVal o "cauvConverted" false
  let nonBusiness := !isClassII && (residential || ownerOcc || cauvQual || boolVal o "nonBusinessProperty" false)
  let marketVal :=
    if has o "homeMarketValue" then pos (intField o "homeMarketValue")
    else if has o "realPropertyMarketValue" then pos (intField o "realPropertyMarketValue")
    else if has o "marketValue" then pos (intField o "marketValue")
    else 0
  let cauvVal :=
    if has o "cauvValue" then pos (intField o "cauvValue")
    else if acres > 0 && has o "cauvPerAcre" then acres * pos (intField o "cauvPerAcre")
    else if cauvQual && marketVal == 0 && acres > 0 then acres * 2000 -- fallback only if neither marketVal nor cauvValue given
    else marketVal
  let useCauv := cauvQual && !cauvConv && (has o "cauvValue" || has o "cauvPerAcre" || marketVal == 0)
  let assessedTrue := if useCauv then cauvVal else marketVal
  if assessedTrue ≤ 0 then [] else
  let tv := ohTaxableValue assessedTrue
  -- Effective millage (mills x 10^4): either H.B. 920 component breakdown, explicit effectiveMills / localMills / localRatePct,
  -- or ODT FY 2025 Annual Report p. 130 statewide average effective rate (Class I: 52.44 mills; Class II: 66.69 mills).
  let hasHb920 := has o "insideMills" || has o "votedSchoolMills" || has o "votedOtherMills" || has o "jvsdMills" || has o "schoolInsideMills"
  let effMillsE4 :=
    if hasHb920 then
      let ins := numE4 o "insideMills" 0
      let schIns := numE4 o "schoolInsideMills" 0
      let votSch := numE4 o "votedSchoolMills" 0
      let jvsd := numE4 o "jvsdMills" 0
      let votOth := numE4 o "votedOtherMills" 0
      let (kNum, kDen) :=
        if has o "reductionFactorPct" then
          let rfE4 := min 1000000 (pos (numE4 o "reductionFactorPct" 0))
          (1000000 - rfE4, 1000000)
        else if has o "carryoverPriorValue" && has o "carryoverCurrentValue" && intField o "carryoverCurrentValue" > 0 then
          (pos (intField o "carryoverPriorValue"), intField o "carryoverCurrentValue")
        else (1, 1)
      hb920EffectiveMillsE4 ins schIns votSch jvsd votOth kNum kDen
    else if has o "effectiveMills" then pos (numE4 o "effectiveMills" 0)
    else if has o "localMills" then pos (numE4 o "localMills" 0)
    else if has o "localRatePct" then pos (numE4 o "localRatePct" 0) * 10
    else if isClassII then 666900 else 524400
  let qualMillsE4 :=
    if has o "post2013Mills" then pos (effMillsE4 - pos (numE4 o "post2013Mills" 0))
    else
      let shareE4 := min 1000000 (pos (numE4 o "qualifyingLevySharePct" 1000000))
      divR .halfUp (effMillsE4 * shareE4) 1000000
  let (gross, nbCr, ooCr, netBeforeHs) := realTaxWithRollbacks tv effMillsE4 qualMillsE4 nonBusiness ownerOcc
  -- Homestead Exemption (R.C. 323.152(A), TY 2026)
  let enhanced := boolVal o "disabledVeteran100Pct" false || boolVal o "fallenOfficerSurvivingSpouse" false
  let adultAge := match g.household.adults with | a :: _ => a.age | [] => 0
  let ageVal := if has o "age" then intField o "age" else adultAge
  let seniorOrDis := ageVal ≥ 65 || boolVal o "permanentlyDisabled" false || boolVal o "survivingSpouseAge59Plus" false
  let grandfathered := boolVal o "grandfatheredPre2014" false
  let hsOwnerOcc := if has o "ownerOccupied" || has o "homestead" then ownerOcc else (enhanced || seniorOrDis)
  let ohioMagi :=
    if has o "ohioMagi" then intField o "ohioMagi"
    else if has o "ohioAgi" then intField o "ohioAgi"
    else
      let hh := g.household
      isum (hh.adults.map (fun a => a.wages + a.selfEmployment + a.pension)) +
        hh.interest + hh.dividends + hh.capitalGains + hh.rentalIncome
  let exemptTrue := homesteadExemptTrue2026 hsOwnerOcc enhanced seniorOrDis grandfathered ohioMagi
  let exemptTv := min tv (ohTaxableValue exemptTrue)
  let remTv := pos (tv - exemptTv)
  let (_, _, _, netAfterHs) := realTaxWithRollbacks remTv effMillsE4 qualMillsE4 nonBusiness ownerOcc
  let hsCr := pos (netBeforeHs - netAfterHs)
  let totalCr := nbCr + ooCr + hsCr
  let mainCharge :=
    charge .propertyRecurrent "Ohio real property tax" tv id (fun x => taxAtMills x effMillsE4)
      (credit := totalCr) (level := .local)
      (statute := s!"R.C. 5715.01 (35% taxable value {tv} on {if useCauv then "CAUV " else "true "}value {assessedTrue}); R.C. 319.301 (eff mills {effMillsE4}/10000); R.C. 319.302 10% non-business cr {nbCr}; R.C. 323.152(B) 2.5% owner-occ cr {ooCr}; R.C. 323.152(A) 2026 homestead cr {hsCr} (exempt true {exemptTrue}); 2026")
  -- R.C. 5713.34 CAUV 3-year recoupment charge on conversion to non-agricultural use
  let recoupCharges :=
    if cauvQual && cauvConv then
      let recoupAmt :=
        if has o "prior3YrTaxSavings" then pos (intField o "prior3YrTaxSavings")
        else
          let tvMkt := ohTaxableValue marketVal
          let tvCauv := ohTaxableValue cauvVal
          let (_, _, _, netMkt) := realTaxWithRollbacks tvMkt effMillsE4 qualMillsE4 (!isClassII) false
          let (_, _, _, netCauv) := realTaxWithRollbacks tvCauv effMillsE4 qualMillsE4 (!isClassII) false
          3 * pos (netMkt - netCauv)
      [charge .propertyRecurrent "Ohio CAUV property tax recoupment (3-year)" recoupAmt id id
        (level := .local)
        (statute := s!"R.C. 5713.34 (CAUV conversion recoupment = 3 preceding tax years' tax savings: {recoupAmt}); 2026")]
    else []
  mainCharge :: recoupCharges

def ohPuTppCharges (o : Json) : List Charge :=
  let hasTpp := has o "tangiblePersonalProperty" || strField o "entityType" == "publicUtility" || has o "publicUtilityType"
  if !hasTpp then [] else
  let trueVal := pos (intField o "tangiblePersonalProperty")
  if trueVal ≤ 0 then [] else
  let isPu := strField o "entityType" == "publicUtility" || has o "publicUtilityType"
  let utilType := strField o "publicUtilityType"
  let propClass := strField o "utilityPropertyClass"
  let pre2017 := boolVal o "pre2017Property" false
  let pct := puTppAssessmentPct isPu utilType propClass pre2017
  let tv := divR .halfUp (trueVal * pct) 100
  -- Public utility TPP uses gross millage (H.B. 920 reduction factors do not apply); default Class II gross 100.7 mills (ODT FY 2025 Annual Report p. 130)
  let grossMillsE4 :=
    if has o "grossMills" then pos (numE4 o "grossMills" 0)
    else if has o "localMills" then pos (numE4 o "localMills" 0)
    else if has o "localRatePct" then pos (numE4 o "localRatePct" 0) * 10
    else 1007000
  [charge .propertyRecurrent "Ohio public utility tangible personal property tax" tv id
    (fun x => taxAtMills x grossMillsE4) (level := .local)
    (statute := s!"R.C. 5727.111 (publicUtility={isPu}, type={utilType}, class={propClass}, assessment {pct}% -> taxable {tv}; general business TPP repealed R.C. 5711.22); gross mills {grossMillsE4}/10000 (no R.C. 319.301 reduction); 2026")]

def ohPropertyCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let h := g.household.raw
  let c := g.raw.getObjValD "company"
  let hObj := if has h "ohProperty" then h.getObjValD "ohProperty" else h
  let hReal := if strField h "usState" == "OH" || strField hObj "usState" == "OH" then ohRealPropertyCharges g hObj else []
  let hTpp := if g.entity != .company && (strField h "usState" == "OH" || strField hObj "usState" == "OH") then ohPuTppCharges hObj else []
  let cObj := if has c "ohProperty" then c.getObjValD "ohProperty" else c
  let cTpp := if g.entity == .company && (strField c "usState" == "OH" || strField cObj "usState" == "OH") then ohPuTppCharges cObj else []
  hReal ++ hTpp ++ cTpp

def ohPropertyFamily : Family :=
  { name := "4100 US Ohio 2026 property tax rules (H.B. 920, rollbacks, homestead, CAUV, PU TPP)",
    covers := [.propertyRecurrent],
    run := fun _ g _ => ohPropertyCharges g }

def families : List Family := [family, ohPropertyFamily]

#guard earnedBase 50000 0 80000 == 50000
#guard earnedBase 0 150000 150000 == 138525
#guard seniorCredit true 30 == 30
#guard seniorCredit true 600 == 50
#guard ohTaxableValue 250000 == 87500
#guard hb920EffectiveMillsE4 100000 40000 360000 0 200000 200000 500000 == 340000 -- 6 + max(18.4, 20) + 8 = 34 mills
#guard hb920EffectiveMillsE4 40000 40000 140000 0 0 200000 500000 == 180000 -- 18 gross school mills -> floor capped at 18 mills
#guard (realTaxWithRollbacks 87500 600000 600000 true false).2.2.2 == 4725 -- 10% non-business credit only
#guard (realTaxWithRollbacks 87500 600000 600000 true true).2.2.2 == 4594 -- 10% + 2.5% rollbacks
#guard homesteadExemptTrue2026 true false true false 35000 == 29700
#guard homesteadExemptTrue2026 true false true false 42000 == 0
#guard homesteadExemptTrue2026 true true false false 120000 == 59400
#guard puTppAssessmentPct true "electric" "td" false == 85
#guard puTppAssessmentPct true "electric" "production" false == 24
#guard puTppAssessmentPct true "pipeline" "" false == 88
#guard puTppAssessmentPct true "naturalGas" "" false == 25
#guard puTppAssessmentPct true "waterworks" "" true == 88
#guard puTppAssessmentPct false "generalBusiness" "" false == 0
end UsGlobal.OhSchoolDistrict
