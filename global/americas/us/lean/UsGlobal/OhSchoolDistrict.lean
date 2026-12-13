import UsGlobal.StatePitUsb2b
import TaxKernel.Keys
import TaxKernel.KeyRead
/-!
# Ohio school district income tax (usbaws1, 30 Nov 2026) and Ohio 2026 property tax rules (uso48, 4 Dec 2026)

## Part 1: Ohio school district income tax (usbaws1, 30 Nov 2026)
Official text read (codes.ohio.gov timed out from the build server; read through an archived copy of codes.ohio.gov,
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
older - modelled from adults' ages; estates (2025 only, traditional base only, R.C. 5748.01 (E)(2), (F)(2); repealed for TY 2026 by H.B. 96) - modelled when `taxpayerType == "estate"` with `estateIncome` (or `taxableIncome`) and `ohSchoolDistrictRateBp` (verified from an archived copy of codes.ohio.gov R.C. 5748.01 as in force 2025-06-01 and ODT FY 2025 Annual Report). MAGI and the exemptions are those of the
Ohio income tax module (UsGlobal/StatePitUsb2b.lean, ohCompute); MAGI includes the business income deduction added
back (5747.01 (A) (31) via ohCompute). Net earnings from self-employment: IRC 1402(a) including the (a) (12)
deduction (92.35 %). In force 2025 and 2026.

## Part 2: Ohio 2026 real property, CAUV, and public utility tangible personal property rules (uso48, 4 Dec 2026)
Official primary sources read (fetched 2026-12-04; codes.ohio.gov timed out):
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
  if TaxKernel.K.«usState».str h != "OH" || !TaxKernel.K.«schoolDistrict».has h then [] else
  if (h.getObjValD TaxKernel.K.«resident».name) == Json.bool false || (h.getObjValD TaxKernel.K.«schoolDistrictResident».name) == Json.bool false then [] else
  if !TaxKernel.K.«ohSchoolDistrictRateBp».has h then [] else
  let bp := pos (TaxKernel.K.«ohSchoolDistrictRateBp».int h)
  if bp == 0 then [] else
  if TaxKernel.K.«taxpayerType».str h == "estate" then
    -- R.C. 5748.01 (E)(2), (F)(2) (2025 only; estate limb repealed for TY 2026 by H.B. 96, 136th G.A.):
    -- Traditional-base school district tax applies to estates of decedents domiciled in the district at death (Form SD 100E);
    -- base is estate taxable income under R.C. 5747.01(S). Earned-income-base districts do not tax estates.
    if g.year != 2025 then [] else
    if TaxKernel.K.«schoolTaxBase».str h == "earnedIncome" then [] else
    let base := if TaxKernel.K.«estateIncome».has h then pos (TaxKernel.K.«estateIncome».int h)
                else pos (TaxKernel.K.«taxableIncome».int h)
    if base == 0 then [] else
    [charge .pit "Ohio school district estate income tax" base id (fun x => divR .halfUp (x * bp) 10000)
      (level := .local)
      (statute := s!"R.C. 5748.01 (E)(2), (F)(2) (2025 traditional-base estate taxable income under R.C. 5747.01(S) {base}; district {TaxKernel.K.«schoolDistrict».str h} rate {bp} bp via ohSchoolDistrictRateBp; estate tax repealed for TY 2026 by H.B. 96); {g.year}")]
  else
  match UsGlobal.StatePitB2.ohCompute g with
  | none => []
  | some r =>
    let earned := TaxKernel.K.«schoolTaxBase».str h == "earnedIncome"
    let wages := isum (g.household.adults.map (·.wages))
    let se := isum (g.household.adults.map (·.selfEmployment))
    let full := if earned then earnedBase wages se r.magi else pos (r.magi - r.exemption)
    let base := if TaxKernel.K.«schoolDistrictIncome».has h then min full (pos (TaxKernel.K.«schoolDistrictIncome».int h)) else full
    let filers := if g.household.married then g.household.adults.take 2 else g.household.adults.take 1
    let tax := divR .halfUp (base * bp) 10000
    let cr := seniorCredit (filers.any (fun a => a.age ≥ 65)) tax
    [charge .pit "Ohio school district income tax" base id (fun x => divR .halfUp (x * bp) 10000)
      (credit := cr) (level := .local)
      (statute := s!"R.C. 5748.01 (E) ({if earned then "(1) (b) / 2026 (2) earned income: wages + IRC 1402(a) net earnings" else "(1) (a) traditional: MAGI " ++ toString r.magi ++ " less exemptions " ++ toString r.exemption}), (F), (G) (school district income {base}); district {TaxKernel.K.«schoolDistrict».str h} rate {bp} bp (5748.02 resolution; input); 5748.06 senior credit {cr}; {g.year}")]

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
  let hasReal := TaxKernel.K.«homeMarketValue».has o || TaxKernel.K.«realPropertyMarketValue».has o || TaxKernel.K.«farmlandAcres».has o || TaxKernel.K.«cauvValue».has o || TaxKernel.K.«cauvQualified».has o
  if !hasReal then [] else
  let isClassII := TaxKernel.K.«propertyClass».str o == "II" || TaxKernel.K.«propertyClass».str o == "commercial" || boolVal o "businessUse" false
  let ownerOcc := boolVal o "ownerOccupied" (boolVal o "homestead" false)
  let residential := boolVal o "residentialProperty" (ownerOcc || (!isClassII && TaxKernel.K.«homeMarketValue».has o))
  let acres := pos (TaxKernel.K.«farmlandAcres».int o)
  let farmInc := pos (TaxKernel.K.«farmGrossIncome».int o)
  let cauvQual := cauvQualifies (boolVal o "cauvQualified" false) acres farmInc
  let cauvConv := boolVal o "cauvConverted" false
  let nonBusiness := !isClassII && (residential || ownerOcc || cauvQual || boolVal o "nonBusinessProperty" false)
  let marketVal :=
    if TaxKernel.K.«homeMarketValue».has o then pos (TaxKernel.K.«homeMarketValue».int o)
    else if TaxKernel.K.«realPropertyMarketValue».has o then pos (TaxKernel.K.«realPropertyMarketValue».int o)
    else if TaxKernel.K.«marketValue».has o then pos (TaxKernel.K.«marketValue».int o)
    else 0
  let cauvVal :=
    if TaxKernel.K.«cauvValue».has o then pos (TaxKernel.K.«cauvValue».int o)
    else if acres > 0 && TaxKernel.K.«cauvPerAcre».has o then acres * pos (TaxKernel.K.«cauvPerAcre».int o)
    else if cauvQual && marketVal == 0 && acres > 0 then acres * 2000 -- fallback only if neither marketVal nor cauvValue given
    else marketVal
  let useCauv := cauvQual && !cauvConv && (TaxKernel.K.«cauvValue».has o || TaxKernel.K.«cauvPerAcre».has o || marketVal == 0)
  let assessedTrue := if useCauv then cauvVal else marketVal
  if assessedTrue ≤ 0 then [] else
  let tv := ohTaxableValue assessedTrue
  -- Effective millage (mills x 10^4): either H.B. 920 component breakdown, explicit effectiveMills / localMills / localRatePct,
  -- or ODT FY 2025 Annual Report p. 130 statewide average effective rate (Class I: 52.44 mills; Class II: 66.69 mills).
  let hasHb920 := TaxKernel.K.«insideMills».has o || TaxKernel.K.«votedSchoolMills».has o || TaxKernel.K.«votedOtherMills».has o || TaxKernel.K.«jvsdMills».has o || TaxKernel.K.«schoolInsideMills».has o
  let effMillsE4 :=
    if hasHb920 then
      let ins := numE4 o "insideMills" 0
      let schIns := numE4 o "schoolInsideMills" 0
      let votSch := numE4 o "votedSchoolMills" 0
      let jvsd := numE4 o "jvsdMills" 0
      let votOth := numE4 o "votedOtherMills" 0
      let (kNum, kDen) :=
        if TaxKernel.K.«reductionFactorPct».has o then
          let rfE4 := min 1000000 (pos (numE4 o "reductionFactorPct" 0))
          (1000000 - rfE4, 1000000)
        else if TaxKernel.K.«carryoverPriorValue».has o && TaxKernel.K.«carryoverCurrentValue».has o && TaxKernel.K.«carryoverCurrentValue».int o > 0 then
          (pos (TaxKernel.K.«carryoverPriorValue».int o), TaxKernel.K.«carryoverCurrentValue».int o)
        else (1, 1)
      hb920EffectiveMillsE4 ins schIns votSch jvsd votOth kNum kDen
    else if TaxKernel.K.«effectiveMills».has o then pos (numE4 o "effectiveMills" 0)
    else if TaxKernel.K.«localMills».has o then pos (numE4 o "localMills" 0)
    else if TaxKernel.K.«localRatePct».has o then pos (numE4 o "localRatePct" 0) * 10
    else if isClassII then 666900 else 524400
  let qualMillsE4 :=
    if TaxKernel.K.«post2013Mills».has o then pos (effMillsE4 - pos (numE4 o "post2013Mills" 0))
    else
      let shareE4 := min 1000000 (pos (numE4 o "qualifyingLevySharePct" 1000000))
      divR .halfUp (effMillsE4 * shareE4) 1000000
  let (gross, nbCr, ooCr, netBeforeHs) := realTaxWithRollbacks tv effMillsE4 qualMillsE4 nonBusiness ownerOcc
  -- Homestead Exemption (R.C. 323.152(A), TY 2026)
  let enhanced := boolVal o "disabledVeteran100Pct" false || boolVal o "fallenOfficerSurvivingSpouse" false
  let adultAge := match g.household.adults with | a :: _ => a.age | [] => 0
  let ageVal := if TaxKernel.K.«age».has o then TaxKernel.K.«age».int o else adultAge
  let seniorOrDis := ageVal ≥ 65 || boolVal o "permanentlyDisabled" false || boolVal o "survivingSpouseAge59Plus" false
  let grandfathered := boolVal o "grandfatheredPre2014" false
  let hsOwnerOcc := if TaxKernel.K.«ownerOccupied».has o || TaxKernel.K.«homestead».has o then ownerOcc else (enhanced || seniorOrDis)
  let ohioMagi :=
    if TaxKernel.K.«ohioMagi».has o then TaxKernel.K.«ohioMagi».int o
    else if TaxKernel.K.«ohioAgi».has o then TaxKernel.K.«ohioAgi».int o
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
        if TaxKernel.K.«prior3YrTaxSavings».has o then pos (TaxKernel.K.«prior3YrTaxSavings».int o)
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
  let hasTpp := TaxKernel.K.«tangiblePersonalProperty».has o || TaxKernel.K.«entityType».str o == "publicUtility" || TaxKernel.K.«publicUtilityType».has o
  if !hasTpp then [] else
  let trueVal := pos (TaxKernel.K.«tangiblePersonalProperty».int o)
  if trueVal ≤ 0 then [] else
  let isPu := TaxKernel.K.«entityType».str o == "publicUtility" || TaxKernel.K.«publicUtilityType».has o
  let utilType := TaxKernel.K.«publicUtilityType».str o
  let propClass := TaxKernel.K.«utilityPropertyClass».str o
  let pre2017 := boolVal o "pre2017Property" false
  let pct := puTppAssessmentPct isPu utilType propClass pre2017
  let tv := divR .halfUp (trueVal * pct) 100
  -- Public utility TPP uses gross millage (H.B. 920 reduction factors do not apply); default Class II gross 100.7 mills (ODT FY 2025 Annual Report p. 130)
  let grossMillsE4 :=
    if TaxKernel.K.«grossMills».has o then pos (numE4 o "grossMills" 0)
    else if TaxKernel.K.«localMills».has o then pos (numE4 o "localMills" 0)
    else if TaxKernel.K.«localRatePct».has o then pos (numE4 o "localRatePct" 0) * 10
    else 1007000
  [charge .propertyRecurrent "Ohio public utility tangible personal property tax" tv id
    (fun x => taxAtMills x grossMillsE4) (level := .local)
    (statute := s!"R.C. 5727.111 (publicUtility={isPu}, type={utilType}, class={propClass}, assessment {pct}% -> taxable {tv}; general business TPP repealed R.C. 5711.22); gross mills {grossMillsE4}/10000 (no R.C. 319.301 reduction); 2026")]

def ohPropertyCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let h := g.household.raw
  let c := g.raw.getObjValD TaxKernel.K.«company».name
  let hObj := if TaxKernel.K.«ohProperty».has h then h.getObjValD TaxKernel.K.«ohProperty».name else h
  let hReal := if TaxKernel.K.«usState».str h == "OH" || TaxKernel.K.«usState».str hObj == "OH" then ohRealPropertyCharges g hObj else []
  let hTpp := if g.entity != .company && (TaxKernel.K.«usState».str h == "OH" || TaxKernel.K.«usState».str hObj == "OH") then ohPuTppCharges hObj else []
  let cObj := if TaxKernel.K.«ohProperty».has c then c.getObjValD TaxKernel.K.«ohProperty».name else c
  let cTpp := if g.entity == .company && (TaxKernel.K.«usState».str c == "OH" || TaxKernel.K.«usState».str cObj == "OH") then ohPuTppCharges cObj else []
  hReal ++ hTpp ++ cTpp

def ohPropertyFamily : Family :=
  { name := "4100 US Ohio 2026 property tax rules (H.B. 920, rollbacks, homestead, CAUV, PU TPP)",
    covers := [.propertyRecurrent],
    run := fun _ g _ => ohPropertyCharges g }


/-! ## Part 3: Ohio 2026 school district income tax employer withholding and sales/use tax rules (uso67, 4 Dec 2026)


Official texts fetched & verified (2026-12-04):
- R.C. 5747.06 (Employer's duty to withhold tax, incl. Ch. 5748 SDIT): fetched via https://codes.ohio.gov/ohio-revised-code/section-5747.06
  ("every employer, including the state and its political subdivisions, maintaining an office or transacting business
  within this state and making payment of any compensation to an employee who is a taxpayer shall deduct and withhold
  from such compensation for each payroll period a tax ... substantially equivalent to the tax reasonably estimated
  to be due from the employee under this chapter and Chapter 5748. of the Revised Code").
  Statutory exclusions (A)(1)-(6): agricultural labor, domestic service, casual service <$300/quarter, foreign gov/intl org,
  newspaper delivery under age 18, non-cash non-business services [all 6 modelled].
  Conditions: OH employer nexus (`ohEmployerNexus`) [input], employee resides in taxing school district
  (`schoolDistrictResident`) [input], enacted district rate (`schoolDistrictRateBp`) [input], base type
  (`schoolTaxBase`: earnedIncome vs traditional with R.C. 5747.025 personal exemptions) [modelled].
- R.C. 5739.02(A)(1) (5.75% state sales tax), (B)(18)-(19), (B)(42)(a),(g),(q), (B)(48), (B)(55), (B)(56), (B)(60)-(62), (B)(64):
  fetched via https://codes.ohio.gov/ohio-revised-code/section-5739.02.
- R.C. 5739.021, 5739.023, 5739.026 (County & transit authority permissive sales/use taxes):
  ODT FY 2025 Annual Report, p. 139 (dam.assets.ohio.gov/.../2025annualreport.pdf):
  "counties the option of levying a sales tax of up to 1.00 percent for county general revenue, plus an additional tax
  of up to 0.50 percent ... R.C. 5739.026. ... counties other than those which have adopted a charter under Article X,
  Section 3 of the Ohio Constitution (Cuyahoga and Summit) may levy an additional 0.50 percent tax exclusively for ...
  a detention facility ... decreased by the amount the transit authority's rate exceeds 1.00 percent. ... Transit
  authorities are also authorized to levy additional permissive sales and use taxes at rates of 0.05 percent to 1.50
  percent, also in 0.05 percent increments. However, the transit authority rate cannot exceed 1.50 percent minus the
  amount by which the rate of the county in the territory of the transit authority levied pursuant to R.C. 5739.021
  exceeds 1.00 percent."
- 2026 Ohio Sales Tax Holiday (R.C. 5739.02(B)(55) vs (B)(64) / § 5739.41):
  ODT official announcement "Ohio Sales Tax Holiday 2026" (May 01, 2026, tax.ohio.gov):
  "In 2026, Ohio will host the standard back-to-school sales tax holiday of three days, starting 12:00 a.m. Friday,
  August 7th until 11:59 p.m. Sunday, August 9th. The exemption will apply to all items of clothing priced at $75 or
  less, school supplies priced at $20 or less, and school instructional materials priced at $20 or less. Note: There
  will be no expanded sales tax holiday on items $500 and under in 2026."
  Conditions: Aug 7-9, 2026 (`holidayPeriod`) [input], non-business (`!tradeOrBusiness`) [modelled], per-item price
  caps ($75 clothing, $20 school supplies/instructional materials) [modelled].
-/

/-- R.C. 5747.06(A) (2026): Ohio school district income tax employer withholding calculation. -/
def ohSditWithholdingCalc2026 (comp rateBp : Int) (ohNexus sdResident excluded traditional : Bool) (exemptions : Int) : Int × Int :=
  if !ohNexus || !sdResident || excluded || comp ≤ 0 || rateBp ≤ 0 then (0, 0)
  else
    let exDed :=
      if traditional && exemptions > 0 then pos exemptions * UsGlobal.StatePitB2.ohExemption 2026 comp
      else 0
    let base := pos (comp - exDed)
    let wh := divR .halfUp (base * pos rateBp) 10000
    (base, wh)

def ohSditWithholdingCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let h := g.household.raw
  let c := g.raw.getObjValD TaxKernel.K.«company».name
  let objOpt : Option Json :=
    if TaxKernel.K.«ohSditWithholding».has c then some (c.getObjValD TaxKernel.K.«ohSditWithholding».name)
    else if TaxKernel.K.«ohSditWithholding».has h then some (h.getObjValD TaxKernel.K.«ohSditWithholding».name)
    else none
  match objOpt with
  | none => []
  | some o =>
    let st :=
      if TaxKernel.K.«usState».str o != "" then TaxKernel.K.«usState».str o
      else if TaxKernel.K.«usState».str c != "" then TaxKernel.K.«usState».str c
      else TaxKernel.K.«usState».str h
    if st != "OH" then [] else
    let comp :=
      if TaxKernel.K.«compensation».has o then pos (TaxKernel.K.«compensation».int o)
      else if TaxKernel.K.«wages».has o then pos (TaxKernel.K.«wages».int o)
      else isum (g.household.adults.map (·.wages))
    let rateBp :=
      if TaxKernel.K.«schoolDistrictRateBp».has o then pos (TaxKernel.K.«schoolDistrictRateBp».int o)
      else pos (TaxKernel.K.«ohSchoolDistrictRateBp».int o)
    let ohNexus := boolVal o "ohEmployerNexus" true
    let sdResident := boolVal o "schoolDistrictResident" true
    let excluded :=
      boolVal o "agriculturalLabor" false ||
      boolVal o "domesticService" false ||
      boolVal o "casualServiceUnder300Quarter" false ||
      boolVal o "foreignGovOrIntlOrg" false ||
      boolVal o "newspaperDeliveryUnder18" false ||
      boolVal o "nonCashNonBusiness" false
    let traditional := TaxKernel.K.«schoolTaxBase».str o == "traditional"
    let exemptions := pos (TaxKernel.K.«exemptions».int o)
    let (base, wh) := ohSditWithholdingCalc2026 comp rateBp ohNexus sdResident excluded traditional exemptions
    let dist := TaxKernel.K.«schoolDistrict».str o
    [charge .payroll "Ohio school district income tax employer withholding" base id (fun _ => wh)
      (level := .local)
      (statute := s!"R.C. 5747.06(A) (employer duty to withhold Ch. 5748 SDIT; district {dist} rate {rateBp} bp; nexus={ohNexus}, sdResident={sdResident}, excluded={excluded}, traditional={traditional}, exemptions={exemptions}); 2026")]

def ohSditWithholdingFamily : Family :=
  { name := "1322 US Ohio school district income tax employer withholding", covers := [.payroll],
    run := fun _ g _ => ohSditWithholdingCharges g }

/-- Snap permissive rate (basis points) down to a statutory 0.05% (5 bp) multiple (R.C. 5739.021, 5739.023, 5739.026). -/
def ohSnap5Bp (bp : Int) : Int := (pos bp / 5) * 5

/-- Effective county & transit authority permissive sales/use tax rates (bp) enforcing R.C. 5739.021, 5739.023, 5739.026 caps
and the § 5739.021 / § 5739.023 interdependency (ODT FY 2025 Annual Report, p. 139). -/
def ohPermissiveRatesBp (countyPermBp countyGenBp countyAddBp countyDetBp county021Bp transitBp : Int)
    (hasBreakdown has021 charterCounty : Bool) : Int × Int :=
  let tRaw := min 150 (ohSnap5Bp transitBp)
  let tExcess := pos (tRaw - 100)
  let (effCounty, c021) :=
    if hasBreakdown then
      let cGen := min 100 (ohSnap5Bp countyGenBp)
      let cAdd := min 50 (ohSnap5Bp countyAddBp)
      let cDet := if charterCounty then 0 else min (pos (50 - tExcess)) (ohSnap5Bp countyDetBp)
      (cGen + cAdd + cDet, cGen + cDet)
    else
      let cRaw := min 150 (ohSnap5Bp countyPermBp)
      let c021v := if has021 then min 150 (ohSnap5Bp county021Bp) else min 100 cRaw
      (cRaw, c021v)
  let c021Excess := pos (c021 - 100)
  let effTransit := min (pos (150 - c021Excess)) tRaw
  (effCounty, effTransit)

/-- R.C. 5739.02(B) (2026): item-level Ohio sales and use tax exemption determination.
Enforces statutory conditions: (B)(18) Rx drugs/insulin/diabetic supplies/medical oxygen; (B)(19) prescribed DME/prosthetics/
mobility equipment; (B)(42)(a) raw materials excluding real property construction, (g) manufacturing equipment, (q) oil/gas
production; § 5739.01(E) resale; (B)(48) feminine hygiene; (B)(55) 2026 standard Aug 7-9 holiday ($75 clothing, $20 school
supplies/instructional materials, non-business only; NO $500 expanded § 5739.41 holiday in 2026 per ODT May 1, 2026 notice);
(B)(56) Rx Medicaid adult diapers from Medicaid provider; (B)(60)-(62) children's diapers, wipes/creams, car seats. -/
def ohItemExempt2026 (cat : String) (unitPrice : Int) (holidayPeriod tradeOrBusiness prescribed medicaidRecipient
    medicaidProvider realPropConst : Bool) : Bool :=
  match cat with
  | "rxDrugs" | "insulin" | "diabeticSupplies" | "medicalOxygen" => true
  | "prosthetics" | "dmeHomeUse" | "mobilityEquipment" => prescribed
  | "feminineHygiene" => true
  | "adultDiapers" => prescribed && medicaidRecipient && medicaidProvider
  | "childDiapers" | "childWipesCreams" | "childCarSeat" => true
  | "rawMaterials" => !realPropConst
  | "manufacturingEquipment" | "oilGasProduction" | "resale" => true
  | "clothing" => holidayPeriod && !tradeOrBusiness && unitPrice ≤ 75
  | "schoolSupplies" | "schoolInstructionalMaterial" => holidayPeriod && !tradeOrBusiness && unitPrice ≤ 20
  | _ => false

def ohItemTaxable (o item : Json) : Int :=
  let cat := TaxKernel.K.«category».str item
  let unitPrice :=
    if TaxKernel.K.«unitPrice».has item then pos (TaxKernel.K.«unitPrice».int item)
    else if TaxKernel.K.«price».has item then pos (TaxKernel.K.«price».int item)
    else pos (TaxKernel.K.«amount».int item)
  let qty := if TaxKernel.K.«qty».has item then max 1 (TaxKernel.K.«qty».int item) else 1
  let holiday := boolVal item "holidayPeriod" (boolVal o "holidayPeriod" false)
  let bus := boolVal item "tradeOrBusiness" (boolVal o "tradeOrBusiness" false)
  let rx := boolVal item "prescribed" (boolVal o "prescribed" false)
  let mRec := boolVal item "medicaidRecipient" (boolVal o "medicaidRecipient" false)
  let mProv := boolVal item "medicaidProvider" (boolVal o "medicaidProvider" false)
  let realC := boolVal item "realPropertyConstruction" (boolVal o "realPropertyConstruction" false)
  if ohItemExempt2026 cat unitPrice holiday bus rx mRec mProv realC then 0
  else unitPrice * qty

def ohSalesUseCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let h := g.household.raw
  let c := g.raw.getObjValD TaxKernel.K.«company».name
  let objOpt : Option Json :=
    if TaxKernel.K.«ohSalesUse».has h then some (h.getObjValD TaxKernel.K.«ohSalesUse».name)
    else if TaxKernel.K.«ohSalesUse».has c then some (c.getObjValD TaxKernel.K.«ohSalesUse».name)
    else none
  match objOpt with
  | none => []
  | some o =>
    let st :=
      if TaxKernel.K.«usState».str o != "" then TaxKernel.K.«usState».str o
      else if TaxKernel.K.«usState».str h != "" then TaxKernel.K.«usState».str h
      else TaxKernel.K.«usState».str c
    if st != "OH" then [] else
    let taxableBase :=
      match o.getObjVal? TaxKernel.K.«items».name with
      | .ok (.arr arr) => isum (arr.toList.map (ohItemTaxable o))
      | _ => ohItemTaxable o o
    let hasBreakdown := TaxKernel.K.«countyGeneralBp».has o || TaxKernel.K.«countyAdditionalBp».has o || TaxKernel.K.«countyDetentionBp».has o
    let (effCountyBp, effTransitBp) :=
      ohPermissiveRatesBp
        (TaxKernel.K.«countyPermissiveBp».int o)
        (TaxKernel.K.«countyGeneralBp».int o)
        (TaxKernel.K.«countyAdditionalBp».int o)
        (TaxKernel.K.«countyDetentionBp».int o)
        (TaxKernel.K.«county5739_021Bp».int o)
        (TaxKernel.K.«transitBp».int o)
        hasBreakdown
        (TaxKernel.K.«county5739_021Bp».has o)
        (boolVal o "charterCounty" false)
    let stateCharge :=
      charge .salesTax "Ohio state sales and use tax" taxableBase id (fun x => divR .halfUp (x * 575) 10000)
        (level := .state)
        (statute := s!"R.C. 5739.02(A)(1) (5.75% state sales/use tax on taxable base {taxableBase}; exemptions per R.C. 5739.02(B)(18)-(19),(42),(48),(55),(56),(60)-(62)); 2026")
    let countyCharges :=
      if effCountyBp > 0 then
        [charge .salesTax "Ohio county permissive sales and use tax" taxableBase id (fun x => divR .halfUp (x * effCountyBp) 10000)
          (level := .local)
          (statute := s!"R.C. 5739.021, 5739.026 (county permissive sales/use tax {effCountyBp} bp, 0.05% increments); 2026")]
      else []
    let transitCharges :=
      if effTransitBp > 0 then
        [charge .salesTax "Ohio transit authority permissive sales and use tax" taxableBase id (fun x => divR .halfUp (x * effTransitBp) 10000)
          (level := .local)
          (statute := s!"R.C. 5739.023 (transit authority permissive sales/use tax {effTransitBp} bp, capped at 1.50% minus county § 5739.021 excess over 1.00%); 2026")]
      else []
    stateCharge :: countyCharges ++ transitCharges

def ohSalesUseFamily : Family :=
  -- L033 (reviewer D4 2026-12-12): Ohio's sales and use tax (R.C. 5739.02, 5741.02, permissive 5739.021/.023) is a
  -- general sales tax on retail sales: OECD 5112, not 5111 (value added taxes, which the US cites absent); was [.vat]
  -- and its charges were booked under 5111.
  { name := "1323 US Ohio sales and use tax (permissive rates and exemptions)", covers := [.salesTax],
    run := fun _ g _ => ohSalesUseCharges g }

-- Unit checks (#guard) for 2026 Ohio SDIT employer withholding and sales/use tax rules
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ohSditWithholdingCalc2026 80000 100 true true false false 0 == (80000, 800)
#guard ohSditWithholdingCalc2026 80000 100 true true false true 2 == (75700, 757)
#guard ohSditWithholdingCalc2026 80000 100 true true true false 0 == (0, 0)
#guard ohPermissiveRatesBp 150 0 0 0 0 100 false false false == (150, 100)
#guard ohPermissiveRatesBp 0 100 50 50 0 125 true false false == (175, 125)
#guard ohPermissiveRatesBp 0 100 0 50 0 150 true false false == (100, 150)
#guard ohPermissiveRatesBp 150 0 0 0 125 150 false true false == (150, 125)
#guard ohItemExempt2026 "dmeHomeUse" 500 false false true false false false == true
#guard ohItemExempt2026 "dmeHomeUse" 500 false false false false false false == false
#guard ohItemExempt2026 "adultDiapers" 100 false false true true true false == true
#guard ohItemExempt2026 "adultDiapers" 100 false false true false true false == false
#guard ohItemExempt2026 "clothing" 75 true false false false false false == true
#guard ohItemExempt2026 "clothing" 76 true false false false false false == false
#guard ohItemExempt2026 "electronics" 400 true false false false false false == false
#guard ohItemExempt2026 "rawMaterials" 1000 false true false false false false == true
#guard ohItemExempt2026 "rawMaterials" 1000 false true false false false true == false


/-! ## Ohio Employer Unemployment Insurance Experience Rate Schedule (2026)
R.C. 4141.25 (A) (3), (B) (5), (B) (6): 38-tier reserve ratio contribution rate schedule
(6.5% at -20.0% or more negative down to 0.1% at +14.0% or more positive), plus mutualized
rate (0.1% to 0.5%, R.C. 4141.25 (B) (5)) and minimum safe level adjustment (R.C. 4141.25 (B) (6)).
Standard new-employer rate 2.7% (R.C. 4141.25 (A) (1)) when no reserve ratio is provided.
-/

/-- R.C. 4141.25 (A) (3): employer experience contribution rate in basis points (100 bp = 1.0%)
from reserve ratio percentage scaled by 10,000 (e.g. 14.0% = 140000, -20.0% = -200000). -/
def ohUiScheduleRateBp (ratioE4 : Int) : Int :=
  -- (a) Negative balance tiers
  if ratioE4 ≤ -200000 then 650
  else if ratioE4 ≤ -190000 then 640
  else if ratioE4 ≤ -170000 then 630
  else if ratioE4 ≤ -150000 then 620
  else if ratioE4 ≤ -130000 then 610
  else if ratioE4 ≤ -110000 then 600
  else if ratioE4 ≤ -90000 then 590
  else if ratioE4 ≤ -50000 then 570
  else if ratioE4 ≤ -40000 then 550
  else if ratioE4 ≤ -30000 then 530
  else if ratioE4 ≤ -20000 then 510
  else if ratioE4 ≤ -10000 then 490
  else if ratioE4 < 0 then 480
  -- (b) 0.0% or positive balance less than 1.0%
  else if ratioE4 < 10000 then 470
  -- (c) Positive balance tiers
  else if ratioE4 < 15000 then 460
  else if ratioE4 < 20000 then 450
  else if ratioE4 < 25000 then 430
  else if ratioE4 < 30000 then 400
  else if ratioE4 < 35000 then 380
  else if ratioE4 < 40000 then 350
  else if ratioE4 < 45000 then 330
  else if ratioE4 < 50000 then 300
  else if ratioE4 < 55000 then 280
  else if ratioE4 < 60000 then 250
  else if ratioE4 < 65000 then 220
  else if ratioE4 < 70000 then 200
  else if ratioE4 < 75000 then 180
  else if ratioE4 < 80000 then 160
  else if ratioE4 < 85000 then 140
  else if ratioE4 < 90000 then 130
  else if ratioE4 < 95000 then 110
  else if ratioE4 < 100000 then 100
  else if ratioE4 < 105000 then 90
  else if ratioE4 < 110000 then 70
  else if ratioE4 < 115000 then 60
  else if ratioE4 < 120000 then 50
  else if ratioE4 < 125000 then 40
  else if ratioE4 < 130000 then 30
  else if ratioE4 < 140000 then 20
  else 10

def ohEmployerUiCharges (g : CanonGlobal) : List Charge :=
  let o := hr g
  if g.year != 2026 || TaxKernel.K.«usState».str o != "OH" then []
  else
    let isEmp := boolVal o "employer" false
    let payroll := max 0 (TaxKernel.K.«uiPayroll».int o)
    if !isEmp || payroll ≤ 0 then []
    else
      let baseBp :=
        if TaxKernel.K.«uiReserveRatioPct».has o then ohUiScheduleRateBp (numE4 o "uiReserveRatioPct")
        else 270
      let mutBp :=
        if TaxKernel.K.«mutualizedRatePct».has o then max 0 (min 50 (divR .halfUp (numE4 o "mutualizedRatePct") 100))
        else 0
      let safeBp :=
        if TaxKernel.K.«safeLevelAdjPct».has o then divR .halfUp (numE4 o "safeLevelAdjPct") 100
        else 0
      let effBp := max 0 (baseBp + mutBp + safeBp)
      [charge .payroll "Ohio employer unemployment insurance" payroll id (fun x => divR .halfUp (x * effBp) 10000)
        (level := .state)
        (statute := s!"R.C. 4141.25 (A) (1), (A) (3), (B) (5)-(6) (experience rate {baseBp} bp + mutualized {mutBp} bp + safe-level {safeBp} bp = {effBp} bp on taxable UI payroll {payroll}); 2026")]

def ohEmployerUiFamily : Family :=
  { name := "1324 US Ohio employer unemployment insurance (experience rate schedule)", covers := [.payroll],
    run := fun _ g _ => ohEmployerUiCharges g }

/-! ## Ohio Employer PIT Withholding Remittance & Filing Frequency (2026)
R.C. 5747.06, 5747.07 (B) (1)-(4): employer withholding remittance and deposit schedule
(>$100,000 accumulated -> next banking day EFT; >=$84,000 lookback -> partial-weekly 3 banking
days EFT; >$2,000 -> monthly by 15th; <=$2,000 -> quarterly by last day of month after quarter).
-/

def ohWithholdingFrequency2026 (accumulated lookback annual : Int) : String :=
  if accumulated ≥ 100000 then "nextBankingDay"
  else if lookback ≥ 84000 then "partialWeekly"
  else if (if lookback > 0 then lookback else annual) > 2000 then "monthly"
  else "quarterly"

def ohEmployerPitWithholdingCharges (g : CanonGlobal) : List Charge :=
  let o := hr g
  if g.year != 2026 || TaxKernel.K.«usState».str o != "OH" then []
  else
    let isEmp := boolVal o "employer" false
    let annual := max 0 (TaxKernel.K.«annualWithholding».int o)
    let accum := max 0 (TaxKernel.K.«accumulatedWithholding».int o)
    let lookback := max 0 (TaxKernel.K.«lookbackWithholding».int o)
    let remit := if annual > 0 then annual else accum
    if !isEmp || remit ≤ 0 then []
    else
      let freq := ohWithholdingFrequency2026 accum lookback annual
      [charge .pit "Ohio employer income tax withholding" remit id id
        (level := .state)
        (statute := s!"R.C. 5747.06, 5747.07 (B) (1)-(4) (employer PIT withholding remittance {remit}, schedule={freq}); 2026")]

def ohEmployerPitWithholdingFamily : Family :=
  { name := "1325 US Ohio employer PIT withholding (remittance and schedule)", covers := [.pit],
    run := fun _ g _ => ohEmployerPitWithholdingCharges g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ohUiScheduleRateBp (-200000) == 650
#guard ohUiScheduleRateBp (-5000) == 480
#guard ohUiScheduleRateBp 0 == 470
#guard ohUiScheduleRateBp 140000 == 10
#guard ohWithholdingFrequency2026 150000 50000 50000 == "nextBankingDay"
#guard ohWithholdingFrequency2026 0 84000 84000 == "partialWeekly"
#guard ohWithholdingFrequency2026 0 0 20000 == "monthly"
#guard ohWithholdingFrequency2026 0 0 1500 == "quarterly"

def families : List Family := [family, ohPropertyFamily, ohSditWithholdingFamily, ohSalesUseFamily, ohEmployerUiFamily, ohEmployerPitWithholdingFamily]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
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
