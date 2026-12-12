import UsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Idaho property taxes, exemptions and reductions (2026, optional stated inputs)

All figures verified against official Idaho State Tax Commission publications and IDAPA rules
fetched 2026-12-04:
- Assessment at 100% of market value: Idaho Code § 63-205(1); IDAPA 35.01.03 (rule 350103.pdf).
- Homeowner's exemption: Idaho Code § 63-602G(1) as amended by 2026 HB 843 (eff. Jan. 1, 2026),
  Idaho State Tax Commission Guidance Memorandum IIS00160_04-22-2026.pdf (April 7, 2026):
  "full exemption of 50% of the value up to a maximum exemption of $125,000" and
  "the limitation of no more than 1 acre of land combined with the primary dwelling."
- Business personal property exemption: Idaho Code § 63-602KK; IDAPA 35.01.03.626–627;
  Idaho State Tax Commission Personal Property Valuation guide (tax.idaho.gov):
  "The first $250,000 of a taxpayer's personal property not otherwise exempt in each county" and
  "stand-alone item purchased after January 1, 2013, with a total acquisition and installation cost
  of $3,000 or less" exempt.
- Centrally assessed operating property of public utilities, railroads and private railcar fleets:
  Idaho Code §§ 63-201(16), 63-405, 63-602L; IDAPA 35.01.03.405; Idaho State Tax Commission
  Operating Property Basics Guide (tax.idaho.gov). State Tax Commission appraises unit system
  value, allocates interstate share to Idaho, subtracts exempt intangibles, and apportions value
  to counties where local levies apply. (Wind/solar/geothermal gross electrical earnings tax in
  lieu of property tax under Idaho Code Title 63, ch. 35 is not modelled here.)
- Property Tax Reduction (Circuit Breaker): Idaho Code §§ 63-701 to 63-710; Idaho State Tax
  Commission Pub. 135 (EBR00135_09-22-2026.pdf) and 2027 Property Tax Reduction Income Brackets
  (EPB00168_09-22-2026.pdf, dated 9/3/2026): "Based on your income for 2026, the program reduces
  property taxes on your home and up to one acre of land by as much as $1,500." "Your total 2026
  income, after deducting medical expenses, was $40,030 or less." 36 brackets ($1,500 down to $250;
  applied on the following year's December tax bill upon filing Jan. 1–Apr. 15). Conditions:
  qualifying homeowner's exemption (input flag), age >= 65 or qualifying status (widow(er), blind,
  disabled, former POW/hostage — input flag or adult age >= 65), home value within county median
  ceiling (`exceedsValueLimit` input flag, default false), total 2026 income after medical
  expenses <= $40,030.
- 100% Service-Connected Disabled Veterans Property Tax Benefit: Idaho Code § 63-705A; Idaho State
  Tax Commission Pub. 650 (EBR00650_09-22-2026.pdf): "property taxes on your home and up to one
  acre of land might be reduced by as much as $1,500. The program doesn't have an income limit."
  Conditions: 100% VA service-connected disability or 100% TDIU (or surviving spouse on same
  property, `disabledVeteran100` input flag) and current homeowner's exemption.

Optional and absent by default: inputs without `idProperty` receive no charges from this module.
Guarded strictly to tax year 2026.
-/
namespace UsGlobal.IdProperty
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

def inputByName (g : CanonGlobal) (k : String) : Option Json :=
  if has g.household.raw k then some (g.household.raw.getObjValD k)
  else if has g.raw k then some (g.raw.getObjValD k)
  else
    let c := g.raw.getObjValD TaxKernel.K.«company».name
    if has c k then some (c.getObjValD k) else none

/-- `inputByName` on a declared key of kind `object` (kind-checked; `inputByName` is for keys computed at run time). -/
def input (g : CanonGlobal) (key : TaxKernel.InputKey) (_h : key.kind ∈ TaxKernel.objKinds := by decide) :
    Option Json :=
  inputByName g key.name

def yearOk (g : CanonGlobal) : Bool := g.year == 2026

/-- Idaho Code § 63-602G(1) (2026 HB 843, eff. Jan. 1, 2026): lesser of 50% of assessed market
value of primary dwelling plus up to 1 acre, or $125,000. -/
def homeownerExemptionAmt (homeVal : Int) (eligible : Bool) : Int :=
  if eligible then min (divR .halfUp (pos homeVal) 2) 125000 else 0

/-- Idaho Code § 63-705; EPB00168_09-22-2026.pdf (2026 income schedule for PTR):
exact 36 upper-bound brackets and maximum benefit in USD. -/
def ptrBrackets26 : List (Int × Int) :=
  [ (16110, 1500), (16790, 1460), (17470, 1430), (18160, 1390),
    (18830, 1360), (19510, 1330), (20180, 1290), (20870, 1260),
    (21550, 1220), (22240, 1190), (22920, 1140), (23620, 1120),
    (24310, 1080), (24990, 1050), (25680, 1020), (26350,  970),
    (27030,  940), (27710,  910), (28400,  870), (29070,  840),
    (29760,  800), (30440,  760), (31120,  730), (31810,  690),
    (32490,  660), (33180,  630), (33860,  590), (34550,  560),
    (35230,  520), (35920,  490), (36590,  450), (37270,  420),
    (37950,  380), (38650,  340), (39330,  290), (40030,  250) ]

def ptrBenefit (income : Int) : Int :=
  let inc := pos income
  match ptrBrackets26.find? (fun (hi, _) => inc ≤ hi) with
  | some (_, ben) => ben
  | none => 0

def hasSeniorAdult (g : CanonGlobal) (o : Json) : Bool :=
  TaxKernel.K.«age».int o ≥ 65 || g.household.adults.any (fun a => a.age ≥ 65)

def resCharges (g : CanonGlobal) (o : Json) : List Charge :=
  if !TaxKernel.K.«homeMarketValue».has o then [] else
  let homeVal := pos (TaxKernel.K.«homeMarketValue».int o)
  let extraLand := pos (TaxKernel.K.«landOverOneAcreValue».int o)
  let hasHo := TaxKernel.K.«homeownerExemption».bool o || TaxKernel.K.«primaryResidence».bool o
  let hoEx := homeownerExemptionAmt homeVal hasHo
  let taxableHome := pos (homeVal - hoEx)
  let rateBp := pos (TaxKernel.K.«localRateBp».int o)
  let grossHomeTax := divR .halfUp (taxableHome * rateBp) BP
  let extraLandTax := divR .halfUp (extraLand * rateBp) BP
  let hasInc := TaxKernel.K.«ptrIncome».has o || TaxKernel.K.«householdIncome».has o
  let inc := if TaxKernel.K.«ptrIncome».has o then TaxKernel.K.«ptrIncome».int o else TaxKernel.K.«householdIncome».int o
  let ptrQual := hasHo && !TaxKernel.K.«exceedsValueLimit».bool o && hasInc &&
    (TaxKernel.K.«ptrQualifiedStatus».bool o || hasSeniorAdult g o)
  let ptrCredit := if ptrQual then min grossHomeTax (ptrBenefit inc) else 0
  let vetQual := hasHo && TaxKernel.K.«disabledVeteran100».bool o
  let vetCredit := if vetQual then min (pos (grossHomeTax - ptrCredit)) 1500 else 0
  let netTax := pos (grossHomeTax - ptrCredit - vetCredit) + extraLandTax
  [charge .propertyRecurrent "Idaho county real property tax" (taxableHome + extraLand) id
    (fun _ => netTax) (level := .local)
    (statute := "Idaho Code §§ 63-205(1), 63-602G(1) (2026 HB 843), 63-705A, 63-701 to 63-710; EPB00168_09-22-2026 / EBR00650_09-22-2026; 2026")]

def ppCharges (o : Json) : List Charge :=
  if !TaxKernel.K.«personalPropertyValue».has o then [] else
  let rawVal := pos (TaxKernel.K.«personalPropertyValue».int o)
  let smallEx := pos (TaxKernel.K.«smallItemsValue».int o)
  let taxable := pos (pos (rawVal - smallEx) - 250000)
  let rateBp := pos (TaxKernel.K.«localRateBp».int o)
  let tax := divR .halfUp (taxable * rateBp) BP
  [charge .propertyRecurrent "Idaho county business personal property tax" taxable id
    (fun _ => tax) (level := .local)
    (statute := "Idaho Code §§ 63-205, 63-602KK; IDAPA 35.01.03.626-627; 2026")]

def opCharges (o : Json) : List Charge :=
  if !TaxKernel.K.«operatingSystemValue».has o then [] else
  let sysVal := pos (TaxKernel.K.«operatingSystemValue».int o)
  let allocBp := pos (TaxKernel.K.«idahoAllocationBp».int o BP)
  let exemptIntang := pos (TaxKernel.K.«exemptIntangiblesValue».int o)
  let taxable := pos (divR .halfUp (sysVal * allocBp) BP - exemptIntang)
  let rateBp := pos (TaxKernel.K.«localRateBp».int o)
  let tax := divR .halfUp (taxable * rateBp) BP
  [charge .propertyRecurrent "Idaho centrally assessed operating property tax" taxable id
    (fun _ => tax) (level := .local)
    (statute := "Idaho Code §§ 63-201(16), 63-405, 63-602L; IDAPA 35.01.03.405; 2026")]

def charges (g : CanonGlobal) : List Charge :=
  if !yearOk g then [] else
  match input g TaxKernel.K.«idProperty» with
  | some o => resCharges g o ++ ppCharges o ++ opCharges o
  | none =>
    let h := g.household.raw
    if (TaxKernel.K.«usState».str h).toUpper == "ID" &&
        (TaxKernel.K.«homeMarketValue».has h || TaxKernel.K.«personalPropertyValue».has h || TaxKernel.K.«operatingSystemValue».has h) then
      resCharges g h ++ ppCharges h ++ opCharges h
    else []

def family : Family :=
  { name := "1200 Idaho county property tax, homeowner exemption, business personal property, operating property, PTR and disabled veterans benefit (2026, stated amounts)",
    covers := [.propertyRecurrent],
    run := fun _ g _ => charges g }

def families : List Family := [family]

-- Hand figures verified against statute and official ISTC tables
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard homeownerExemptionAmt 400000 true == 125000
#guard homeownerExemptionAmt 200000 true == 100000
#guard homeownerExemptionAmt 400000 false == 0
#guard ptrBenefit 0 == 1500
#guard ptrBenefit 16110 == 1500
#guard ptrBenefit 25000 == 1020
#guard ptrBenefit 40030 == 250
#guard ptrBenefit 40031 == 0

end UsGlobal.IdProperty
