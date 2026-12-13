import TaxKernel.Global2
import SrTax.Basic
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace SrGlobal.Assessment
open TaxKernel TaxKernel.Global Lean

def hasBusiness (g : CanonGlobal) : Bool :=
  g.entity == .household && (g.household.adults.any (·.selfEmployment != 0) ||
    g.incomes.any fun item => item.kind == .selfEmployment && item.amount != 0)

def otherFacts (obj : Json) (known : List String) : Bool :=
  match obj with
  | .obj fields => fields.toList.any fun (key, value) => !known.contains key &&
      (match value with
       | .null => false | .bool flag => flag | .num number => number.mantissa != 0
       | .str text => !text.isEmpty | .arr items => !items.isEmpty | .obj items => !items.isEmpty)
  | _ => false

def needsSettlement (g : CanonGlobal) (adult : Adult) (facts : Json) : Bool :=
  let household := g.household
  let residenceKeys := ["resident", "taxResident", "residentMonths", "yearsResident", "residenceCountry", "aovExemptArt19_2"]
  let personKeys := ["age", "selfEmployment", "wages", "pension", "national", "nationality"] ++ residenceKeys
  let householdKeys := ["id", "year", "country", "adults", "married", "children", "w5Contrib", "resident",
    "interest", "dividends", "rentalIncome", "capitalGains", "charitable", "pensionContributions"] ++ residenceKeys
  household.married || adult.wages != 0 || adult.pension != 0 ||
    household.interest != 0 || household.dividends != 0 || household.rentalIncome != 0 ||
    household.capitalGains != 0 || household.charitable != 0 || household.pensionContributions != 0 ||
    (g.incomes.any fun item => item.amount != 0 || item.withheld != 0) ||
    (g.disposals.any fun item => item.proceeds != 0 || item.cost != 0 || item.costs != 0) ||
    otherFacts facts personKeys || otherFacts household.raw householdKeys ||
    otherFacts g.raw (householdKeys ++ ["schema", "entity", "household", "assets", "incomes", "disposals", "consumption", "purchases"])

inductive AovScope where
  | ordinary | excluded | undetermined
  deriving BEq

def personalScope (facts : Json) : AovScope :=
  let months := (facts.getObjValD TaxKernel.K.«residentMonths».name).getInt?.toOption
  let country := TaxKernel.K.«residenceCountry».str facts
  let fiscalAway := ["resident", "taxResident"].any fun key => (facts.getObjValD key).getBool?.toOption == some false
  let disagree := (facts.getObjValD TaxKernel.K.«resident».name).getBool?.toOption.any fun resident =>
    (facts.getObjValD TaxKernel.K.«taxResident».name).getBool?.toOption.any (fun other => resident != other)
  let exempt := TaxKernel.K.«aovExemptArt19_2».bool facts
  let badFlag := ["aovExemptArt19_2", "resident", "taxResident"].any fun key =>
    (facts.getObjVal? key).toOption.any fun value => !value.getBool?.isOk
  if badFlag || disagree || ((facts.getObjVal? TaxKernel.K.«residentMonths».name).isOk && months.isNone) ||
    ((facts.getObjVal? TaxKernel.K.«residenceCountry».name).isOk && !(facts.getObjValD TaxKernel.K.«residenceCountry».name).getStr?.isOk) then .undetermined
  else if exempt then
    if TaxKernel.K.«national».bool facts || TaxKernel.K.«nationality».str facts == "SR" ||
      (facts.getObjVal? TaxKernel.K.«national».name).toOption.any (fun value => !value.getBool?.isOk) ||
      (facts.getObjVal? TaxKernel.K.«nationality».name).toOption.any (fun value => !value.getStr?.isOk) then .undetermined else .excluded
  else if months == some 0 && fiscalAway && country != "SR" then .excluded
  else if (months.isSome && months != some 12) || (country != "" && country != "SR") ||
    ((facts.getObjValD TaxKernel.K.«yearsResident».name).getInt?.toOption == some 0 && months != some 12) ||
    (fiscalAway && !(country == "SR" && months == some 12)) then .undetermined
  else .ordinary

def recordScope (person household line : Json) : AovScope := Id.run do
  let mut fields : List (String × Json) := []
  for key in ["resident", "taxResident", "residentMonths", "yearsResident", "residenceCountry"] do
    let values := [person, household, line].filterMap fun obj => (obj.getObjVal? key).toOption
    if let first :: rest := values then
      if !(rest.all (· == first)) then return .undetermined
      if key == "yearsResident" && !first.getInt?.toOption.any (· >= 0) then return .undetermined
      fields := (key, first) :: fields
  for key in ["national", "nationality", "aovExemptArt19_2"] do
    if let .ok value := person.getObjVal? key then fields := (key, value) :: fields
  if [household, line].any (fun obj => (obj.getObjVal? TaxKernel.K.«aovExemptArt19_2».name).toOption.any
      (fun value => value.getBool?.toOption != some false)) then return .undetermined
  return personalScope (Json.mkObj fields)

inductive BusinessAssessment where
  | none | unresolved | uncertainPerson | assessed (profit : Int)

def assessment (g : CanonGlobal) : BusinessAssessment :=
  if !hasBusiness g || !(g.household.bool? "w5Contrib").getD true then .none else
  match g.household.adults with
  | [adult] =>
    let facts := adultJson g 0
    let age := (facts.getObjValD TaxKernel.K.«age».name).getInt?.toOption
    if age.any (· >= 60) then .none else
    match recordScope facts g.household.raw g.raw with
    | .excluded => .none
    | .undetermined => .uncertainPerson
    | .ordinary =>
      if !age.any (· >= 0) then .uncertainPerson
      else if needsSettlement g adult facts then .unresolved
      else if 0 < adult.selfEmployment then .assessed adult.selfEmployment else .none
  | _ => .unresolved

def family : Family :=
  { name := "AOV premie op winst uit bedrijf of beroep", covers := [.sscSelf],
    run := fun _ g _ => match assessment g with
      | .assessed profit => [charge .sscSelf "AOV premie op zuiver inkomen" profit id
          (fun base => divR .down (4 * base) 100) (level := .social)
          (statute := "Wet Algemeen Oudedagsvoorzieningsfonds art. 19(1)-(2), 20(1)-(4): winst uit bedrijf of beroep; de leeftijd van 60 jaar nog niet heeft bereikt; 4% (vier procent) van de heffingsgrondslag")]
      | _ => [] }

def notices (g : CanonGlobal) (existing : List String) : List String :=
  let wealth := g.entity == .household && g.assets.any (·.value > 0)
  let previous := if wealth then existing.filter (fun note =>
    !(note.startsWith "Wealth taxes (4200):" || note.startsWith "4200 Vermogensbelasting:")) else existing
  let business := match assessment g with
    | .uncertainPerson => ["AOV (2300): personal scope is not determined; check age, full-year residence and any individual exemption (Wet AOV art. 19). No premium assessed."]
    | .unresolved => ["AOV (2300): annual net business income and settlement with any withheld premiums are not computed for these facts (Wet AOV arts. 19-20)."]
    | .assessed _ => ["AOV (2300) is assessed separately from the legacy payroll line: sole net business profit, ordinary full-year resident, no other deductions or prior premiums."]
    | .none => []
  previous ++ business ++ (if wealth then ["Vermogensbelasting (4200): net wealth at the start of liability, subject to residence, valuation and exemptions (Wet Vermogensbelasting 1944 arts. 1-15); current assessment parameters not established. No amount computed."] else [])

def invalidWageAge (facts : Json) : Bool :=
  match facts.getObjVal? TaxKernel.K.«age».name with
  | .error _ => false
  | .ok (.num number) => number.mantissa < 0 || number.mantissa % (10 : Int) ^ number.exponent != 0
  | .ok _ => true

def wageScopeFor (input : CanonGlobal) (household : HouseholdLine) (adult : Adult) (index : Nat) : AovScope :=
  let person := (TaxKernel.K.«adults».arr household.raw)[index]?.getD .null
  let invalidAge := invalidWageAge person
  if adult.wages <= 0 || (!invalidAge && adult.age >= 60) then .ordinary else
  let line := if input.entity == .household then input.raw else .null
  let scope := if household.adults.length == 1 then recordScope person household.raw line else
    let individual := recordScope person .null .null
    if individual != .excluded && recordScope .null household.raw line != .ordinary then .undetermined else individual
  if invalidAge && scope != .excluded then .undetermined else scope

def wageChange (input : CanonGlobal) (household : HouseholdLine) : Option Int :=
  if !(household.bool? "w5Contrib").getD true then some 0 else
  household.adults.zipIdx.foldlM (fun removed (adult, index) =>
    match wageScopeFor input household adult index with
    | .ordinary => some removed
    | .excluded => some (removed + SrTax.aov adult)
    | .undetermined => none) 0

def wageCitation : String := "Wet Algemeen Oudedagsvoorzieningsfonds art. 19(1)-(2), 20(1)-(2): 'de ingezetene van Suriname, al dan niet met de Surinaamse nationaliteit'; 'Niet premieplichtig zijn ingezetenen met een andere dan de Surinaamse nationaliteit, die'; '4% (vier procent) van de heffingsgrondslag'; Wet Loonbelasting arts. 8(2), 12(2)."

def wageLedger (model : GlobalModel) : Family :=
  { name := "AOV premie op zuiver loon", covers := [], run := fun args input _ =>
    if input.companyOnly then [] else
    let household := model.route input
    match wageChange input household with
    | none => []
    | some removed =>
      let prior := (model.pitCharges (model.pit args household)).filter (fun tax => tax.oecd == .sscEmployee)
      if removed == 0 then prior else prior.map fun tax =>
        flatCharge .sscEmployee tax.tax (tax.due - removed) (level := tax.level) (statute := wageCitation) }

def wageNotice (input : CanonGlobal) (household : HouseholdLine) : List String :=
  match wageChange input household with
  | none => if household.adults.zipIdx.any (fun (adult, index) => adult.wages > 0 &&
      invalidWageAge ((TaxKernel.K.«adults».arr household.raw)[index]?.getD .null)) then
      ["2100 wage AOV not computed: a wage earner's stated age is not a nonnegative whole number of years; personal liability under Wet AOV art. 19 is unresolved. The legacy PIT field uses its canonical age."]
    else ["2100 wage AOV not computed: full-year residence, wage attribution during a move, or the personal art. 19(2) determination is unresolved. The legacy PIT employeeSocial field assumes ordinary residence."]
  | some removed => if removed == 0 then [] else ["2100 wage AOV follows the individual scope of Wet AOV art. 19. The legacy PIT employeeSocial field is the unadjusted resident payroll calculation."]

/-- AOV on the rest of the pure income of a person liable through wages or profit (3 Dec 2026). Wet Algemeen
Oudedagsvoorzieningsfonds art. 19 (1): «Premieplichtig is de ingezetene van Suriname ... die ... winst uit bedrijf
of beroep of loon uit dienstbetrekking geniet en de leeftijd van 60 jaar nog niet heeft bereikt»; art. 20 (1)-(3):
«De grondslag van de heffing is het zuiver inkomen in de zin van de "Inkomstenbelasting 1922" en - ingeval
loonbelasting verschuldigd is - het zuiver loon», «4% (vier percent) van de heffingsgrondslag», levied by
withholding on the wage and by assessment. The premium on the wage and on the business profit is booked by the
other lines; this line books, for one adult under 60 with wages or profit, 4 % of the household's net rent
(`rentalIncome`), the part of the pure income the assessment adds. Other pure income is not added here. -/
def otherIncomeFamily : Family :=
  { name := "AOV premie op overig zuiver inkomen (aanslag)", covers := [.sscSelf],
    run := fun _ g _ =>
      if g.entity == .company || !(g.household.bool? "w5Contrib").getD true then [] else
      match g.household.adults with
      | [adult] =>
        let facts := adultJson g 0
        let age := (facts.getObjValD TaxKernel.K.«age».name).getInt?.toOption
        let rent := g.household.rentalIncome
        if age.any (· >= 60) || !age.any (· >= 0) || rent ≤ 0 || !(0 < adult.wages || 0 < adult.selfEmployment) then [] else
        match recordScope facts g.household.raw g.raw with
        | .ordinary => [charge .sscSelf "AOV premie op zuiver inkomen (huuropbrengst)" rent id
            (fun base => divR .down (4 * base) 100) (level := .social)
            (statute := "Wet Algemeen Oudedagsvoorzieningsfonds art. 19(1), 20(1)-(3): 4% van het zuiver inkomen; premieplichtig door loon of winst, jonger dan 60 jaar")]
        | _ => []
      | _ => [] }

def addAssessment (model : GlobalModel) : GlobalModel :=
  { model with
    pitCharges := fun result => (model.pitCharges result).filter (fun tax => tax.oecd != .sscEmployee)
    families := wageLedger model :: (model.families ++ [family, otherIncomeFamily])
    unsupported := fun args g => notices g (model.unsupported args g) ++ (if g.companyOnly then [] else wageNotice g (model.route g)) }

def dated (model : DatedModel) : DatedModel :=
  { model with base := addAssessment model.base, years := model.years.map addAssessment }

end SrGlobal.Assessment
