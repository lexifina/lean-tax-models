import MlTax.Params
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Mali 2025: impôt sur les traitements et salaires (ITS), IRF, IRVM

ITS (arts. 1-13): annual barème on wages and pensions (art. 2 1°: pensions are taxable), less the family reduction of
art. 11 (a percentage of the gross tax), less the two-point reduction of art. 12-A (reading in Params). Each earning
spouse is taxed separately with the married 10 %; the children's 2,5 % each go to the spouse who has them in charge
(reading: the higher earner; the spouses may share the children's rate by request).
W5 pattern A (2026-11-20): employee INPS contributions, assurance vieillesse 3,6 % and AMO 3,06 % of all remuneration
(no ceiling), reported; the 3,6 % pension retention is deducted under CGI art. 7 a) ("Les retenues faites par
l'employeur en vue de la constitution de pensions ou de retraites dans la limite de 4 % des salaires bruts"), the AMO
share is not (not a pension retention). Source: the INPS "Guide du cotisant" (inps.ml, PDF of 10 August 2013,
Internet Archive capture 2021-09-23; official secondary: the rate texts were not reached; `ml/law/w5/`): "Les taux de
cotisations par branche ... L'assurance maladie obligatoire : part de l'employeur 3,50% part du salarié 3,06% ...
Assurance vieillesse : part de l'employeur 3,4% part du salarié 3,6%"; base: Code de prévoyance sociale art. 187
"les cotisations sociales sont assises sur l'ensemble des rémunérations du salarié" (no ceiling stated). Later rate
changes after 2013 were not checked. `"w5Contrib": false` restores the pre-W5 model.
-/

namespace MlTax
open TaxKernel

/-- Family reduction rate of one taxpayer (art. 11). -/
def famRate (married : Bool) (kids : Int) : Int :=
  (if married then marriedRed else 0) + childRed * min kids maxChildren

/-- Art. 9-12-B: annual ITS of one taxpayer; `r` the reading of art. 12-A (default `effectiveRate`). -/
def its (married : Bool) (kids income : Int) (r : Art12AReading := .effectiveRate) : Int :=
  if income ≤ 0 then 0 else
  let t := divR .down (sched.ticks income) BP
  let afterFam := t - divR .down (t * famRate married kids) BP
  let reduced := match r with | .effectiveRate => income | .bandRates => pos (income - zeroBand)
  pos (afterFam - divR .down (reduced * twoPoints) BP)

/-- W5 pattern A: INPS salarié, vieillesse 3,6 % and AMO 3,06 % (INPS guide 2013), all remuneration. -/
def inpsVieillesseBp : Int := 360
def amoSalBp : Int := 306
def inpsPension (w : Int) : Int := divR .down (pos w * inpsVieillesseBp) BP
def amoSal (w : Int) : Int := divR .down (pos w * amoSalBp) BP
/- Art. 7 a): the pension retention is deductible up to 4 % of gross pay; 3,6 % is within it. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard inpsVieillesseBp ≤ 400 ∧ inpsPension 1000000 = 36000 ∧ amoSal 1000000 = 30600

/-- CGI arts. 70, 74: declared turnover in whole XOF, independent of the JSON decimal spelling. -/
private def wholeTurnover? (value : Lean.Json) : Option Int := do
  let number ← value.getNum?.toOption
  guard (number.mantissa >= 0)
  if number.mantissa == 0 then return 0
  let rec unscale (amount : Int) : Nat → Option Int
    | 0 => some amount
    | places + 1 => if amount % 10 == 0 then unscale (amount / 10) places else none
  unscale number.mantissa number.exponent

/-- National CGI, DGI 2017 consolidation, arts. 70–74 (carried to 2025 and 2026).
Art. 70: « moins de 50.000.000 FCFA de chiffre d’affaires annuel hors taxe, y compris celles disposant de
plusieurs établissements »; art. 71: « exonérées, pour la première année civile d’activité »; art. 74:
« le taux de l’impôt synthétique est fixé à 3 % ». Art. 73 keeps other income under its own rules.
Per adult, ordinary continuing trade or commercial services are the baseline. Art. 70(2)(b) excludes
« les conseils fiscaux, [...] les comptables agréés et experts-comptables agréés » and investment-code approvals.
`businessProfession` can identify a separate professional classification. `businessTurnover` is the annual declared total
excluding tax for all establishments when different from `selfEmployment`. A net income without turnover
does not establish the base. `realProfitRequired` also covers mandatory real status during art. 72 re-entry. -/
private def soleTradeTax (selfIncome : Int) (facts : Lean.Json) : Except String Int := do
  let field := fun (key : String) => (facts.getObjVal? key).toOption
  let text := fun (key fallback : String) => match field key with
    | none => fallback
    | some value => value.getStr?.toOption.getD ""
  let declared := field "businessTurnover"
  if selfIncome == 0 && declared.isNone then return 0
  let activity := text "businessActivity" "ordinaryTrade"
  let profession := text "businessProfession" "ordinary"
  if ["taxAdviser", "accreditedAccountant", "accreditedExpertAccountant"].any (fun kind => kind == activity || kind == profession) then
    throw "CGI art. 70(2)(b): excluded profession; real-profit assessment not computed"
  if !["ordinaryTrade", "services", "ordinaryServices"].contains activity || profession != "ordinary" then
    throw "business income: unclassified or non-ordinary activity requires its own assessment"
  let turnover ← match declared with
    | some value => match wholeTurnover? value with
      | some amount => pure amount
      | none => throw "businessTurnover: annual turnover excluding tax must be a nonnegative whole XOF amount"
    | none =>
      if selfIncome < 0 || text "selfEmploymentBasis" "grossReceipts" != "grossReceipts" then
        throw "business income: net income or a loss does not establish annual turnover excluding tax"
      else pure selfIncome
  if TaxKernel.K.«investmentCodeApproved».bool facts then
    throw "CGI arts. 70-72: investment-code approval; business profit tax not computed"
  if turnover >= 50000000 || TaxKernel.K.«realProfitElection».bool facts || TaxKernel.K.«realProfitRequired».bool facts then
    -- CGI art. 82 (individuals are assessed on their business profits), art. 85: « Le taux de l'impôt est fixé à
    -- 30 %. La base taxable est arrondie au millier de francs inférieurs »; art. 86: not below 1 % of the turnover
    -- excluding tax rounded down to the thousand, « dû même en cas de déficit »
    return max (divR .down (toMultiple .down 1000 (pos selfIncome) * 30) 100) (divR .down (toMultiple .down 1000 turnover) 100)
  if TaxKernel.K.«firstCalendarYearOfActivity».bool facts then return 0
  return divR .down (turnover * 3) 100

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (soleTradeTax 1000000 .null).toOption == some 30000
#guard (soleTradeTax 50000000 .null).toOption == some 15000000 -- real regime from 50 000 000: 30 % (art. 85); was `none` (not computed)

/-- CGI arts. 121–124: the canonical household aggregate denotes domestic long-held listed shares unless
further classified. Global detail events are additional disposals, not a breakdown of this amount. -/
private def capitalGainsKind (c : HouseholdLine) : String :=
  match c.raw.getObjVal? TaxKernel.K.«capitalGainsKind».name with
  | .error _ => "listedShares"
  | .ok (.str kind) => kind
  | .ok _ => "unknown"

/-- CGI arts. 121–124, 128–129: the household supplies the net gain on a private disposal for consideration.
Art. 123(2°): « cessions de parts ou actions d’OPCVM et de toute autre forme de placement collectif agréée
[...] effectuées par leurs adhérents »; `approvedCollectiveUnits` denotes a qualifying member disposal. -/
private def aggregateShareTax (c : HouseholdLine) : Except String Int := do
  if c.capitalGains == 0 then return 0
  let flag := fun (key : String) (fallback : Bool) => match c.raw.getObjVal? key with
    | .error _ => some fallback
    | .ok value => value.getBool?.toOption
  if flag "resident" true != some true || flag "capitalGainsProfessional" false != some false then
    throw "capitalGains: nonresident, professional or indeterminate private-disposal status; not assessed"
  match capitalGainsKind c with
  | "listedShares" | "unlistedShares" => return divR .down (pos c.capitalGains * shareGainRate) BP
  | "approvedCollectiveUnits" => return 0
  | _ => throw "capitalGains: asset outside the ordinary direct-share rate or unspecified; not assessed"

def out (c : HouseholdLine) : Out :=
  let w5 := (c.bool? "w5Contrib").getD true
  let kids : Int := c.childrenUnder childAgeLimit
  let married := c.married && c.adults.length == 2
  let inc := c.adults.map fun a => pos a.wages - (if w5 then inpsPension a.wages else 0) + pos a.pension
  let es := if w5 then sumInts (c.adults.map fun a => inpsPension a.wages + amoSal a.wages) else 0
  let top := inc.foldl max 0
  let idxTop := (inc.findIdx? (· == top)).getD 0
  let itsT := sumInts ((inc.zipIdx).map fun (x, i) => its married (if i == idxTop then kids else 0) x)
  let irf := divR .down (toMultiple .down 1000 (pos c.rentalIncome) * irfRate) BP
  let irvm := divR .down (pos c.dividends * dividendRate + pos c.interest * depositInterestRate) BP
  let shareResult := aggregateShareTax c
  let shareTax := shareResult.toOption.getD 0
  let shareDetail := if c.capitalGains == 0 then [] else [Out.d "shareGainTax" shareTax]
  let adultFacts := TaxKernel.K.«adults».arr c.raw
  let trades := c.adults.zipIdx.map fun (adult, idx) =>
    let facts : Lean.Json := adultFacts[idx]?.getD Lean.Json.null
    soleTradeTax (if facts == Lean.Json.null then adult.selfEmployment else TaxKernel.K.«selfEmployment».int facts) facts
  let businessTax := sumInts (trades.filterMap fun result => result.toOption)
  let businessNotes := trades.filterMap fun | .error message => some message | .ok _ => none
  let hasBusiness := c.adults.any (·.selfEmployment != 0) ||
    adultFacts.any (fun facts => (facts.getObjVal? TaxKernel.K.«businessTurnover».name).toOption.isSome)
  let businessDetail := if hasBusiness then
    [Out.d "syntheticTax" businessTax, Out.dStr "businessTaxNote" "CGI arts. 70-74 (DGI 2017 consolidation): per ordinary continuing trade or service business, annual declared turnover excluding tax across all establishments; other income assessed separately. selfEmployment denotes receipts unless businessTurnover is separately supplied or selfEmploymentBasis identifies net income."] else []
  let unsup :=
    ["CGI consolidation of 2017 (DGI online code): lois de finances 2018-2025 not reached; amounts may be stale",
     (if w5 then "employeeSocial: INPS 3,6 % + AMO 3,06 % from the INPS guide (2013, official secondary); 3,6 % deducted (art. 7 a))" else "employeeSocial: INPS and AMO employee contributions not modelled (rates not read); the art. 7 a) pension deduction not taken"),
     "art. 12-A two-point reduction read as 2 % of taxable income (wording ambiguous)"] ++
    (match shareResult with | .error message => [message] | .ok _ => []) ++
    businessNotes
  Out.make c "ML" "XOF" (itsT + irf + irvm + businessTax + shareTax) (employeeSocial := es)
    (detail := [Out.d "its" itsT, Out.d "irf" irf, Out.d "irvm" irvm, Out.d "taxableIncome" (sumInts inc),
                Out.dStr "note" "CGI Mali (DGI online code, 2017 consolidation): ITS art. 10 barème, art. 11 family reduction 10 % + 2,5 % per child, art. 12-A two points; IRF 12 %; IRVM 10 % / 9 %"] ++ businessDetail ++ shareDetail)
    (unsupported := unsup)

def country : Country :=
  { code := "ML", name := "Mali (ITS, IRF, IRVM)", currency := "XOF", year := "2025", compute := out }

end MlTax
