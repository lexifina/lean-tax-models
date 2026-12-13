import MeGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# ME 2025: Social family not reached (grade C)

* 2200 Employer social contributions and payroll taxes (Zakon o doprinosima za obavezno socijalno osiguranje (poslodavac)): tried not read in the P4 pass (no dated employer rates with quotes in the 1.x model or fetched texts); would unlock: the act's 2025 employer rates and ceilings (official consolidation or the 1.x model's parameters with quotes)


## 2200 Doprinosi na teret poslodavca (nezaposlenost 0,5 %, Fond rada 0,2 %; PIO 0 %) (gap pass, grade A)
Source: Službeni list Crne Gore 94/2024, 145/2021, Zakon o doprinosima, Zakon o Fondu rada (sluzbenilist.me); read from lexifina/montenegro-law `zakon/2024/373700, zakon/2007/334167, zakon/2020/320379` (commit f0da158b4, b826866e0, 7739b2677, in force 1.10.2024 / 2007 / 2020).
* 94/2024 čl. 1: pension and disability insurance "na teret poslodavca 0% i na teret osiguranika 10,0%" (from 1.10.2024)
* Zakon o doprinosima čl. 18: unemployment insurance 0,5 % on the employer (and 0,5 % on the employee)
* Zakon o Fondu rada čl. 14: 0,2 % on the employer; health contribution abolished from 1.1.2022 (145/2021)
* Hand check: wages 24 000 EUR: 120 + 48 = 168


2026 only. ZPDFL čl. 10(3), 12(2)(2), 16(4), 17: ‘15% od poreske osnovice’ on supplementary enterprise taxable profit. SSC čl. 4(23), 5(1)(16), 9(11), 15(2): ‘do 9.000,00 eura, 60%’, ‘do 15.000,00 eura, 100%’, ‘preko 15.000,00 eura, 150%’; ‘osiguranika 10,0%’. MONSTAT 8/2026: ‘Na nivou 2025. godine prosječna bruto zarada iznosila je 1 206 eura’. GPP-FL A3: ‘mjesečne osnovice množi sa brojem mjeseci rada’. Ordinary domestic assessment only; a separate later refund is not deducted.

Domestic Fund pension in the recipient’s own right: ZPDFL čl. 5(9), 37n(1)(1a),(3), 10(3), 46a, Sl. list CG 160/25 from 1 January 2026: ‘penzije ostvarene u skladu sa zakonom kojim se uređuju zarade državnih i javnih funkcionera’, ‘iznos bruto primanja’, ‘15% od poreske osnovice’. One national liability; the Fund withholds at payment. No pension contribution or prirez on this other receipt (local finance act čl. 8(3)). Does not establish the 2025 rate; see Government EPA 766, memorandum on art. 9.
-/

namespace MeGlobal.Social
open TaxKernel TaxKernel.Global

def gxc0 : Contribution := { name := "Doprinos za osiguranje od nezaposlenosti (poslodavac)", sched := Schedule.flat 50 }

-- provenance: property (well-formedness of the parameter record)
theorem gxc0_valid : TaxKernel.Contribution.wf gxc0 = true := by decide
def gxc1 : Contribution := { name := "Doprinos za Fond rada (poslodavac)", sched := Schedule.flat 20 }

-- provenance: property (well-formedness of the parameter record)
theorem gxc1_valid : TaxKernel.Contribution.wf gxc1 = true := by decide

def gxContribs : List (Contribution × Oecd × String) :=
  [(gxc0, .sscEmployer, "Zakon o doprinosima za obavezno socijalno osiguranje čl. 18: 0,5 % na teret poslodavca"),  (gxc1, .sscEmployer, "Zakon o Fondu rada čl. 14: 0,2 % na teret poslodavca")]

/-- On the household's wages: each adult, each contribution (borne by the employer). -/
def gxHouseholdCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).flatMap fun (a, i) =>
    gxContribs.map fun (c, o, st) =>
      charge o c.name a.wages id (fun x => c.amount x) (event := s!"adult {i + 1}") (level := .social)
        (bearer := .employer) (statute := st)

/-- On a company's payroll, spread evenly over its employees (ceilings per employee). -/
def gxCompanyCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let n : Int := max 1 (g.company.employees : Int)
  let avg := g.company.payroll / n
  gxContribs.map fun (c, o, st) =>
    charge o c.name g.company.payroll id (fun _ => n * c.amount avg) (event := "payroll") (level := .social)
      (statute := st)

def enterpriseRecord (adult : Lean.Json) : Option Lean.Json :=
  (adult.getObjVal? TaxKernel.K.«meSupplementaryEnterprise».name).toOption.filter (· != Lean.Json.null)

def nonnegativeWhole (record : Lean.Json) (key : String) : Option Int := do
  let value ← (record.getObjVal? key).toOption
  let integer ← value.getInt?.toOption
  guard (integer ≥ 0)
  return integer

def identifiedProfit (adult : Adult) (record : Lean.Json) : Option Int := do
  let profit ← nonnegativeWhole record "taxableProfit"
  guard (profit ≤ adult.selfEmployment)
  return profit

def knownLocality (household : HouseholdLine) : Bool :=
  let known := fun (record : Lean.Json) => ["municipality", "region"].all fun key =>
    !(record.getObjVal? key).isOk || ["Žabljak", "Zabljak"].contains (strField record key)
  known household.raw && (TaxKernel.K.«adults».arr household.raw).all known

def fundAward (record : Lean.Json) : Option Lean.Json :=
  (record.getObjVal? TaxKernel.K.«meFundPensionAward».name).toOption.filter (· != Lean.Json.null)

def awardGross (adult : Adult) (raw : Lean.Json) : Option Int := do
  let award ← fundAward raw
  guard (TaxKernel.K.«legalBasis».str award == "officialsPayActOwnRight")
  guard (!["resident", "taxResident"].any fun key => (raw.getObjVal? key).isOk && (raw.getObjVal? key).toOption != some (.bool true))
  guard (["residence", "residenceCountry"].all fun key => !(raw.getObjVal? key).isOk || strField raw key == "ME")
  guard (!(award.getObjVal? TaxKernel.K.«payerCountry».name).isOk || TaxKernel.K.«payerCountry».str award == "ME")
  let gross ← nonnegativeWhole award "gross"
  guard (gross ≤ adult.pension)
  return gross

def awardNotes (context : CanonGlobal) : List String :=
  if context.companyOnly then [] else
  let records := TaxKernel.K.«adults».arr context.household.raw
  context.household.adults.zipIdx.flatMap fun (adult, index) =>
    match records[index]? with
    | none => []
    | some raw => if (fundAward raw).isNone then [] else
      if (awardGross adult raw).isNone then [s!"1100 adult {index + 1}: domestic own-right Fund pension award, gross allocation or residence not established; special pension PIT not computed"] else
      if context.year != 2026 then [s!"1100 adult {index + 1}: Officials' Pay Act pension not exempt; prior-year rate not established (EPA 766, explanation to art. 9); amount not computed"] else []

def assessedPit (_args : List String) (household : HouseholdLine) : Lean.Json := Id.run do
  let records := TaxKernel.K.«adults».arr household.raw
  let hasEnterprise := records.any (fun adult => (enterpriseRecord adult).isSome)
  let assessed := household.adults.zipIdx.map fun (adult, index) => records[index]?.bind (awardGross adult)
  let hasAward := assessed.any Option.isSome
  if !hasEnterprise && !hasAward then return (MeTax.out household).toJson
  let selfParts := household.adults.zipIdx.map fun (adult, index) =>
    let assessed := records[index]?.bind enterpriseRecord
    let mainTax := fun profit => divR .halfUp (MeTax.annualSelfSchedule.ticks (pos profit * 100)) BP
    match assessed with
    | none => mainTax adult.selfEmployment
    | some record => match identifiedProfit adult record with
      | none => 0
      | some profit => mainTax (adult.selfEmployment - profit) + profit * 15
  let selfTax := sumInts selfParts
  let wages := sumInts (household.adults.map fun adult => MeTax.wageTaxC adult.wages)
  let other100 := (pos household.interest + pos household.dividends + pos household.capitalGains) * 100 + pos household.rentalIncome * 70 -- čl. 35 st. 2: 30 % standard expenses on rent (as MeTax.out)
  let national := wages + selfTax + divR .halfUp (other100 * MeTax.otherRate) BP
  let ordinary := MeTax.out household
  let partialPension := household.adults.zip assessed |>.any fun (adult, gross) => adult.pension != gross.getD 0
  let pensionCents := sumInts (assessed.filterMap id) * 15
  let notes := ordinary.unsupported.filter fun text =>
    !(hasEnterprise && text.startsWith "selfEmployment:") && !(hasAward && !partialPension && text.startsWith "pension:")
  let hasOrdinary := household.adults.zipIdx.any fun (adult, index) =>
    match records[index]?.bind enterpriseRecord with
    | none => adult.selfEmployment != 0
    | some item => (identifiedProfit adult item).any (· < adult.selfEmployment)
  let details := ordinary.detail.map fun item =>
    if item.1 == "selfEmploymentTax" then Out.d "selfEmploymentTax" (MeTax.toEur selfTax) else item
  let municipal := if knownLocality household then MeTax.toEur (divR .halfUp (national * MeTax.surtaxRate) BP) else 0
  let output : Out := { ordinary with
    incomeTax := MeTax.toEur (national + pensionCents)
    localIncomeTax := municipal
    detail := details ++ (if hasAward then [Out.d "fundPensionTax" (MeTax.toEur pensionCents)] else [])
    unsupported := notes ++ (if hasEnterprise && hasOrdinary then ["selfEmployment: contributions for primary business activity not computed"] else []) }
  return output.toJson

def enterpriseBaseCents (record : Lean.Json) : Option Int := do
  let turnover ← nonnegativeWhole record "turnoverCents"
  let worked ← nonnegativeWhole record "monthsWorked"
  guard (worked ≥ 1 && worked ≤ 12)
  let minimum : Int := 1206 * (if turnover ≤ 900000 then 60 else if turnover ≤ 1500000 then 100 else 150)
  if (record.getObjVal? TaxKernel.K.«higherMonthlyBaseCents».name).isOk then
    let elected ← nonnegativeWhole record "higherMonthlyBaseCents"
    guard (elected > minimum)
    return worked * elected
  return worked * minimum

def enterpriseFamily : Family :=
  { name := "2300 Doprinos za PIO po osnovu dopunske preduzetničke djelatnosti", covers := [.sscSelf],
    run := fun _ context _ => if context.year != 2026 || context.companyOnly then [] else
      ((TaxKernel.K.«adults».arr context.household.raw).toList.zipIdx).filterMap fun (adult, index) => do
        let record ← enterpriseRecord adult
        let annualBase ← enterpriseBaseCents record
        return charge .sscSelf "Doprinos za PIO po osnovu dopunske preduzetničke djelatnosti"
          (MeTax.toEur annualBase) id (fun _ => MeTax.toEur (divR .halfUp (annualBase * 10) 100))
          (event := s!"adult {index + 1}") (level := .social)
          (statute := "Zakon o doprinosima čl. 4(23), 5(1)(16), 9(11), 15(2), Sl. list CG 94/24 i 160/25; GPP-FL dodatak A3; MONSTAT 8/2026") }

def enterpriseNotes (context : CanonGlobal) : List String :=
  if context.companyOnly then [] else
  let records := TaxKernel.K.«adults».arr context.household.raw
  let localNote := if context.year == 2026 && (records.any (fun adult => (enterpriseRecord adult).isSome) || context.household.adults.zipIdx.any (fun (adult, index) => (records[index]?.bind (awardGross adult)).isSome)) && !knownLocality context.household then ["1100 municipal surtax: municipality other than the Žabljak model default or mixed municipalities; not computed"] else []
  localNote ++ context.household.adults.zipIdx.flatMap fun (adult, index) =>
    match records[index]?.bind enterpriseRecord with
    | none => []
    | some record =>
      if context.year != 2026 then [s!"adult {index + 1}: supplementary enterprise status in Sl. list CG 160/25 applies from 1 January 2026; prior-year class not established"] else
      (if (identifiedProfit adult record).isNone then [s!"1100 adult {index + 1}: supplementary taxable profit and allocation within selfEmployment not established; business PIT not computed for this adult"] else []) ++
      (if (enterpriseBaseCents record).isNone then [s!"2300 adult {index + 1}: supplementary turnover, months worked or elected monthly base not established; pension contribution not computed"] else [])

set_option linter.unusedVariables false in
/-- 2 Dec 2026. Zakon o doprinosima za obavezno socijalno osiguranje čl. 5(1)(12), 9(7),
15(2), 18(2) (Sl. list CG 62/2013 čl. 1, 94/2024 čl. 1): an entrepreneur taxed on actual income pays the pension
contribution (10 %) and the unemployment contribution (1 %) on a monthly base set by turnover: "do 9.000,00 eura, 60%
prosječne mjesečne zarade u Crnoj Gori", to 15.000,00 eura 100 %, above 150 % (the same bands the owner read for čl.
9(11), ENTERPRISE_REVIEW.md); the average gross wage of the previous year is 1 083 EUR for 2025 and 1 206 EUR for 2026
(MONSTAT). Computed for an adult whose only earned income is `selfEmployment` (a registered primary trade of twelve
months; the amount is taken as the turnover): an adult who also has wages or a pension is not classified here
(supplementary enterprise: `meSupplementaryEnterprise`; occasional services: no contribution base). -/
def primaryTraderCharges (g : CanonGlobal) : List Charge :=
  if g.companyOnly || (g.year != 2025 && g.year != 2026) then [] else
  let records := TaxKernel.K.«adults».arr g.household.raw
  g.household.adults.zipIdx.flatMap fun (a, i) =>
    -- key adults[].meSelfEmploymentClass (X-6b4ec3f9, X-1875f1d1): "primary" states a registered primary trade beside
    -- wages (čl. 9(7): "Kada osiguranik ostvaruje prihode po više različitih osnova ... doprinos ... obračunava se i
    -- plaća po svim tim osnovima"); "occasional" states services with no trade and no contribution base.
    let cls := (((records[i]?).getD Lean.Json.null).getObjValAs? String "meSelfEmploymentClass").toOption.getD ""
    if a.selfEmployment ≤ 0 || cls == "occasional" || cls == "supplementary" || (cls != "primary" && (a.wages != 0 || a.pension != 0)) ||
        ((records[i]?).bind enterpriseRecord).isSome then [] else
    let avg : Int := if g.year == 2025 then 1083 else 1206
    let pct : Int := if a.selfEmployment ≤ 9000 then 60 else if a.selfEmployment ≤ 15000 then 100 else 150
    let baseCents := 12 * avg * pct
    let st := "Zakon o doprinosima za obavezno socijalno osiguranje čl. 5(1)(12), 9(7), 15(2), 18(2); Sl. list CG 62/2013, 94/2024"
    [charge .sscSelf "Doprinos za PIO preduzetnika (10 %)" (MeTax.toEur baseCents) id
       (fun _ => MeTax.toEur (divR .halfUp (baseCents * 10) 100)) (event := s!"adult {i + 1}") (level := .social) (statute := st),
     charge .sscSelf "Doprinos za osiguranje od nezaposlenosti preduzetnika (1 %)" (MeTax.toEur baseCents) id
       (fun _ => MeTax.toEur (divR .halfUp baseCents 100)) (event := s!"adult {i + 1}") (level := .social) (statute := st)]

def families : List Family :=
  [{ name := "2200 employer contributions (gap pass)", covers := [.sscEmployer],
     run := fun args g prev =>
       gxHouseholdCharges g ++ gxCompanyCharges g ++ primaryTraderCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["ME 2200 gap pass: Doprinosi na teret poslodavca (nezaposlenost 0,5 %, Fond rada 0,2 %; PIO 0 %) (A, texts in force in 2025: PIO rate of 94/2024 from 1.10.2024; health contribution abolished from 1.1.2022 (145/2021); Sl. list CG via lexifina/montenegro-law)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.entity == .company && g.company.payroll > 0 then ["2200 (gap pass): company payroll spread evenly over its employees (per-employee ceilings applied to the average wage)"] else [])
  ++ enterpriseNotes g
  ++ awardNotes g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard gxc0.amount 24000 == 120
#guard gxc0.amount 100000 == 500
#guard gxc1.amount 24000 == 48
#guard gxc1.amount 100000 == 200

end MeGlobal.Social
