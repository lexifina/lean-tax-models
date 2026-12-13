import CoGlobal.Model
import CoGlobal.CxxConcepts
import CoGlobal.Y2026.Model
import CoGlobal.CxeConcepts
import CoGlobal.HouseholdConcepts
import CoGlobal.EmployeeContributions
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# CO: statutory corrections to the household and company lines (cover/MF), 2025 and the 2026 key

* Self-employed contributions (2025): an independent worker pays 16 % pension and 12.5 % health contributions on a base of 40 % of the income (Ley 1955 de 2019 art. 244), at least one and at most 25 monthly minimum wages (Ley 100 de 1993 art. 18, 19, 204; SMMLV 2025 COP 1,423,500); the solidarity fund surcharge above 4 SMMLV and occupational-risk insurance are not included. The 2026 key keeps its own figures (its minimum wage not re-read here). 2026 (MF4): the same rule with SMMLV 2026 COP 1,750,905 (Decreto 1469 de 2025 art. 1, as cited in the model's Y2026/Social.lean).

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace CoGlobal.MF
open TaxKernel TaxKernel.Global Lean

def pct (bp x : Int) : Int := divR .down (bp * x) BP

/-- An adult's wages raised by `d` (the year's own PIT then taxes the amount at its scale). -/
def addWages (c : HouseholdLine) (i : Nat) (d : Int) : HouseholdLine :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with wages := a.wages + d } else a),
           raw := let as := TaxKernel.K.«adults».arr c.raw
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«wages».name (toJson (TaxKernel.K.«wages».int a + d)))) else c.raw }

/-- An adult's self-employment income raised by `d` (for models whose PIT taxes it at the scale). -/
def addSE (c : HouseholdLine) (i : Nat) (d : Int) : HouseholdLine :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with selfEmployment := a.selfEmployment + d } else a),
           raw := let as := TaxKernel.K.«adults».arr c.raw
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«selfEmployment».name (toJson (TaxKernel.K.«selfEmployment».int a + d)))) else c.raw }

/-- Income tax (the 1100 charges of the year's PIT line) with `prev ++ adds` added to the adults' wages, less with
`prev` alone: the amounts taxed at the scale on top of the income already there. -/
def stackedFrom (m : GlobalModel) (args : List String) (g : CanonGlobal) (fld : String) (prev adds : List (Nat × Int)) : Int :=
  if adds.all (·.2 == 0) then 0 else
  let add := fun (c : HouseholdLine) (p : Nat × Int) => if fld == "selfEmployment" then addSE c p.1 p.2 else addWages c p.1 p.2
  let c0 := prev.foldl add (m.route g)
  jsonIncomeTax (m.pit args (adds.foldl add c0)) - jsonIncomeTax (m.pit args c0)

/-- A household total split between the adults as the kernel splits investment income (half each for a couple). -/
def split (g : CanonGlobal) (x : Int) : List (Nat × Int) :=
  if 2 ≤ g.household.adults.length then [(0, half1 (pos x)), (1, half2 (pos x))] else [(0, pos x)]

/-- Each adult's self-employment income. -/
def seOf (g : CanonGlobal) : List (Nat × Int) := g.household.adults.zipIdx.map fun (a, i) => (i, pos a.selfEmployment)

/-- Who pays a household aggregate (`incomePayers.<k>.payer`: bank, company, government, fund, individual, other;
"" when not given). -/
def payerOf (g : CanonGlobal) (k : String) : String :=
  match g.raw.getObjVal? TaxKernel.K.«incomePayers».name with
  | .ok o => (match o.getObjVal? k with
      | .ok f => (match f.getObjVal? TaxKernel.K.«payer».name with | .ok (.str s) => s | _ => "")
      | _ => "")
  | _ => ""

/-- The aggregate is paid by someone other than a bank or the government (a company, an individual, a fund). -/
def otherPayer (g : CanonGlobal) (k : String) : Bool :=
  let p := payerOf g k
  p == "company" || p == "individual" || p == "fund" || p == "other"

/-- The year's own family of that name run on a household aggregate as one more `incomes` record of the kind: the
charges of that record (rates, bands and dates as the family applies them), booked under `event`. -/
def viaRecord (m : GlobalModel) (args : List String) (g : CanonGlobal) (name : String) (k : IncomeKind) (x : Int)
    (event : String) : List Charge :=
  if x ≤ 0 then [] else
  match m.families.find? (·.name == name) with
  | none => []
  | some f =>
    let n := g.incomes.length
    let g' : CanonGlobal := { g with incomes := g.incomes ++ [{ kind := k, amount := x }] }
    -- L057 (reviewer D10): the record's charges by the index the making rule tags (`Charge.record`), not by the event text
    ((f.run args g' []).filter (fun c => c.record == some n)).map fun c => { c with event := event, record := none }

/-- Ley 2277/2022 art. 89: assess each month on its net income and apply the 40% minimum IBC.
Ley 100/1993 arts. 18–20 and 204: ordinary pension and health, before solidarity. -/
def dividendRentierBase (minimum net : Int) : Int :=
  if net < minimum then 0 else min (25 * minimum) (max minimum (pct 4000 net))

def dividendRentierAmount (base : Int) : Int := pct 1600 base + pct 1250 base

/-- DUR 780/2016 art. 2.1.4.1(1.4): «los rentistas»; positive property rent
is not a condition for an independent resident receiving bank interest. -/
private def residentRentierHealthProfile (m : GlobalModel) (g : CanonGlobal) : Bool :=
  let household := g.household
  let adults := TaxKernel.K.«adults».arr household.raw
  let actual := g.raw.getObjValD TaxKernel.K.«household».name
  (m.year == 2025 || m.year == 2026) && (some m.year) == some g.year &&
    EmployeeContributions.declaredYearMatches actual g.year && g.entity == .household &&
    g.incomes.isEmpty && household.rentalIncome >= 0 && household.interest >= 0 &&
    (household.rentalIncome > 0 || household.interest > 0) && household.dividends == 0 &&
    EmployeeContributions.residentProfile g.raw && EmployeeContributions.residentProfile actual &&
    adults.size == 1 && adults.all EmployeeContributions.residentProfile &&
    match household.adults with
    | [adult] => adult.wages == 0 && adult.selfEmployment == 0 && adult.pension == 0
    | _ => false

/-- DUR 780/2016 art. 2.1.4.1(1.4), Ley 2277/2022 art. 89, Ley 100/1993
arts. 18 and 204. The twelve amounts certify one resident independent rent
recipient's complete monthly contributory net rent and interest on the applicable
receipt/accrual basis, after allowable costs. Any incidental disposal and personal
home expense are outside that base. This is the ordinary minimum health basis,
not a pension determination, a payment, or a PIT deduction. -/
def rentalInterestHealthCharges (m : GlobalModel) (g : CanonGlobal) : List Charge :=
  let household := g.household
  if !residentRentierHealthProfile m g then [] else
  let minimum := EmployeeContributions.minimumWage (if m.year == 2026 then 2026 else 2025)
  let schedule := (household.raw.getObjVal? TaxKernel.K.«coResidentRentierMonthlyHealthNet».name).bind
      (fun value => value.getArr?.bind (fun values => values.toList.mapM Json.getInt?))
  match schedule with
    | .ok months =>
      if months.length != 12 || months.any (fun net => net < 0) ||
          months.sum != household.rentalIncome + household.interest then [] else
      months.zipIdx.filterMap fun (net, month) =>
        if net < minimum then none else
        some (charge .sscSelf "Salud sobre rentas de arrendamientos e intereses" net
          (dividendRentierBase minimum) (pct 1250) (event := s!"adult 1, month {month + 1}")
          (level := .social) (statute := "DUR 780/2016 art. 2.1.4.1; Ley 2277/2022 art. 89; Ley 100/1993 arts. 18 y 204"))
    | .error _ =>
      if !TaxKernel.K.«coEvenMonthlyNetCapitalReceipts».bool household.raw then [] else
      let netTotal := household.rentalIncome + household.interest
      if netTotal < 12 * minimum then [] else
      [charge .sscSelf "Salud sobre rentas de arrendamientos e intereses" netTotal
        (fun net => min (12 * 25 * minimum) (max (12 * minimum) (divR .halfUp (net * 4000) BP)))
        (fun base => divR .halfUp (base * 1250) BP) (event := "adult 1, year")
        (level := .social) (statute := "DUR 780/2016 art. 2.1.4.1(1.4); Ley 2277/2022 art. 89; Ley 100/1993 arts. 18 y 204")]

/-- `coDividendRentierMonthlyNet` supplies Jan–Dec amounts for one ordinary independent
rentier subject to both contributions. The amounts follow the applicable accrual or
receipt basis and are net of documented costs. Do not infer months from the annual
dividend total, or assess this isolated profile on mixed contributions. -/
def dividendRentierCharges (m : GlobalModel) (g : CanonGlobal) : List Charge :=
  let h := g.household
  if m.year != 2025 && m.year != 2026 then [] else
  match h.adults with
  | [adult] =>
    if adult.wages != 0 || adult.selfEmployment != 0 || adult.pension != 0 || h.interest != 0 ||
        h.rentalIncome != 0 || h.capitalGains != 0 || !g.incomes.isEmpty then [] else
    let netMonths := (g.raw.getObjVal? TaxKernel.K.«coDividendRentierMonthlyNet».name).bind
      (fun value => value.getArr?.bind (fun values => values.toList.mapM Json.getInt?))
    match netMonths with
    | .error _ => []
    | .ok months =>
      if months.length != 12 || months.any (fun net => net < 0) || months.sum > h.dividends then [] else
      let minimum := EmployeeContributions.minimumWage (if m.year == 2026 then 2026 else 2025)
      months.zipIdx.filterMap fun (net, month) =>
        if net < minimum then none else
        some (charge .sscSelf "Aportes ordinarios a pensión y salud sobre dividendos" net
          (dividendRentierBase minimum) dividendRentierAmount
          (event := s!"adult 1, month {month + 1}") (level := .social)
          (statute := "Ley 2277 de 2022 art. 89; Ley 100 de 1993 arts. 18–20 y 204"))
  | _ => []

/-- Ley 100 de 1993 art. 17 (Ley 797 de 2003 art. 4): the adult confirms
old-age pension eligibility for all reported service periods. This does not
establish the cessation date or include voluntary payments. -/
def independentServicePensionCeased (g : CanonGlobal) (index : Nat) : Bool :=
  let adults := (g.household.raw.getObjValAs? (Array Json) "adults").toOption.getD #[]
  let record := (adults[index]?).getD Json.null
  (record.getObjValAs? Bool "coIndependentServiceOldAgePensionCessationConfirmed").toOption.getD false

/-- `coOrdinaryIndependentServiceTwelveMonths` confirms an ordinary independent
personal-services contract, twelve equal full contribution months, its value
excluding VAT, and no concurrent pension contribution bases. -/
def independentServiceSolidarity (m : GlobalModel) (g : CanonGlobal) : List Charge :=
  if (m.year != 2025 && m.year != 2026) ||
      !TaxKernel.K.«coOrdinaryIndependentServiceTwelveMonths».bool g.raw ||
      independentServicePensionCeased g 0 then [] else
  match g.household.adults with
  | [adult] =>
    if adult.wages != 0 || adult.pension != 0 || adult.selfEmployment <= 0 ||
        adult.selfEmployment % 12 != 0 || !g.incomes.isEmpty then [] else
    let minimum := EmployeeContributions.minimumWage (if m.year == 2026 then 2026 else 2025)
    let monthlyIbc := min (25 * minimum) (max minimum (pct 4000 (adult.selfEmployment / 12)))
    if monthlyIbc < 4 * minimum then [] else
    [charge .sscSelf "Cotización adicional del 1 % al Fondo de Solidaridad Pensional" (12 * monthlyIbc)
       id (fun annualIbc => 12 * pct 100 (annualIbc / 12)) (event := "adult 1") (level := .social)
       (statute := "Ley 100 de 1993 art. 27(1)(a), 27(2)(b); Ley 2277 de 2022 art. 89")]
  | _ => []

/-- 2 Dec 2026. Ley 100 de 1993 art. 27 (Ley 797 de 2003 art. 8) and art. 20: every
contributor whose base is at least 4 SMMLV pays 1 % more to the Fondo de Solidaridad Pensional, and from 16 SMMLV a
further "de 16 a 17 smlmv de un 0.2%, de 17 a 18 smlmv de un 0.4%, de 18 a 19 smlmv de un 0.6%, de 19 a 20 smlmv de un
0.8% y superiores a 20 smlmv de 1%". It is as compulsory as the 16 % pension contribution charged by
`independentServiceCharges`, on the same base (40 % of income, 1 to 25 SMMLV, Ley 2277 de 2022 art. 89), so it is
charged on that base whenever the confirmed twelve-month route above gave nothing. Adults with wages or a pension
(concurrent bases) are left out. -/
def independentServiceSolidarityDefault (m : GlobalModel) (g : CanonGlobal) : List Charge :=
  if (m.year != 2025 && m.year != 2026) || !(independentServiceSolidarity m g).isEmpty then [] else
  let minimum := EmployeeContributions.minimumWage (if m.year == 2026 then 2026 else 2025)
  g.household.adults.zipIdx.filterMap fun (adult, index) =>
    if independentServicePensionCeased g index || adult.wages != 0 || adult.pension != 0 ||
        adult.selfEmployment < 12 * minimum then none else
    let annualIbc := min (12 * 25 * minimum) (max (12 * minimum) (pct 4000 adult.selfEmployment))
    let bp : Int := if annualIbc < 12 * 4 * minimum then 0 else if annualIbc < 12 * 16 * minimum then 100
      else if annualIbc < 12 * 17 * minimum then 120 else if annualIbc < 12 * 18 * minimum then 140
      else if annualIbc < 12 * 19 * minimum then 160 else if annualIbc ≤ 12 * 20 * minimum then 180 else 200
    if bp == 0 then none else
    some (charge .sscSelf "Cotización adicional al Fondo de Solidaridad Pensional (1 % a 2 %)" annualIbc
      id (pct bp) (event := s!"adult {index + 1}") (level := .social)
      (statute := "Ley 100 de 1993 arts. 20 y 27 (Ley 797 de 2003 arts. 7 y 8); Ley 2277 de 2022 art. 89"))

/-- Ley 100 arts. 17 and 204: cessation of compulsory pension contributions does
not remove the ordinary health charge on the service income. -/
def independentServiceCharges (m : GlobalModel) (g : CanonGlobal) : List Charge :=
  if m.year != 2025 && m.year != 2026 then [] else
  let in2026 := m.year == 2026
  let annualMinimum := 12 * EmployeeContributions.minimumWage (if in2026 then 2026 else 2025)
  g.household.adults.zipIdx.filterMap fun (adult, index) =>
    -- 2 Dec 2026: Ley 2277 de 2022 art. 89 obliges only independents "con ingresos netos
    -- mensuales iguales o superiores a un (1) salario mínimo legal mensual vigente"; yearly income below twelve minimum
    -- wages, read as even months, never reaches it: no compulsory contribution.
    if adult.selfEmployment <= 0 || adult.selfEmployment < annualMinimum then none else
    let pensionCeased := independentServicePensionCeased g index
    let tax := if pensionCeased then "Aportes a salud (12,5 %) de trabajadores independientes"
      else "Aportes a pensión (16 %) y salud (12,5 %) de trabajadores independientes"
    let statute := if pensionCeased then "Ley 100 de 1993 arts. 17 y 204; Ley 2277 de 2022 art. 89"
      else if in2026 then "Ley 100 de 1993 art. 20, 204; Ley 1955 de 2019 art. 244 (IBC 40 % of income, at least 1 and at most 25 SMMLV); SMMLV 2026 COP 1,750,905 (Decreto 1469 de 2025 art. 1, D.O. 53.350)"
      else "Ley 100 de 1993 art. 20, 204; Ley 1955 de 2019 art. 244 (IBC 40 % of income, at least 1 and at most 25 SMMLV); SMMLV 2025 COP 1,423,500 (Decreto 1572 de 2024)"
    some (charge .sscSelf tax adult.selfEmployment
      (fun income => min (25 * annualMinimum) (max annualMinimum (pct 4000 (pos income))))
      (pct (if pensionCeased then 1250 else 2850)) (event := s!"adult {index + 1}")
      (level := .social) (statute := statute))

set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  dividendRentierCharges m g ++ rentalInterestHealthCharges m g ++ independentServiceSolidarity m g ++ independentServiceSolidarityDefault m g ++ independentServiceCharges m g

set_option linter.unusedVariables false in
def coCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else []

private def concurrentRentier (g : CanonGlobal) : Bool :=
  g.entity == .household && g.incomes.isEmpty && g.household.rentalIncome > 0 &&
    g.household.interest >= 0 && g.household.dividends == 0 &&
    match g.household.adults with
    | [adult] => adult.wages > 0 && adult.selfEmployment == 0 && adult.pension == 0
    | _ => false

/-- Ley 2277/2022 art. 89 and Ley 100/1993 art. 18 §1: concurrent ordinary
employment and rentier activity. Each record certifies that month's ordinary
full-month wage, net contributory receipts/accruals and the rentier IBC used
for both pension and health. Only unambiguous monthly floors and combined
bases below the solidarity threshold are determined. No PIT payment inferred. -/
private def concurrentRentierCharges (m : GlobalModel) (g : CanonGlobal) : Option (List Charge) := do
  guard (concurrentRentier g && (m.year == 2025 || m.year == 2026))
  let adult ← g.household.adults.head?
  let actualHousehold := g.raw.getObjValD TaxKernel.K.«household».name
  let adults := TaxKernel.K.«adults».arr g.household.raw
  let adultRecord ← adults[0]?
  guard (adults.size == 1 && EmployeeContributions.residentProfile g.raw &&
    EmployeeContributions.residentProfile actualHousehold && EmployeeContributions.residentProfile adultRecord &&
    EmployeeContributions.declaredYearMatches actualHousehold g.year && (some m.year) == some g.year &&
    EmployeeContributions.noItems actualHousehold "incomes" && EmployeeContributions.noItems actualHousehold "disposals" &&
    EmployeeContributions.noItems g.raw "incomes" && EmployeeContributions.noItems g.raw "disposals" &&
    !TaxKernel.K.«coEmployerOldAgePensionCessationConfirmed».bool adultRecord)
  let records ← (g.household.raw.getObjValAs? (Array Json) "coConcurrentRentierMonths").toOption
  guard (records.size == 12 && !independentServicePensionCeased g 0)
  let minimum := EmployeeContributions.minimumWage (if m.year == 2026 then 2026 else 2025)
  let months ← records.toList.mapM fun record => do
    let wage ← PaidPensionHealth.integerField record "ordinaryWage"
    let net ← PaidPensionHealth.integerField record "netRentAndInterest"
    let ibc ← PaidPensionHealth.integerField record "independentIBC"
    guard (wage >= minimum && wage + ibc < 4 * minimum &&
      (if net < minimum then ibc == 0 else
        ibc >= pct 4000 net && ibc <= net)) -- Ley 2277/2022 art. 89 («cuarenta por ciento (40%)») y Ley 100/1993 art. 18 par. 1 (acumulación proporcional >= 1 SMMLV).
    return (wage, net, ibc)
  guard ((months.map (·.1)).sum == adult.wages &&
    (months.map (·.2.1)).sum == g.household.rentalIncome + g.household.interest)
  return months.zipIdx.filterMap fun ((_, _, ibc), month) =>
    if ibc == 0 then none else some (charge .sscSelf "Pensión y salud sobre renta independiente concurrente"
      ibc id dividendRentierAmount (event := s!"adult 1, month {month + 1}") (level := .social)
      (statute := "Ley 2277/2022 art. 89; Ley 100/1993 arts. 18 par. 1, 19, 204; Decreto 4982/2007 art. 1"))

/-- DUR 780/2016 arts. 2.2.1.1.2.1 par. and 3.2.7.2(b): «los declarantes de renta ... cuya
actividad económica principal sea rentista de capital». The timing flag declares ordinary
domestic interest and dividends received evenly, net of eligible costs, with no other
contribution bases beyond the reported wages. Ley 2277/2022 art. 89: «ingresos netos
mensuales iguales o superiores a un (1) salario mínimo ... base mínima ... cuarenta por
ciento (40%)». Ley 100/1993 art. 204: «12,5% del ingreso o salario base de cotización».
Only the common minimum component is assessed; no additional IBC or paid amount is inferred. -/
private def concurrentCapitalHealth (m : GlobalModel) (g : CanonGlobal) : Option Charge := do
  let household := g.household
  let actual := g.raw.getObjValD TaxKernel.K.«household».name
  guard (g.entity == .household && (m.year == 2025 || m.year == 2026) &&
    (some m.year) == some g.year && EmployeeContributions.declaredYearMatches actual g.year &&
    TaxKernel.K.«coPrincipalCapitalRentierTaxDeclarant».bool household.raw &&
    TaxKernel.K.«coEvenMonthlyNetCapitalReceipts».bool household.raw &&
    EmployeeContributions.residentProfile g.raw && EmployeeContributions.residentProfile actual &&
    g.incomes.isEmpty && EmployeeContributions.noItems actual "incomes" &&
    EmployeeContributions.noItems g.raw "incomes" && household.rentalIncome == 0 &&
    household.capitalGains == 0 && household.dividends >= 0 && household.interest >= 0)
  let [adult] := household.adults | none
  let #[record] := TaxKernel.K.«adults».arr household.raw | none
  guard (EmployeeContributions.residentProfile record && adult.wages > 0 &&
    adult.selfEmployment == 0 && adult.pension == 0 && TaxKernel.K.«employerPensionContribution».int record == 0)
  let net := household.dividends + household.interest
  let minimum := EmployeeContributions.minimumWage g.year
  guard (net >= 12 * minimum && adult.wages + (net + 11) / 12 <= 25 * minimum)
  return charge .sscSelf "Salud concurrente: componente sobre el 40 % del ingreso neto de capital" net id
    (fun receipts => divR .halfUp (receipts * 4000 * 1250) (BP * BP)) (event := "adult 1, year")
    (level := .social) (statute := "DUR 780/2016 arts. 2.2.1.1.2.1 par., 3.2.7.2(b); Ley 2277/2022 art. 89; Ley 100/1993 art. 204")

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", covers := [.sscSelf],
     run := fun args g _ => charges m args g ++ coCharges m args g ++ (concurrentRentierCharges m g).getD [] ++
       (concurrentCapitalHealth m g).toList }

def withMF (m : GlobalModel) : GlobalModel :=
  let unsupported := fun args g => m.unsupported args g ++
    (if (concurrentCapitalHealth m g).isSome then
      ["2300 includes only the independent health component on 40% of qualifying monthly net capital receipts. The full concurrent IBC, additional health or pension amounts, and PILA rounding are not determined; this is not a payment or PIT deduction."] else []) ++
    (if concurrentRentier g && (concurrentRentierCharges m g).isNone then
      ["2300 concurrent rent and interest: independent pension and health not determined. Annual amounts do not establish monthly net income or the lawful allocation of the contribution base. Supply twelve coConcurrentRentierMonths for an ordinary resident subject to both contributions, with no other concurrent bases. Subminimum allocated IBCs, solidarity tiers, and PILA rounding are not determined."] else []) ++
    (if (g.household.raw.getObjVal? TaxKernel.K.«coResidentRentierMonthlyHealthNet».name).toOption.isSome ||
        (TaxKernel.K.«coEvenMonthlyNetCapitalReceipts».bool g.household.raw && !(rentalInterestHealthCharges m g).isEmpty) then
      ["Independent rent and interest health: requires one resident, complete eligible monthly net amounts, no concurrent contributory income; health only, before PILA rounding. Pension liability and actual payments are not determined."]
     else if g.household.rentalIncome == 0 && residentRentierHealthProfile m g then
      ["2300 independent health on interest is not determined by annual interest alone. Supply coResidentRentierMonthlyHealthNet with the twelve eligible net amounts on the applicable receipt or accrual basis."] else []) ++
    (if (independentServiceSolidarity m g).isEmpty then [] else
      ["Independent personal services: 1 % solidarity component only; higher subsistence tiers and PILA payment rounding not modelled for this profile."])
  { m with families := m.families ++ [family m], unsupported }

-- base: CoGlobal.dated
def before : DatedModel := CoGlobal.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end CoGlobal.MF
