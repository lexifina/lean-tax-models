import MxGlobal.Y2026.Pit.Annual
import MxTax.ResicoRental
import TaxKernel.Keys
import TaxKernel.KeyRead

-- Copied from the vendored 1.x `MxTax/Household.lean` by y2026/tools/pit_copy.py (namespace MxTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# The canonical household (`cmp/shared/CONTRACT.md`) → Mexico

Each adult is taxed alone (LISR Título IV has no joint return; `married` changes nothing; a *sociedad conyugal*
is read through `mxInvestmentOwner`). Investment income is split equally between two adults by default (the
contract's suggestion; LISR art. 140: "el ingreso lo percibe el propietario del título valor"), `charitable` and
`pensionContributions` are deducted by the adult with the higher wages + self-employment (art. 151: the deduction
belongs to whoever pays; the highest earner gains most). Children change nothing: there is no federal child tax
credit or universal child benefit.

Mexico-only optional input fields (all optional; defaults in brackets):
* per adult: `mxAguinaldoDays` [15], `mxVacationDays` [12], `mxPrimaPct` (percent) [25], `mxPrevisionSocial`
  (pesos of the wage paid as exempt-eligible previsión social, e.g. vales de despensa) [0], `mxAsimilado`
  (wages paid as asimilados a salarios: no IMSS, no subsidy) [false], `mxRegime`
  ("general" | "resico" | "company") ["general"], `mxSelfEmploymentRevenue` (pesos, gross revenue) [= selfEmployment].
* household: `mxInvestmentOwner` ("split" | "adult1" | "adult2") ["split"], `mxRealInterest` (pesos of real
  interest, art. 134) [= interest], `mxImss` ("calendar" | "oecd") ["calendar"], `mxDividendCredit`
  ("best" | "credit" | "none") ["best"], `mxRentalDeduction` ("blind" | "actual") ["blind"].
-/

namespace MxTax26
open TaxKernel Lean

def adultRaw (c : HouseholdLine) (i : Nat) : Json := (TaxKernel.K.«adults».arr c.raw).getD i Json.null

def jStrD (j : Json) (k : String) (d : String) : String :=
  match j.getObjVal? k with
  | .ok (.str s) => s
  | _ => d

/-- L018 (reviewer D4 2026-12-12): the Mexico-only inputs that take a value from a closed list (module doc), when a given
value is outside it: one note each, naming the input and the value read instead (the answer is the default's, as
before; until now this was silent). -/
def inputNotes (c : HouseholdLine) : List String :=
  let closed (path : String) (v : Option String) (vs : List String) (d : String) : List String :=
    match v with
    | some s => if vs.contains s then [] else [s!"{path} \"{s}\" is not one of {String.intercalate " / " vs}: read as {d}"]
    | none => []
  let adults := (List.range c.adults.length).flatMap fun i =>
    match (adultRaw c i).getObjVal? "mxRegime" with
    | .ok (.str s) => closed s!"adults[{i}].mxRegime" (some s) ["general", "resico", "company"] "general"
    | .ok v => [s!"adults[{i}].mxRegime {v.compress} is not a string: read as general"]
    | .error _ => []
  adults ++ closed "mxDividendCredit" (c.str? "mxDividendCredit") ["best", "credit", "none"] "best"
    ++ closed "mxInvestmentOwner" (c.str? "mxInvestmentOwner") ["split", "adult1", "adult2"] "split"
    ++ closed "mxImss" (c.str? "mxImss") ["calendar", "oecd"] "calendar"
    ++ closed "mxRentalDeduction" (c.str? "mxRentalDeduction") ["blind", "actual"] "blind"

def personsOf (c : HouseholdLine) : List PersonIn :=
  let n := c.adults.length
  let owner := (c.str? "mxInvestmentOwner").getD "split"
  let share (x : Int) (i : Nat) : Int :=
    if n ≤ 1 then x
    else if owner == "adult1" then (if i = 0 then x else 0)
    else if owner == "adult2" then (if i = 1 then x else 0)
    else if i = 0 then half1 x else half2 x
  let interest := (c.int? "mxRealInterest").getD c.interest
  let earn := c.adults.map Adult.earnings
  let top : Nat := if n ≥ 2 && earn.getD 1 0 > earn.getD 0 0 then 1 else 0
  let imssOecd := (c.str? "mxImss").getD "calendar" == "oecd"
  let divCredit := ((c.str? "mxDividendCredit").bind DivCredit.ofString?).getD .best
  let rentBlind := (c.str? "mxRentalDeduction").getD "blind" != "actual"
  (List.range n).map fun i =>
    let a := c.adults.getD i {}
    let r := adultRaw c i
    { wage := { wages := a.wages, aguinaldoDays := TaxKernel.K.«mxAguinaldoDays».int r 15,
                vacationDays := TaxKernel.K.«mxVacationDays».int r (if c.year = 2022 then 6 else 12), primaPct := 100 * TaxKernel.K.«mxPrimaPct».int r 25,
                prevision := TaxKernel.K.«mxPrevisionSocial».int r 0, imssOecd,
                asimilado := TaxKernel.K.«mxAsimilado».bool r false, yr := c.year,
                imssCoverage := if a.pension == 0 then MxTax.employeeImssCoverage r else none },
      pension := a.pension, se := a.selfEmployment,
      seRevenue := TaxKernel.K.«mxSelfEmploymentRevenue».int r a.selfEmployment,
      regime := (Regime.ofString? (jStrD r "mxRegime" "general")).getD .general,
      interest := share interest i, dividends := share c.dividends i, capitalGains := share c.capitalGains i,
      rental := share c.rentalIncome i,
      rentalResicoPayment := if c.year = 2026 then MxTax.rentalResicoPayment c r interest else none,
      charitable := if i = top then c.charitable else 0,
      homeLoanInterest := if i = 0 then (c.int? "homeLoanInterest").getD 0 else 0,
      ppr := if i = top then c.pensionContributions else 0,
      rentBlind, divCredit }

def j (x : Int) : Json := toJson x
def pesos (centavos : Int) : Json := toJson (cffPesos centavos)
def pesosT (ticks : Int) : Json := toJson (cffPesos (ticksToCentavos ticks))

def personJson (p : PersonIn) (o : PersonOut) : Json :=
  Json.mkObj [
    ("wages", j p.wage.wages), ("regime", Json.str p.regime.name),
    ("aguinaldo", pesos p.wage.aguinaldo), ("primaVacacional", pesos p.wage.prima),
    ("exemptAguinaldo_art93XIV", pesos p.wage.exAguinaldo), ("exemptPrima_art93XIV", pesos p.wage.exPrima),
    ("exemptPrevisionSocial_art93", pesos p.wage.exPrevision),
    ("exemptWages", pesos o.exemptWages), ("taxableWages", pesos o.taxableWages),
    ("pensionTaxable", pesos o.pensionTaxable), ("selfEmploymentAccumulated", pesos o.seAccumulated),
    ("rentalAccumulated", pesos o.rentalAccumulated), ("dividendsAccumulated", pesos o.dividendsAccumulated),
    ("ingresosAcumulables", pesos o.acumulables), ("totalIncomeForCaps", pesos o.totalIncome),
    ("deduccionesPersonales", Json.mkObj [("donativos_151III", pesos o.donations),
      ("interesesHipotecarios_151IV", pesos o.homeLoanInterest),
      ("aportacionesRetiro_151V", pesos o.ppr)]),
    ("taxableIncome_art152", pesos o.base), ("tax152", pesosT o.tax152),
    ("subsidioEmpleo", Json.mkObj [("months", j o.subsidyMonths), ("entitlement", pesos o.subsidy),
      ("appliedMonthly", pesos o.subsidyApplied)]),
    ("dividendCredit_art140", pesos o.dividendCredit), ("usedDividendGrossUp", Json.bool o.usedDividendCredit),
    ("isrAnnual", pesosT o.isr), ("dividendAdditional10_art140", pesosT o.divAdditional),
    ("capitalGains10_art129", pesosT o.cgTax),
    ("resico", Json.mkObj [("applies", Json.bool o.resicoApplies), ("months", j o.resicoMonths),
      ("tax", pesosT o.resicoTax)]),
    ("ownCompanyCit30", pesos o.companyCit),
    ("withheldMonthly_art96", pesos o.withheld),
    ("annualMinusWithheld", toJson (cffPesos (ticksToCentavos o.isr) - cffPesos o.withheld)),
    ("imss", Json.mkObj [("enfermedadExcedente_106II", pesos o.imss.excess),
      ("prestacionesDinero_107", pesos o.imss.dinero), ("gastosMedicosPensionados_25", pesos o.imss.pensionados),
      ("invalidezVida_147", pesos o.imss.invalidez), ("cesantiaVejez_168II", pesos o.imss.cesantia),
      ("oecdSsc", pesos o.imss.oecdSsc)])]

def out (c : HouseholdLine) : Out :=
  let ps := personsOf c
  let os := ps.map personTax
  let it := sumInts (os.map PersonOut.isrPesos)
  let ss := sumInts (os.map fun o => cffPesos o.imss.total)
  let oecdSsc := sumInts (os.map fun o => cffPesos o.imss.oecdSsc)
  let cit := sumInts (os.map fun o => cffPesos o.companyCit)
  let base := sumInts (os.map fun o => cffPesos o.base)
  let t152 := sumInts (os.map fun o => cffPesos (ticksToCentavos o.tax152))
  let surt : List (String × Int) := if cit = 0 then [] else [("ownCompanyCIT_art9", cit)]
  let uns : List String :=
    ["interest: accumulated as given; the art. 134 inflation adjustment needs the principal (use mxRealInterest)",
     "donativos: the 7% cap uses this year's ingresos acumulables (the statute uses the previous year's)",
     "aguinaldo/prima vacacional: inside wages, W/365 a day (OECD convention); PTU, overtime, primas dominicales not modelled",
     "salario mínimo rule of art. 96 (no withholding) not modelled; LSS art. 36 (employer pays the quota) is",
     "state taxes on income (cedular taxes on professional income or rent in some states) not modelled",
     "selfEmployment: net profit (general regime); IMSS for the self-employed is voluntary (not modelled)"]
    ++ inputNotes c ++ os.flatMap (·.notes)
    ++ (if ps.any (fun p => p.regime == .resico && p.rental > 0 && p.rentalResicoPayment.isNone) then
      ["RESICO rent: ordinary rental treatment retained without a valid mxResicoRental declaration"] else [])
    ++ (if c.year = 2022 then ["2022: Anexo 8 RMF 2022 tarifas, the 2013 subsidy table (its cash payment of excess subsidy not modelled), 6 vacation days (LFT art. 76 before the DOF 27-12-2022 reform), January UMA 89.62 (INEGI, DOF 08-01-2021)"] else if c.year = 2023 then ["2023: the 2013 subsidy table all year; its cash payment of a subsidy larger than the month's tax (monthly bases up to 7,382.33) is not modelled; the 2023 monthly withholding tarifa taken equal to 2024's; salario mínimo 207.44 (CONASAMI, DOF 07-12-2022)"] else if c.year = 2024 then ["2024: January-April under the 2013 subsidy table (A8-2024), May-December SE-2024; the 2013 decree's cash payment of a subsidy larger than the month's tax (monthly bases up to 7,382.33) is not modelled; salario mínimo 248.93 (CONASAMI, DOF 12-12-2023)"]
        -- Y2026 (builder 2)
        else if c.year = 2026 then ["2026: Anexo 8 RMF 2026 tarifas (DOF 28-12-2025, C.II annual and B.V monthly, official publication verified), UMA 2026 from February, subsidio para el empleo 2026 (B); salario mínimo general 315.04 (CONASAMI, A); IMSS rates as in 2025 (2026 not read)"]
        else if c.year ≠ 2025 then [s!"tax year {c.year} not modelled: the 2025 law was applied"] else [])
  Out.make c "MX" "MXN" it (surtaxes := surt) (employeeSocial := ss)
    (detail := [Out.dStr "taxYear" (if c.year = 2024 ∨ c.year = 2023 ∨ c.year = 2022 then s!"ejercicio fiscal {c.year} (calendar year); federal ISR + IMSS employee quotas" else "ejercicio fiscal 2025 (calendar year); federal ISR + IMSS employee quotas"),
      Out.d "taxableIncome" base, Out.d "taxBeforeCredits" t152, Out.d "imssOecdSsc" oecdSsc,
      ("persons", Json.arr ((ps.zip os).map fun (p, o) => personJson p o).toArray)])
    (unsupported := uns)

/-- **`mxtax --oecd` (convention mode of the tests, never the default):** the OECD's IMSS arithmetic, i.e. the input
field `mxImss: "oecd"` (FINDINGS F2: the annual 2025 UMA, 113.14 × 30.4 × 12, for the whole year; the statute uses the
daily UMA, 2024 value in January, the UMA being updated each 1 February, Ley para Determinar el Valor de la UMA art. 5;
LSS art. 106 fr. II "tres veces el salario mínimo general diario"). Tests round 1. -/
def oecdCanon (c : HouseholdLine) : HouseholdLine := { c with raw := c.raw.setObjVal! TaxKernel.K.«mxImss».name (Lean.Json.str "oecd") }

def country : Country :=
  { code := "MX", name := "Mexico (federal ISR + IMSS)", currency := "MXN", year := "2025", compute := out,
    computeWith := fun args c => if args.contains "--oecd" then out (oecdCanon c) else out c }

end MxTax26
