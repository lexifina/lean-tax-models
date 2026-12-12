import LtGlobal.Pit
import TaxKernel.WellFormed

/-!
# LT 2025: employer social contributions (2200) and payroll taxes (3000)

Source: VSDFV (Sodra), "Įmokų tarifai, taikomi už samdomus darbuotojus", sodra.lt as captured by the Internet Archive on 2026-10-09 (`baltic/lt/refs/sodra_samdomi_wb.html`, kept by the 1.x model): section "Kokios yra socialinio draudimo rūšys ir kokie tarifai yra taikomi 2025 m.?".
* "Darbdavio įmokos Nedarbo socialinis draudimas: Neterminuota darbo sutartis – 1,31 proc. Terminuota darbo sutartis – 2,03 proc."
* "Nelaimingų atsitikimų ir profesinių ligų socialinis draudimas 2025 m.: ... Įprastai įmonė priklauso pirmajai draudėjų grupei. I grupė – 0,14 proc."
* "Įmoka į Garantinį fondą 0,16 proc. nuo asmeniui priskaičiuoto darbo užmokesčio." "Įmokas į Ilgalaikio darbo išmokų fondą 0,16 proc. nuo asmeniui priskaičiuoto darbo užmokesčio"
-/

namespace LtGlobal.Social
open TaxKernel TaxKernel.Global

def c0 : Contribution := { name := "Nedarbo socialinis draudimas (darbdavys)", sched := Schedule.flat 131, ceiling := -1 }

-- provenance: property (well-formedness of the parameter record)
theorem c0_valid : TaxKernel.Contribution.wf c0 = true := by decide
def c1 : Contribution := { name := "Nelaimingų atsitikimų ir profesinių ligų socialinis draudimas", sched := Schedule.flat 14, ceiling := -1 }

-- provenance: property (well-formedness of the parameter record)
theorem c1_valid : TaxKernel.Contribution.wf c1 = true := by decide
def c2 : Contribution := { name := "Įmoka į Garantinį fondą", sched := Schedule.flat 16, ceiling := -1 }

-- provenance: property (well-formedness of the parameter record)
theorem c2_valid : TaxKernel.Contribution.wf c2 = true := by decide
def c3 : Contribution := { name := "Įmoka į Ilgalaikio darbo išmokų fondą", sched := Schedule.flat 16, ceiling := -1 }

-- provenance: property (well-formedness of the parameter record)
theorem c3_valid : TaxKernel.Contribution.wf c3 = true := by decide

def contribs : List (Contribution × Oecd × String) :=
  [(c0, .sscEmployer, "Sodra įmokų tarifai 2025: neterminuota darbo sutartis 1,31 proc."),
   (c1, .sscEmployer, "Sodra įmokų tarifai 2025: I grupė 0,14 proc. (NAPLSDĮ 29 str. 3 d.)"),
   (c2, .sscEmployer, "Sodra įmokų tarifai 2025: 0,16 proc."),
   (c3, .sscEmployer, "Sodra įmokų tarifai 2025: 0,16 proc.")]

/-- Annual MMA in whole euros: 2025 = 12 × 1 038 € = 12 456 €; 2026 = 12 × 1 153 € = 13 836 € (Sodra įmokų tarifai
2025 & 2026, `sodra_samdomi_wb.html`, `ia_sodra_tarifai_20261111.html`; VMI `ia_vmi_pakeitimai_2026.pdf` slide 22). -/
def mma2025 : Int := 12456
def mma2026 : Int := 13836

/-- Combined employer rate on open-ended Group I employment: 1,31 % + 0,14 % + 0,16 % + 0,16 % = 1,77 % (177 bp, no
ceiling since VSDĮ amendment XIV-123; EUROMOD CR LT §2.7.1-2.7.2). Under VSDĮ 10 str. 3 d. and SDĮ 17 str. 1 d. (VMI
`ia_vmi_gpm_2026.pdf` p. 2: "Draudėjo ir apdraustojo valstybinio socialinio draudimo įmokos ... skaičiuojamos ir mokamos
nuo nustatyto darbo užmokesčio, bet ne mažesnio kaip minimalioji mėnesinė alga, išskyrus atvejus, kai jie ... 2) gavo
valstybinę socialinio draudimo senatvės ar netekto darbingumo (invalidumo) pensiją; 3) buvo ne vyresni kaip 24 metų"),
when an adult employee's wage is below MMA and neither the under-24 nor the pensioner exception applies, the employer
pays 1,77 % on MMA plus the 19,50 % (12,52 % VSD + 6,98 % PSD = 1950 bp) employee-rate supplement on (MMA − wage). -/
def empDue (mmaAnnual : Int) (a : Adult) : Int × Int × Int :=
  let floorOk : Bool := a.age ≥ 24 && a.pension ≤ 0
  let base : Int := if floorOk then max a.wages mmaAnnual else a.wages
  let shortfall : Int := base - a.wages
  (base, divR .halfUp (177 * base) BP, if shortfall > 0 then divR .halfUp (1950 * shortfall) BP else 0)

def householdChargesFor (mmaAnnual : Int) (yr : String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).flatMap fun (a, i) =>
    let (base, mainDue, floorDue) := empDue mmaAnnual a
    let stMain := s!"Sodra įmokų tarifai {yr}: darbdavio įmokos 1,77 proc. (nedarbo 1,31 %, nelaimingų atsitikimų I gr. 0,14 %, Garantinis fondas 0,16 %, Ilgalaikio darbo išmokų fondas 0,16 %); VSDĮ 10 str. 3 d. MMA bazė"
    let cMain := charge .sscEmployer "Darbdavio socialinio draudimo ir fondų įmokos (1,77 %)" a.wages (fun _ => base)
      (fun _ => mainDue) (event := s!"adult {i + 1}") (level := .social) (bearer := .employer) (statute := stMain)
    if floorDue > 0 then
      let stFl := s!"VSDĮ 10 str. 3 d., SDĮ 17 str. 1 d. ({yr}, metinė MMA {mmaAnnual} EUR): darbdavio mokamos VSD (12,52 %) ir PSD (6,98 %) įmokos nuo MMA ir darbo užmokesčio skirtumo"
      [cMain, charge .sscEmployer "Darbdavio VSD ir PSD įmokos nuo MMA skirtumo (19,50 %)" (base - a.wages) id
        (fun _ => floorDue) (event := s!"adult {i + 1}") (level := .social) (bearer := .employer) (statute := stFl)]
    else [cMain]

def householdCharges (g : CanonGlobal) : List Charge := householdChargesFor mma2025 "2025" g

/-- On a company's payroll, spread evenly over its employees (employee ages/exemptions not in `Company`, so VSDĮ 10 str.
3 d. per-employee MMA floor is not assumed on aggregate payroll). -/
def companyCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let n : Int := max 1 (g.company.employees : Int)
  let avg := g.company.payroll / n
  contribs.map fun (c, o, st) =>
    charge o c.name g.company.payroll id (fun _ => n * c.amount avg) (event := "payroll") (level := .social)
      (statute := st)

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "2200/3000 employer contributions", covers := [.sscEmployer],
     run := fun args g prev =>
       householdChargesFor mma2025 "2025" g ++ companyCharges g }]

set_option linter.unusedVariables false in
def families2026 : List Family :=
  [{ name := "2200/3000 employer contributions", covers := [.sscEmployer],
     run := fun args g prev =>
       householdChargesFor mma2026 "2026" g ++ companyCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["LT 2200/3000: Sodra 2025 & 2026 rates pages (Internet Archive 2026-10-09, 2026-11-11) and VMI 2026 GPM/VSD guide (VSDĮ 10 str. 3 d. MMA floor)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.household.adults.any (fun a => 0 < a.wages) then ["fixed-term contracts (2,03 %), accident groups II-IV, and multi-employer / disability / maternity-childcare exceptions to the VSDĮ 10 str. 3 d. MMA floor not modelled; indefinite contract and group I taken"] else [])
  ++ (if g.entity == .company && g.company.payroll > 0 then ["company payroll spread evenly over its employees; VSDĮ 10 str. 3 d. MMA floor not applied to aggregate company payroll (employee ages and other-employer insurance not given)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard empDue mma2025 { age := 41, wages := 399 } == (12456, 220, 2351)
#guard empDue mma2025 { age := 22, wages := 6416 } == (6416, 114, 0)
#guard empDue mma2025 { age := 68, wages := 6000, pension := 5000 } == (6000, 106, 0)
#guard empDue mma2025 { age := 40, wages := 20603 } == (20603, 365, 0)
#guard empDue mma2026 { age := 41, wages := 6000 } == (13836, 245, 1528)
#guard empDue mma2026 { age := 22, wages := 6000 } == (6000, 106, 0)
#guard empDue mma2026 { age := 40, wages := 20603 } == (20603, 365, 0)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard c0.amount 50000 == 655
#guard c0.amount 200000 == 2620
#guard c1.amount 50000 == 70
#guard c1.amount 200000 == 280
#guard c2.amount 50000 == 80
#guard c2.amount 200000 == 320
#guard c3.amount 50000 == 80
#guard c3.amount 200000 == 320

end LtGlobal.Social
