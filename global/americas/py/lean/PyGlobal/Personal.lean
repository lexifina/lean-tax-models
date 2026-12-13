import PyGlobal.Social

/-! # Additional domestic personal-service receipts, Paraguay2025/2026

Ley6380/2019 (25September2019), art62(1):
"Las remuneraciones originadas en la prestación de servicios personales independientes".
Art51: each spouse attributes "el100% ... de los ingresos provenientes de su actividad personal
dependiente e independiente". Art48 limits source and separately extends certain services abroad.
Art62/69: "superior a G.80.000.000"; art69 applies "a la porción de renta neta comprendida en cada tramo":
"Hasta G50.000.000 8%", "Desde G50.000.001 hasta G150.000.000 9%", "Igual o mayor a G150.000.001 10%".
These fixed provisions are read for2025/2026; art139 permits revision, not automatic annual indexation.
Existing PyTax.person implements those amounts; this family corrects routing, not the schedule.
Official current act https://www.dnit.gov.py/web/portal-institucional/w/d-ley-n-6380-19,
read2026-11-26, HTML SHA256b25dca84562552ecee71a80e2d1c7c28a47e7cd35ece05b12f5f8eddbf43937c.
Conditions: owner SERVICES_REVIEW.md. Existing resident/steady-state household convention;
positive additional receipts, existing income.person and foreign source classification. Foreign services
may fall within art48(2)-(3), so unknown source exceptions are not declared exempt. First-year expense
timing, specialised social schemes and settlement credits are not inferred. -/

/-! Additional dependent wages, national2025/2026: Ley6380art62(2),
"Los sueldos, salarios, bonificaciones ... y otras remuneraciones"; art63 excludes
"los aportes del trabajador ... al sistema de seguridad social creado o admitido por ley".
Ley98/1992 art2 replacing Decreto-Ley1860art17(a): "La cuota mensual de los trabajadores
que será el9% (nueve por ciento) de sus salarios". Held official BACN HTML SHA256
79d04aaa57c9bbd129c989f69da2b16b7566733a91d83165453ed5cec6a43767,
https://www.bacn.gov.py/leyes-paraguayas/4394/ley-n-98-establece-el-regimen-unificado-de-jubilaciones-y-pensiones-y-modifica-las-disposiciones-del-decreto-ley-n-1860-50-aprobado-por-la-ley-n-375-56-y-las-leyes-complementarias-nos-537-del-20-de-setiembre-de-1958-430-de-fecha-28-de-diciembre-de-1973-y-1286-de-fecha-4-de-diciembre-de-1987-br
Ley4169/2010 art1 suspends Ley3990/2010 sine die. Both held acts read2026-11-26;
URLs/hashes/quotes/conditions in owners/PY/WAGES_REVIEW.md. Existing ordinary insured-employment
convention; aguinaldo, minimum contribution base and special schemes require separate facts.
Ordinary employer contributions on additional wages are now computed separately; see sourced extension below. -/

namespace PyGlobal.Personal
open TaxKernel TaxKernel.Global AmerCommon PyGlobal

def isService (i : Income) : Bool := i.kind == .selfEmployment || i.kind == .services

def extraFor (g : CanonGlobal) (person : Nat) : Int :=
  isum ((g.incomes.filter fun i => isService i && !i.foreign && i.person == person).map (fun i => pos i.amount))

def wageFor (g : CanonGlobal) (person : Nat) : Int :=
  isum ((g.incomes.filter fun i => i.kind == .wages && !i.foreign && i.person == person).map (fun i => pos i.amount))

def wageTotal (g : CanonGlobal) : Int :=
  isum (g.household.adults.zipIdx.map fun (_, n) => wageFor g n)

def attributed (g : CanonGlobal) : HouseholdLine :=
  { g.household with adults := g.household.adults.zipIdx.map fun (a, n) =>
      { a with wages := pos a.wages + wageFor g n, selfEmployment := pos a.selfEmployment + extraFor g n } }

def extraTotal (g : CanonGlobal) : Int :=
  isum (g.household.adults.zipIdx.map fun (_, n) => extraFor g n)

def family : Family :=
  { name := "1100 IRP domestic additional personal services", covers := [.pit],
    run := fun args g _ =>
      if g.entity == .company then [] else
      let amount := extraTotal g + wageTotal g
      if amount == 0 then [] else
      [charge .pit (if wageTotal g > 0 then "IRP: additional domestic personal receipts" else "IRP: additional domestic personal services") amount id
        (fun _ => pitOf args (attributed g) - pitOf args g.household)
        (event := "additional personal services")
        (statute := if wageTotal g > 0 then "Ley6380/2019 arts48,49,51,53,62(1)-(2),63,64,69: additional domestic wages and independent services attributed to the supplied person, combined once with annual receipts; worker contributions excluded from IRP base. Fixed2025/2026 rules, ordinary insured-employment and steady-state conventions. Total burden before settlement." else "Ley6380/2019 arts48,49,51,53,62,63,64,69: domestic resident-individual independent services attributed to the supplied person; recompute annual IRP with additional receipts and subtract baseline IRP, retaining sourced threshold/bands and existing expense convention. Total burden before settlement; foreign-source exceptions and specialised contribution schemes need separate facts. Fixed2025/2026 provisions.")] }

def workerFamily : Family :=
  { name := "2100 IPS additional domestic wages", covers := [.sscEmployee],
    run := fun _ g _ =>
      if g.entity == .company || wageTotal g == 0 then [] else
      [charge .sscEmployee "IPS: employee contribution on additional wages" (wageTotal g) id
        (fun _ => (PyTax.out (attributed g)).employeeSocial - (PyTax.out g.household).employeeSocial)
        (event := "additional wages") (level := .social)
        (statute := "Ley98/1992 art2 replacing Decreto-Ley1860/1950 art17(a), worker9% of ordinary insured wages; Ley4169/2010 art1 suspends Ley3990/2010. Increment from total assigned annual wages less baseline worker contribution. Fixed2025/2026 provisions; minimum base, special schemes and aguinaldo split not represented.")] }

/-- National2025/2026 ordinary private-sector employer rate:
Ley98/1992 art2/replacedDL1860art17(b): "La cuota mensual de los empleadores, será del14%
(catorce por ciento) calculado sobre los salarios de sus trabajadores".
Ley7446/2024 (30December2024) art7/newDL1860art17(bis): "El aporte adicional del empleador
del2,5% (dos coma cinco por ciento)". Art9 redistributes this2.5% toIPS gradually; it does not
reduce the employer's total levy. Art12: "a partir del día siguiente de su publicación en la
Gaceta Oficial"; Gazette269 masthead30December2024, effective31December2024, bothyears.
Official Gazette held byCSJ https://www.csj.gov.py/cache/lederes/G-269-3012024-L-7446.pdf,
SHA2560fe8e9bea32f05a077a900002ab5de40709167014df46923bea5b0943b774781.
Ley98 official-copy URL/hash and allconditions in owners/PY/EMPLOYER_REVIEW.md.
Reuses existing16.5% schedule and annual whole-guarani rounding convention peradult.
No minimum amount, special scheme, aguinaldo split or internal budget allocation is inferred. -/
def employerIncrement (g : CanonGlobal) : Int :=
  isum (g.household.adults.zipIdx.map fun (a, n) =>
    Social.ips.amount (pos a.wages + wageFor g n) - Social.ips.amount (pos a.wages))

def employerFamily : Family :=
  { name := "2200 Employer contributions on additional domestic wages", covers := [.sscEmployer],
    run := fun _ g _ =>
      if g.entity == .company || wageTotal g == 0 then [] else
      [charge .sscEmployer "Employer contributions on additional wages" (wageTotal g) id
        (fun _ => employerIncrement g) (event := "additional wages")
        (level := .social) (bearer := .employer)
        (statute := "Ley98/1992 art2 replacingDL1860art17(b),14% employerIPS; Ley7446/2024 arts7/9/newart17(bis), additional2.5%, total16.5%. Art12/Gazette30December2024: effective31December2024. Fixed2025/2026 total; gradual budget redistribution is not a taxpayer rate reduction. Ordinary private-sector insured wages, computed per supplied adult as total employer contribution less baseline.")] }

def families : List Family := [family, workerFamily, employerFamily]

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (g.entity != .company && extraTotal g > 0)
    "Additional domestic selfEmployment/services: allocated to income.person, accumulated with that person's existing annual service receipts; incremental charge can include earlier receipts when the annual threshold is crossed. Resident/steady-state convention, first-year expenses, specialised social contributions and withholding settlement are not reconstructed."
  ++ when (g.entity != .company && g.incomes.any (fun i => isService i && i.amount > 0 && i.foreign))
    "Additional services marked foreign: not computed; Ley6380art48(2)-(3) may still treat services for the State or IRE/IRP taxpayers as Paraguayan-source. Payer/source facts are required; no general exemption is inferred."
  ++ when (g.entity != .company && g.incomes.any (fun i => isService i && i.amount > 0 && i.person >= g.household.adults.length))
    "Additional personal services: income.person is outside the household's adult list; unassigned receipts are not taxed or attributed to another person."

  ++ when (g.entity != .company && wageTotal g > 0)
    "Additional domestic wages: IRP, employee IPS and employer contributions use the supplied income.person under the ordinary private-sector insured-employment convention. Employer contributions include the14%IPS and2.5%additional levy; Ley7446 changes budget allocation, not the total16.5%rate. Special social schemes, minimum monthly bases, aguinaldo split, first-year expense timing and withholding settlement require separate facts."
  ++ when (g.entity != .company && g.incomes.any (fun i => i.kind == .wages && i.amount > 0 && i.foreign))
    "Wages marked foreign: IRP and contributions not computed; source exceptions under Ley6380arts48/62 and employment/social-security facts are not inferred."
  ++ when (g.entity != .company && g.incomes.any (fun i => i.kind == .wages && i.amount > 0 && i.person >= g.household.adults.length))
    "Additional wages: income.person is outside the household's adult list; unassigned receipts are not taxed or attributed to another person."

end PyGlobal.Personal
