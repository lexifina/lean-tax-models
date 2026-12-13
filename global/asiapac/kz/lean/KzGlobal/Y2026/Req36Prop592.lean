import TaxKernel.Global
import TaxKernel.Keys
import TaxKernel.KeyRead
import KzGlobal.FamilyIds

/-!
# Kazakhstan 2026: Corporate property tax and art. 592(5)(1) exemption for autonomous educational organisations

Sources (Tax Code of the Republic of Kazakhstan of 18 July 2025 No. 214-VIII, in force 1 January 2026):
* Russian official text: `https://old.adilet.zan.kz/rus/docs/K2500000214`, held copy
  `global/y2026/workB/fetch/kz/tc2025.html.txt`
  (SHA-256 `7a85ba7bf16d47cc5c27d44cb4e6644671e3c0bcea3a2ecb8a9a6b3d0474a117`).
* Kazakh official text: `https://old.adilet.zan.kz/kaz/docs/K2500000214`
  (fetched 2026-12-04, SHA-256 `1b08caebfacf9774707635b268f5d4322c8d1ef1a8b9b55b31a34608c17454bf`).

## Provisions (tax year 2026)
* **ст. 588 п. 1**: taxpayers include legal persons owning/holding buildings and structures in Kazakhstan.
* **ст. 588 п. 3**: non-taxpayers include (2) state institutions and public secondary schools
  ("государственные учреждения и государственные учебные заведения среднего образования"),
  (3) correctional state enterprises, (4) religious associations ("религиозные объединения"),
  and (5) complex-project hydrocarbon subsoil users (art. 756(4)); per the final paragraph of п. 3,
  entities under (3) and (4) are taxpayers on property transferred into use, trust management, or lease.
* **ст. 590 п. 1, ст. 591 п. 1, 3**: object = buildings/structures in KZ accounted as fixed assets or
  investment property; tax base = average annual book value (1/13 of balances on the 1st of each month
  of the tax year plus 1 January of the following year, revalued at least once every three years).
* **ст. 592 п. 1**: general rate 1.5 % (150 bp) ("по ставке 1,5 процента к налоговой базе").
* **ст. 592 п. 2**: 0.5 % (50 bp) for (1) individual entrepreneurs, (2) legal persons on the simplified
  declaration regime, (3) social entrepreneurship subjects.
* **ст. 592 п. 3**: 0.1 % (10 bp) for (1) qualifying NPOs, (2) social-sphere organisations (art. 15),
  (3) specialised organisations of persons with disabilities, (4) libraries, (5) state reservoirs/hydro-nodes,
  (6) agricultural irrigation works, (7) drinking-water facilities, (8) non-Astana/Almaty runways/terminals,
  (9) qualifying technology parks (not leased), (10) international specialised exhibition organisation (to 01.01.2029).
* **ст. 592 п. 4**: property transferred into use, trust management, or lease by п. 3 entities is taxed at
  1.5 % (п. 1), EXCEPT for п. 3 подп. 1), 2), 3), and 10).
* **ст. 592 п. 5**: 0 % (0 bp) ("Налог на имущество по ставке 0 процентов к налоговой базе исчисляют:") for:
  (1) "юридические лица, определенные подпунктом 9) пункта 2 статьи 15 настоящего Кодекса;"
      (autonomous educational organisations; note: the Kazakh official text cites non-existent
      "15-бабы 2-тармағының 19) тармақшасында" whereas 15-бап 2-тармақ has only subparas 1)-9),
      with 9) being "дербес білім беру ұйымдарының" — the model follows the Russian official text
      and records the text discrepancy in `unsupported`),
  (2) SEZ priority-activity organisations (ch. 80),
  (3) parties to an investment agreement (ch. 80),
  (4) official development assistance (ODA) operator,
  (5) SEZ and industrial-zone management companies.
* **ст. 15 п. 1, 2 подп. 9), 3, 4**: social-sphere organisations (including autonomous educational
  organisations under п. 2 подп. 9)) must derive at least 90 % of aggregate annual income from
  п. 2 + п. 3 qualifying income ("составляют не менее 90 процентов совокупного годового дохода")
  and must not receive income from the production and sale of excisable goods (п. 4:
  "не относятся организации, получающие доходы от деятельности по производству и реализации подакцизных товаров").

## Inputs (all optional, under `company`)
* `propertyTaxBase` (Int, KZT): average annual book value under art. 591(1),(3). Family is silent when `<= 0` or `entity != company`.
* `propertyTaxCategory` (String, default `""`): one of
  - `"autonomousEducation"` (art. 592(5)(1), art. 15(2)(9))
  - `"sez"`, `"investmentAgreement"`, `"odaOperator"`, `"sezManager"` (art. 592(5)(2)-(5))
  - `"socialSphere"` (art. 592(3)(2), art. 15)
  - `"npo"`, `"disabledOrg"`, `"expo"` (art. 592(3)(1),(3),(10))
  - `"library"`, `"reservoir"`, `"irrigation"`, `"drinkingWater"`, `"runway"`, `"techPark"` (art. 592(3)(4)-(9))
  - `"entrepreneur"`, `"simplified"`, `"socialEntrepreneur"` (art. 592(2)(1)-(3))
  - `"stateInstitution"`, `"publicSecondarySchool"`, `"complexProjectSubsoilUser"` (art. 588(3)(2),(5))
  - `"correctionalEnterprise"`, `"religiousAssociation"` (art. 588(3)(3),(4))
* `autonomousEducationalOrg` (Bool, default `false`): convenience flag treated as `propertyTaxCategory = "autonomousEducation"` when `propertyTaxCategory` is empty (also checks `"autonomousEducation"` in `company.flags`).
* `propertyLeasedOut` (Bool, default `false`): property transferred into use, trust management, or lease (art. 592(4), art. 588(3) final para).
* `socialSphereIncome` (Int, KZT, optional): qualifying art. 15(2)+(3) income; checked against `>= 90 %` of `aggregateAnnualIncome` (or `company.revenue` if omitted).
* `aggregateAnnualIncome` (Int, KZT, optional): denominator for the art. 15(1) 90 % test (defaults to `company.revenue`).
* `socialSphereIncomeShareBp` (Int, basis points, optional): direct share in bp (e.g. `9000` = 90 %); overrides `socialSphereIncome` ratio when present.
* `hasExcisableGoodsIncome` (Bool, default `false`): art. 15(4) disqualification for income from producing/selling excisable goods.
-/

namespace KzGlobal.Y2026.Req36Prop592
open TaxKernel TaxKernel.Global

def cj (g : CanonGlobal) : Lean.Json :=
  match g.raw.getObjVal? TaxKernel.K.«company».name with
  | .ok j => j
  | .error _ => Lean.Json.mkObj []

def has (j : Lean.Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok _ => true
  | .error _ => false

/-- Tax base (KZT): average annual book value of taxable real estate, art. 591(1),(3). -/
def propBase (g : CanonGlobal) : Int :=
  if g.entity != .company then 0 else pos (TaxKernel.K.«propertyTaxBase».int (cj g))

/-- Resolved property-tax category on `company`. -/
def propCat (g : CanonGlobal) : String :=
  let c := TaxKernel.K.«propertyTaxCategory».str (cj g)
  if c != "" then c
  else if TaxKernel.K.«autonomousEducationalOrg».bool (cj g) || g.company.flags.contains "autonomousEducation" then
    "autonomousEducation"
  else ""

/-- ст. 15 п. 1: qualifying social-sphere income (п. 2 + п. 3) >= 90 % of aggregate annual income.
    If neither `socialSphereIncomeShareBp` nor `socialSphereIncome` is supplied, assumed met. -/
def art15ShareMet (g : CanonGlobal) : Bool :=
  let j := cj g
  if TaxKernel.K.«socialSphereIncomeShareBp».hasEntry j then
    TaxKernel.K.«socialSphereIncomeShareBp».int j >= 9000
  else if TaxKernel.K.«socialSphereIncome».hasEntry j then
    let qual := pos (TaxKernel.K.«socialSphereIncome».int j)
    let agg := if TaxKernel.K.«aggregateAnnualIncome».hasEntry j then pos (TaxKernel.K.«aggregateAnnualIncome».int j) else if TaxKernel.K.«revenue».hasEntry j then pos (TaxKernel.K.«revenue».int j) else pos (TaxKernel.K.«turnover».int j)
    100 * qual >= 90 * agg
  else
    true

/-- ст. 15 п. 4: no income from production and sale of excisable goods. -/
def art15NoExcise (g : CanonGlobal) : Bool :=
  !TaxKernel.K.«hasExcisableGoodsIncome».bool (cj g)

/-- Combined art. 15 qualification (art. 15(1) 90 % share and art. 15(4) no excisable-goods income). -/
def art15Qualified (g : CanonGlobal) : Bool :=
  art15ShareMet g && art15NoExcise g

def knownCategories : List String :=
  [ "autonomousEducation", "sez", "investmentAgreement", "odaOperator", "sezManager",
    "socialSphere", "npo", "disabledOrg", "expo",
    "library", "reservoir", "irrigation", "drinkingWater", "runway", "techPark",
    "entrepreneur", "simplified", "socialEntrepreneur",
    "stateInstitution", "publicSecondarySchool", "complexProjectSubsoilUser",
    "correctionalEnterprise", "religiousAssociation" ]

/-- Applicable rate in basis points (150 = 1.5 %, 50 = 0.5 %, 10 = 0.1 %, 0 = 0 %) under arts. 588(3) and 592. -/
def propRateBp (g : CanonGlobal) : Int :=
  let c := propCat g
  let leased := TaxKernel.K.«propertyLeasedOut».bool (cj g)
  if ["stateInstitution", "publicSecondarySchool", "complexProjectSubsoilUser"].contains c then
    0
  else if ["correctionalEnterprise", "religiousAssociation"].contains c then
    if leased then 150 else 0
  else if c == "autonomousEducation" then
    if art15Qualified g then 0 else 150
  else if ["sez", "investmentAgreement", "odaOperator", "sezManager"].contains c then
    0
  else if c == "socialSphere" then
    if art15Qualified g then 10 else 150
  else if ["npo", "disabledOrg", "expo"].contains c then
    10
  else if ["library", "reservoir", "irrigation", "drinkingWater", "runway", "techPark"].contains c then
    if leased then 150 else 10
  else if ["entrepreneur", "simplified", "socialEntrepreneur"].contains c then
    50
  else
    150

def propStatute (g : CanonGlobal) (r : Int) : String :=
  let c := propCat g
  let leased := TaxKernel.K.«propertyLeasedOut».bool (cj g)
  let baseRef := "Налоговый кодекс 2025 ст. 590, 591 п. 1, 3 (среднегодовая балансовая стоимость)"
  if ["stateInstitution", "publicSecondarySchool", "complexProjectSubsoilUser"].contains c then
    s!"{baseRef}, ст. 588 п. 3 ({r} bp, non-taxpayer category {c})"
  else if ["correctionalEnterprise", "religiousAssociation"].contains c then
    if leased then
      s!"{baseRef}, ст. 588 п. 3 (абз. 7, передано в пользование/аренду), ст. 592 п. 1 ({r} bp, category {c})"
    else
      s!"{baseRef}, ст. 588 п. 3 ({r} bp, non-taxpayer category {c})"
  else if c == "autonomousEducation" then
    if art15Qualified g then
      s!"{baseRef}, ст. 592 п. 5 подп. 1) (0 %, ст. 15 п. 2 подп. 9) по русскому тексту; category autonomousEducation)"
    else
      s!"{baseRef}, ст. 592 п. 1 (150 bp; art. 15 conditions not met for autonomousEducation)"
  else if c == "socialSphere" then
    if art15Qualified g then
      s!"{baseRef}, ст. 592 п. 3 подп. 2), ст. 15 ({r} bp, category socialSphere)"
    else
      s!"{baseRef}, ст. 592 п. 1 (150 bp; art. 15 conditions not met for socialSphere)"
  else
    s!"{baseRef}, ст. 592 ({r} bp" ++ (if c == "" then ", п. 1" else s!", category {c}") ++ ")"

def propCharges (g : CanonGlobal) : List Charge :=
  if propBase g == 0 then [] else
  let r := propRateBp g
  [charge .propertyRecurrent "Налог на имущество юридических лиц" (propBase g) id
    (fun b => divR .halfUp (r * b) BP) (level := .local)
    (statute := propStatute g r)]

def family : Family :=
  { name := "4100 налог на имущество юридических лиц (2026)", id := some KzGlobal.FamilyIds.fam410020262, covers := [],
    run := fun _ g _ => propCharges g }

def unsupported (g : CanonGlobal) : List String :=
  if propBase g == 0 then [] else
  let c := propCat g
  (if c == "autonomousEducation" && art15Qualified g then
    ["4100 налог на имущество: ст. 592 п. 5 подп. 1) applied at 0 % following the Russian official text (подп. 9) п. 2 ст. 15, autonomous educational organisations); the Kazakh official text cites non-existent 15-бабы 2-тармағының 19) тармақшасы"]
  else [])
  ++ (if (c == "autonomousEducation" || c == "socialSphere") && !art15Qualified g then
    let reasons :=
      (if !art15NoExcise g then ["ст. 15 п. 4 (excisable goods income)"] else [])
      ++ (if !art15ShareMet g then ["ст. 15 п. 1 (< 90 % qualifying social-sphere income)"] else [])
    [s!"4100 налог на имущество: category {c} does not meet {", ".intercalate reasons}; ст. 592 п. 1 rate 1,5 % applied"]
  else [])
  ++ (if c != "" && !knownCategories.contains c then
    [s!"4100 налог на имущество: category {c} not read: ст. 592 п. 1 rate 1,5 % applied"]
  else [])

/-! ## Hand-checked statute guards -/

-- 1 bn KZT book value: general 1.5 % = 15,000,000; simplified 0.5 % = 5,000,000; socialSphere 0.1 % = 1,000,000; autonomousEducation 0 % = 0
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard divR .halfUp (150 * 1000000000) BP == 15000000
#guard divR .halfUp (50 * 1000000000) BP == 5000000
#guard divR .halfUp (10 * 1000000000) BP == 1000000
#guard divR .halfUp (0 * 1000000000) BP == 0
-- art. 15(1) 90 % boundary: 90,000,000 / 100,000,000 passes; 89,999,999 / 100,000,000 fails
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard 100 * 90000000 >= 90 * 100000000
#guard !(100 * 89999999 >= 90 * 100000000)

end KzGlobal.Y2026.Req36Prop592
