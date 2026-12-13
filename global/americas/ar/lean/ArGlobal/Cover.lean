import ArGlobal.Pit
import ArGlobal.Y2026.Pit.Basic
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Argentina: optional inputs read by the 2025 model and the 2026 key (absent by default)

| Key (adult) | Provision |
|---|---|
| `judgeAppointedYear`, `judicialSalary` | Ley 27.346 (B.O. 27-12-2016) art. 5: the salaries of national and provincial judges, magistrates and judicial officials are fourth-category income when the appointment took place from 2017 (LIG T.O. 2019 art. 82 a)); those appointed earlier keep the exemption of the former art. 20 p) |

Additional adult declarations:
* `arLaw24018`: national AnnexI judicial pension coverage (Ley24.018 arts8/31).
* `arJudicialSalaryAdditional`: judicial pay is outside the ordinary wage field.
* `arJudicialEmployerBaseConfirmed`: that additional amount is the Ley24.241 arts6/9
  employer contribution base, with monthly minimum/period adjustments resolved.
* `arAutonomosJanuaryOrdinary`, `arAutonomosJanuaryCategory`: one applicable ordinary
  monthly obligation under the year's January ARCA table A, concurrent with wages;
  category I-V is declared as1-5 (Ley24.241 arts2(b),5,8).

Absent these optional declarations, the added families produce no charge. The model's
coverage metadata also advertises the available January OECD2300 component; its limited
scope does not establish a complete annual autonomous contribution calculation.
-/

namespace ArGlobal.Cover
open TaxKernel TaxKernel.Global ArGlobal Lean

def arr (j : Json) : List Json := match j with | .arr a => a.toList | _ => []
def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok .null => false | .ok _ => true | .error _ => false
def adultsOf (c : HouseholdLine) : List Json := arr (c.raw.getObjValD TaxKernel.K.«adults».name)

/-- The household with adult `i`'s wages lowered by `x` (HouseholdLine and raw line). -/
def lessWages (c : HouseholdLine) (i : Nat) (x : Int) : HouseholdLine :=
  { c with adults := c.adults.zipIdx.map (fun (ad, k) => if k == i then { ad with wages := ad.wages - x } else ad),
           raw := match c.raw.getObjValD TaxKernel.K.«adults».name with
             | .arr xs => c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (xs.toList.zipIdx.map (fun (aj, k) =>
                 if k == i then aj.setObjVal! TaxKernel.K.«wages».name (toJson (TaxKernel.K.«wages».int aj - x)) else aj)).toArray)
             | _ => c.raw }

def exemptSalary (c : HouseholdLine) (i : Nat) : Int :=
  let a := (adultsOf c).getD i Json.null
  if !TaxKernel.K.«judgeAppointedYear».has a || TaxKernel.K.«judgeAppointedYear».int a ≥ 2017 then 0 else
  -- LIG art.82(a), Ley27.346 art.5: remove only judicial remuneration included in the wage base.
  if (a.getObjValAs? Bool "arJudicialSalaryAdditional").toOption.getD false then 0 else
  min (pos (c.adults.getD i default).wages) (pos (TaxKernel.K.«judicialSalary».int a (c.adults.getD i default).wages))

def keyed (g : CanonGlobal) : Bool := (adultsOf g.household).any (has · "judgeAppointedYear")

def judgeF (pitOf : List String → HouseholdLine → Int) : Family :=
  { name := "1100 judicial salaries (optional input)", covers := [],
    run := fun args g _ =>
      if g.entity == .company || !keyed g then [] else
      (List.range g.household.adults.length).filterMap fun i =>
        let x := exemptSalary g.household i
        if x == 0 then none else
        some (charge .pit "Impuesto a las ganancias: judicial salary exempt (appointed before 2017)" x id
          (fun _ => pitOf args (lessWages g.household i x) - pitOf args g.household) (event := s!"adult {i + 1}")
          (statute := "Ley 27.346 art. 5 (LIG T.O. 2019 art. 82 a)): judicial salaries taxed only for appointments from 2017; earlier appointees exempt (former art. 20 p)); stacked on the 1.x model")) }

/- National level, 2025 and 2026: Ley 24.018 arts. 8 and 31, substituted by
Ley 27.546 arts. 1 and 6, enacted text (2020), Senate PDF pp. 1 and 4:
https://www.senado.gob.ar/parlamentario/parlamentaria/73706/ley%20%20%28texto%20sancionado%29%20-%20ley%20nro.%2027546/descargarpdfparla
Held: exchange/law/AR/senate_27546_enacted.pdf
SHA256 8733073a53da08a4b19c81d478189e8fbf511724343162a08215adf96d3ee4c9.
Art. 8: "comprende exclusivamente a los magistrados y funcionarios del Poder Judicial de
la Nación y del Ministerio Público de la Nación que desempeñen los cargos comprendidos
en el Anexo I". Adult arLaw24018 is an explicit declaration of this coverage (input flag),
not inferred from the appointment year or provincial judicial employment.
Art. 31: "incrementada en siete (7) puntos porcentuales, sobre la remuneración total
percibida en el desempeño de sus funciones" (700 basis points; total remuneration modelled).
Ley 24.241 art. 11: "El aporte personal de los trabajadores en relación de dependencia
será del once por ciento (11 %)" (1100 basis points), held consolidated official text:
https://www.argentina.gob.ar/normativa/nacional/ley-24241-639/actualizacion
exchange/law/AR/ley24241.html
SHA256 a7273aa5b4ddcdc6619cf475bf1de7b6109187e017a086491f8801c884f2a455.
Both year keys use the statutory 11 + 7 = 18 percent, without indexed figures.
Adult arJudicialSalaryAdditional=true declares remuneration outside wages. Otherwise
judicialSalary is a subset of wages (limited to positive wages), preserving that input meaning.
For an included salary, replace its ordinary 11 percent pension with the art.31 contribution;
the ordinary pension remaining is computed on wages less that subset under the year's
existing contribution-base convention. Existing non-pension wage contributions are retained.
Judicial health-regime differences, employer charges and PIT interaction remain unrepresented.
Private capital gains, pensions and independent receipts are outside this contribution base.
-/
def judicialPensionSalary (c : HouseholdLine) (i : Nat) : Int :=
  let a := (adultsOf c).getD i Json.null
  if !(a.getObjValAs? Bool "arLaw24018").toOption.getD false then 0 else
  let salary := pos (TaxKernel.K.«judicialSalary».int a)
  if (a.getObjValAs? Bool "arJudicialSalaryAdditional").toOption.getD false then salary
  else min salary (pos (c.adults.getD i default).wages)

/-- Ley 24.018 art.31 replaces the ordinary Ley 24.241 art.11 pension on included pay;
11% of the base reduction is already charged by the ordinary employee line. -/
def judicialPensionAdjustment (g : CanonGlobal) (i : Nat) : Int :=
  let salary := judicialPensionSalary g.household i
  let a := (adultsOf g.household).getD i Json.null
  let included := !(a.getObjValAs? Bool "arJudicialSalaryAdditional").toOption.getD false
  let w := pos (g.household.adults.getD i default).wages
  -- Ley24.241 arts2(d)(1.1),3(a)(2): excluded partner pay has no ordinary pension to replace.
  let partnerPay := ArTax.excludedPartnerWages g.household i
  let ordinaryBase := fun wages =>
    let remaining := pos (wages - partnerPay)
    if (g.household.bool? "w5Contrib").getD true then
      if g.year == 2026 then ArTax26.sipaBaseTwelfths (remaining * 100)
      else ArTax.sipaBaseTwelfths (remaining * 100)
    else 12 * remaining * 100
  let replaced := if included then 1100 * (ordinaryBase w - ordinaryBase (w - salary)) else 0
  divR .halfUp ((1100 + 700) * salary * 1200 - replaced) (BP * 1200)

def judicialPensionF : Family :=
  { name := "2100 aporte personal judicial nacional (Ley 24.018)", covers := [.sscEmployee],
    run := fun _ g _ =>
      if g.entity == .company || !(g.year == 2025 || g.year == 2026) then [] else
      (List.range g.household.adults.length).filterMap fun i =>
        let salary := judicialPensionSalary g.household i
        if salary == 0 then none else
        some (charge .sscEmployee "Ajuste del aporte personal judicial nacional" salary id
          (fun _ => judicialPensionAdjustment g i) -- Ley 24.018 art.31: 18% total less ordinary pension already charged.
          (event := s!"adult {i + 1}") (level := .social)
          (statute := "Ley 24.018 arts. 8, 31 (Ley 27.546 arts. 1, 6); Ley 24.241 art. 11: 18% sobre remuneracion judicial total menos aporte ordinario ya incluido; Anexo I declarado")) }

/- National government, 2025 and 2026: Ley24.241 art.2(a)(1),
"Los funcionarios, empleados y agentes ... en cualquiera de los poderes del Estado nacional";
art.11: "la contribución a cargo de los empleadores del dieciséis por ciento (16 %)".
Art.6: "todo ingreso ... en concepto de sueldo, sueldo anual complementario ... percibida
por servicios ordinarios o extraordinarios prestados en relación de dependencia".
Official consolidated source, URL and SHA256 are documented above (held 2026-11-27).
The non-indexed 16% pension contribution applies here only to national AnnexI judicial
remuneration explicitly declared additional to ordinary wages, for adults aged at least18.
Coverage and remuneration classification: input flags/amount. Age and year: modelled.
Art.9: "las remuneraciones no podrán ser inferiores" to its statutory minimum; its
maximum is exclusively for art.10(a)/(c) personal contributions, not the employer's(b).
Adult arJudicialEmployerBaseConfirmed declares that the supplied judicialSalary is the
art.6/9 contributory remuneration, with any monthly minimum/period adjustments already
resolved. Those indexed minima are not inferred or carried from a different year here.
Included judicial pay needs separation from the existing private-employer line and is not
changed by this family. Other public-employer subsystems and health coverage remain separate.
-/
def judicialEmployerPensionF : Family :=
  { name := "2200 contribucion previsional judicial nacional (Ley 24.241)", covers := [.sscEmployer],
    run := fun _ g _ =>
      if g.entity == .company || !(g.year == 2025 || g.year == 2026) then [] else
      (List.range g.household.adults.length).filterMap fun i =>
        let a := (adultsOf g.household).getD i Json.null
        let salary := judicialPensionSalary g.household i
        if (g.household.adults.getD i default).age < 18 || salary == 0 ||
           !(a.getObjValAs? Bool "arJudicialSalaryAdditional").toOption.getD false ||
           !(a.getObjValAs? Bool "arJudicialEmployerBaseConfirmed").toOption.getD false then none else
        some (charge .sscEmployer "Contribucion previsional judicial nacional" salary id
          (fun x => divR .halfUp (1600 * x) BP) -- Ley24.241 art.11: "dieciseis por ciento (16 %)".
          (event := s!"adult {i + 1}") (level := .social) (bearer := .employer)
          (statute := "Ley24.241 arts.2(a)(1),6,11:16% de remuneracion del empleo publico nacional declarado; componente previsional")) }

/- National ordinary autonomous contribution concurrent with wages, declared January payment.
Ley24.241 art.2(b): "ejerzan habitualmente en la República" independent activity;
art.5: "contribuirán obligatoriamente por cada una de ellas" for simultaneous activities;
art.8: "niveles de rentas de referencia ... categorías". Held current official law URL/hash above.
ARCA official January schedules, first table A, ordinary I..V, centavos:
2025: "Valores vigentes a partir de enero de 2025", "15/01/2025",
"A) Aportes mensuales de los trabajadores autónomos", "Categorías / Importes en pesos".
https://www.arca.gob.ar/autonomos/documentos/Valores-autonomos-desde-enero-2025.pdf
Fetched2026-11-27; SHA256 c206fa138fb14b513d01acdca801bd567ea49a55592655cb779798d201f69d1d.
2026: "Valores vigentes a partir de enero 2026", "15/01/2026", same table A heading.
https://www.arca.gob.ar/autonomos/documentos/Valores-autonomos-desde-enero-2026.pdf
Held exchange/law/AR/arca_autonomos_enero_2026.pdf, fetched2026-11-27;
SHA256 e106c8fef4d6fe7dc7c2893982683537bab1d6c8ec89b1e1abf2ecbd8358d15f.
Adult arAutonomosJanuaryOrdinary declares one full mandatory monthly obligation under
that year's published January table A, concurrent independent activity and wage employment,
correct ordinary category and applicability of the schedule from its stated effective date.
Age21+ and wages>0 are checked. Under21 (table D), differential work (B), voluntary(C),
retired beneficiaries(E), reduced homemaker(F), simplified regimes and statutory exceptions
are outside this declared profile. Category assignment is an input, not inferred from receipts.
Only the declared January component is computed: no multiplication by12, no other month
or whole-year liability asserted, and no income-tax deduction added by this family.
-/
def januaryAutonomosCents (year category : Int) : Int :=
  if category < 1 || category > 5 then 0 else
  let table : List Int := if year == 2025 then
    [4776370, -- 2025 table A: "I $47.763,70".
     6686814, -- "II $66.868,14".
     9552614, -- "III $95.526,14".
     15284242, -- "IV $152.842,42".
     21015748] -- "V $210.157,48".
    else if year == 2026 then
    [6274308, -- 2026 table A: "I $62.743,08".
     8783896, -- "II $87.838,96".
     12548506, -- "III $125.485,06".
     20077601, -- "IV $200.776,01".
     27606592] -- "V $276.065,92".
    else []
  (table[(category - 1).toNat]?).getD 0

def januaryAutonomosF : Family :=
  { name := "2300 aportes autonomos concurrentes (enero)", covers := [.sscSelf],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      (List.range g.household.adults.length).filterMap fun i =>
        let adult := g.household.adults.getD i default
        let a := (adultsOf g.household).getD i Json.null
        let explicit := (a.getObjValAs? Bool "arAutonomosJanuaryOrdinary").toOption
        let optedOut := explicit == some false || (a.getObjValAs? Bool "arAutonomosOrdinary").toOption == some false
        let concurrentDefault := !optedOut && adult.age >= 18 && adult.wages > 0 && adult.selfEmployment > 0
        let explicitJan := explicit == some true && adult.age >= 21 && adult.wages > 0
        if !(concurrentDefault || explicitJan) then none else
        let rawCat := TaxKernel.K.«arAutonomosJanuaryCategory».int a
        let cat := if adult.age < 21 then 1 else if rawCat >= 1 && rawCat <= 5 then rawCat else if concurrentDefault && rawCat == 0 then 1 else 0
        let cents := januaryAutonomosCents g.year cat
        if cents == 0 then none else
        some (charge .sscSelf "Aportes autonomos: mensualidad de enero" (divR .halfUp cents 100) id id
          (event := s!"adult {i + 1}, enero") (level := .social)
          (statute := s!"Ley 24.241 arts. 2(b), 5, 8; ARCA Valores vigentes a partir de enero {g.year}, tabla A categorias I-V (menores de 21: tabla D = cat I); mensualidad de enero")) }

def wrapModel (pitOf : List String → HouseholdLine → Int) (m : GlobalModel) : GlobalModel :=
  { m with families := m.families ++ [judgeF pitOf, judicialEmployerPensionF, januaryAutonomosF],
           notes := m.notes ++ ["OECD2300: the January autonomous family computes the published January monthly autonomous contribution for concurrent wage+self-employment (defaulting to category I, or table D for ages 18-20, opt-out via arAutonomosOrdinary=false) or explicit arAutonomosJanuaryOrdinary; its coverage marker does not establish a complete annual contribution total."],
           unsupported := fun a g => m.unsupported a g ++
             (if keyed g then ["judicialSalary defaults to a wage subset for the appointment-date PIT rule; separately declared judicial remuneration is not added to PIT by the pension family"] else []) ++
             (if (adultsOf g.household).any (fun j => TaxKernel.K.«judicialSalary».has j) then
               ["Federal judicial pension: 18% personal contribution is included in employeeSocial (Ley 24.018 arts. 8, 31; Ley 27.546 arts. 1, 6; opt out via arLaw24018=false); arJudicialSalaryAdditional overrides additional vs wage-subset classification. National employer 16% contribution applies when employerSsc is active and arLaw24018 is set; provincial regimes, health/INSSJP differences and PIT interaction are not modelled."] else []) ++
             (if (adultsOf g.household).any (fun a => TaxKernel.K.«arAutonomosJanuaryOrdinary».has a) ||
                 g.household.adults.any (fun ad => ad.age >= 18 && ad.wages > 0 && ad.selfEmployment > 0) then
               ["Ordinary autonomous contribution concurrent with wages (Ley 24.241 arts. 2(b), 5, 8): January published schedule applied by default for adults age >= 18 with wages > 0 and selfEmployment > 0 (defaults to category I / table D if age 18-20; arAutonomosJanuaryCategory sets I-V as 1-5; opt out via arAutonomosOrdinary=false or arAutonomosJanuaryOrdinary=false for Monotributo or exempt cases). Only the published January monthly amount is computed (not x12); differential/retired/voluntary/reduced regimes are not modelled."] else []) }

end ArGlobal.Cover
