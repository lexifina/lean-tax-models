import BrGlobal.Pit
import TaxKernel.Global2.Employer
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
import BrGlobal.FamilyIds

/-!
# Brazil 2025: employer social security contribution (2200); RAT and third-party contributions grade C

Source: Lei 8.212/1991, compiled text (planalto.gov.br `l8212cons.htm`, an archived copy 2025-07-04; `br/law/`).
* **art. 22**: "A contribuição a cargo da empresa, destinada à Seguridade Social ... é de: I - vinte por cento sobre o
  total das remunerações pagas, devidas ou creditadas a qualquer título, durante o mês, aos segurados empregados".
  No ceiling applies to the employer's 20 %. Grade A.
* Not modelled (listed): art. 22 II (RAT/GILRAT 1, 2 or 3 % by risk, times the FAP), the contributions to third parties
  (salário-educação 2.5 %, Sistema S, INCRA), the Simples Nacional and payroll-relief (desoneração, Lei 14.973/2024)
  regimes. FGTS (8 %) is a deposit in the worker's account, not a tax.

Added in pass 3: **RAT/GILRAT**, Lei 8.212 art. 22 II (Lei 9.732/1998 wording; `br/law/l8212cons.txt`): 1 %, 2 % or 3 % by
the accident risk of the employer's main activity; no RAT rate is selected without a stated risk class. The FAP
multiplier (0.5-2, Lei 10.666 art. 10) is not applied. Explicit classes 1, 2 and 3 use art. 22 II a/b/c. **Salário-educação**, Lei 9.424/1996 art. 15 (planalto, fetched 2026-11-21;
`br/law/l9424.htm`): 2.5 % of the remuneration of employees, grade A. Sistema S (SENAI/SESI/SENAC/SESC/SEBRAE) and INCRA
depend on the employer's sector and are not modelled.

**P7 triage pass (2026-11-21).** (1) **Re-filed to 3000**: the OECD Brazil table books the salário-educação ("Payroll-based
contribution to education") and the Sistema S ("S System contributions") under **3000**, and the Guide (§40) puts a levy
on payroll that confers no benefit entitlement in 3000 (§47), not 2000: the salário-educação family (Lei 9.424/1996
art. 15, 2.5 %, unchanged) now books under 3000, and the Sistema S / INCRA C entry is filed under 3000.
(2) **2300 contribuinte individual** (lexifina/brazil-law `lei-de-custeio-da-seguridade-social`, Lei 8.212/1991 as
compiled by planalto, latest version in the repository 2026-03-27; art. 21 last changed by Lei 12.470/2011):
* **art. 21**: "A alíquota de contribuição dos segurados contribuinte individual e facultativo será de vinte por cento
  sobre o respectivo salário-de-contribuição" (§ 2: 11 % / 5 % plans on the minimum, by option: not modelled).
* **art. 28 III**: for the contribuinte individual, "a remuneração auferida em uma ou mais empresas ou pelo exercício de
  sua atividade por conta própria, durante o mês, observado o limite máximo a que se refere o § 5º"; **§ 3**: the limite
  mínimo is the salário mínimo; **§ 5**: the limite máximo (2025: R$ 8.157,41, and salário mínimo R$ 1.518,00, both from
  the 1.x model's 2025 INSS table `BrTax.inss`).
Monthly base = self-employment / 12, at least the salário mínimo, at most the teto less the wage month (the employee's
wage fills the teto first); 20 % of it, 12 months.
-/

namespace BrGlobal.Social
open TaxKernel TaxKernel.Global AmerCommon BrGlobal

def inssEmp (w : Int) : Int := divR .down (2000 * pos w) BP
def sscF : Family := Family.withFamilyId ( employerFamily "2200 contribuição patronal (Lei 8.212 art. 22 I)" [{ name := "Contribuição patronal previdenciária", sched := Schedule.flat 2000 }] "Lei 8.212/1991 art. 22 I: 20 % of the total remuneration (no ceiling)") BrGlobal.FamilyIds.fam2200ContribuicaoPatronalLei8212Art22I

/-- Lei 8.212/1991 art. 22 III: "vinte por cento sobre o total das remunerações pagas ou creditadas
a qualquer título, no decorrer do mês, aos segurados contribuintes individuais que lhe prestem serviços".
The new amount key asserts that statutory recipient and service class; `ordinary` asserts that the
company is outside Simples CPP aggregation and other payroll relief. The aggregate is for one tax year. -/
def contractorEligible (g : CanonGlobal) : Bool :=
  -- LC 123/2006 art. 13 VI includes Lei 8.212/1991 art. 22 (incisos I–III) inside Simples Nacional CPP
  -- for non-Anexo IV activities; exclude both "simplesNacional" and "simples" regime strings/flags.
  let c := g.raw.getObjValD TaxKernel.K.«company».name
  let reg := TaxKernel.K.«regime».str g.raw
  let cReg := TaxKernel.K.«regime».str c
  TaxKernel.K.«socialContributionRegime».str c == "ordinary"
    && reg != "simplesNacional" && reg != "simples"
    && cReg != "simplesNacional" && cReg != "simples"
    && !(strList c "flags").contains "simplesNacional" && !(strList c "flags").contains "simples"
    && !(strList g.raw "flags").contains "simplesNacional" && !(strList g.raw "flags").contains "simples"

/-- Total remuneration paid or credited by the single legal entity (including internal `company.divisions[]`
when top-level `insuredIndividualServiceRemuneration` is absent/zero) to insured individual service providers
(Lei nº 8.212/1991 art. 22 caput & III, redação Lei nº 9.876/1999, in force 2025 & 2026;
held Planalto `l8212cons.htm`, SHA-256 f6360fe38512109450970c74972cc5ab55d808f07c634a64e50cd8ce479055bc). -/
def insuredIndividualServicePaid (g : CanonGlobal) : Int :=
  let c := g.raw.getObjValD TaxKernel.K.«company».name
  let top := pos (TaxKernel.K.«insuredIndividualServiceRemuneration».int c 0)
  if top > 0 then top
  else
    match c.getObjValD TaxKernel.K.«divisions».name with
    | .arr xs => xs.foldl (fun acc d => acc + pos (TaxKernel.K.«insuredIndividualServiceRemuneration».int d 0)) 0
    | _ => 0

def contractorF : Family :=
  { name := "2200 company contribution on individual service providers (Lei 8.212 art. 22 III)",
    covers := [.sscEmployer],
    run := fun _ g _ =>
      if g.entity != .company || !contractorEligible g then [] else
      let paid := insuredIndividualServicePaid g -- Lei 8.212/1991 art. 22 caput & III (single entity across divisions)
      if paid <= 0 then [] else
      [charge .sscEmployer "Contribuição patronal sobre serviços de contribuinte individual (20 %)"
        paid id (fun x => divR .down (x * 2000) BP)
        (event := "individual service providers") (level := .social) (bearer := .employer)
        (statute := "Lei 8.212/1991 art. 22 III: 20 % of remuneration paid or credited to insured individual contributors providing services; ordinary employer contribution regime asserted")] }

/-- Lei 8.212 art. 22 II a): "1% (um por cento) para as empresas em cuja atividade preponderante o risco de acidentes do
trabalho seja considerado leve" (2 % médio, 3 % grave): the lowest band is charged (the employer's activity is not an
input). -/
def rat : Contribution := { name := "RAT/GILRAT (risco leve)", sched := Schedule.flat 100 }

-- provenance: property (well-formedness of the parameter record)
theorem rat_valid : TaxKernel.Contribution.wf rat = true := by decide
/-- Lei 9.424/1996 art. 15: "O Salário-Educação ... é calculado com base na alíquota de 2,5% (dois e meio por cento)
sobre o total de remunerações pagas ou creditadas ... aos segurados empregados". -/
def salEdu : Contribution := { name := "Salário-educação", sched := Schedule.flat 250 }

-- provenance: property (well-formedness of the parameter record)
theorem salEdu_valid : TaxKernel.Contribution.wf salEdu = true := by decide
/-- Lei 8.212/1991 art. 22 II (a)-(c), wording of Lei 9.732/1998:
https://www.planalto.gov.br/ccivil_03/leis/l8212cons.htm
The Câmara current consolidated text says “a) 1% (um por cento) ... risco ... leve”,
“b) 2% (dois por cento) ... médio”, “c) 3% (três por cento) ... grave”.
The existing employerRiskClass (company riskClass) supplies the statutory class;
an absent or unrecognized class supplies no rate. FAP is not applied. -/
def ratForRisk (risk : RiskClassIn) : Option Contribution :=
  if risk == .num 1 then some rat
  else if risk == .num 2 then some { name := "RAT/GILRAT (risco médio)", sched := Schedule.flat 200 }
  else if risk == .num 3 then some { name := "RAT/GILRAT (risco grave)", sched := Schedule.flat 300 }
  else none

def ratStatute (risk : RiskClassIn) : String :=
  if risk == .num 2 then "Lei 8.212/1991 art. 22 II b): 2 % (risco médio); FAP not applied"
  else if risk == .num 3 then "Lei 8.212/1991 art. 22 II c): 3 % (risco grave); FAP not applied"
  else "Lei 8.212/1991 art. 22 II a): 1 % (risco leve; 2 % médio, 3 % grave)"

def ratF : Family :=
  { name := "2200 RAT/GILRAT (Lei 8.212 art. 22 II a))", id := some BrGlobal.FamilyIds.fam2200RatGilratLei8212Art22IiA, covers := [.sscEmployer],
    run := fun args g prev =>
      if g.entity == .company then
        let risk := (companyEmployer g).riskClass
        match ratForRisk risk with
        | some contribution =>
            (employerFamily "2200 RAT/GILRAT (Lei 8.212 art. 22 II a))"
              [contribution] (ratStatute risk)).run args g prev
        | none => []
      else
        (g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).flatMap fun (a, i) =>
          let risk := (employerOf g i).riskClass
          match ratForRisk risk with
          | some contribution =>
              [charge .sscEmployer contribution.name a.wages (baseShare 10000) (fun b => contribution.amount b)
                (event := s!"adult {i + 1}") (level := .social) (bearer := .employer)
                (statute := ratStatute risk)]
          | none => [] }

def seF : Family := Family.withFamilyId ( employerFamily "3000 salário-educação (Lei 9.424 art. 15)" [salEdu] "Lei 9.424/1996 art. 15: 2,5 % sobre o total de remunerações" (oecd := .payroll) (level := .central)) BrGlobal.FamilyIds.fam3000SalarioEducacaoLei9424Art15
/-- Salário mínimo 2025, centavos a month (the lower limit of the salário-de-contribuição, Lei 8.212 art. 28 § 3; the
first band limit of the 1.x model's 2025 INSS table). -/
def salMin : Int := 151800

/-- Monthly salário-de-contribuição of a contribuinte individual (centavos) for annual self-employment `se` and annual
wages `w` (reais): Lei 8.212/1991 art. 28 III, §§ 3º e 5º (held Câmara consolidation `lei8212_camara_current.html`,
SHA-256 e595af04a59bb8f95ecff6acc80bd15536047c2aed5d780a83eff9e40ccfa36b) and Decreto 3.048/1999 (RPS) art. 216 § 27-A
(wording of Decreto 10.410/2020, Câmara consolidation `decreto-3048-6-maio-1999-368532-normaatualizada-pe.html`,
SHA-256 05ac349e3c3b408c2d66bf2c34789f880e02147d82f5c9916565d7348f2af042: "no somatório de remunerações auferidas no
período de um mês"): both the minimum (`salMin`) and maximum (`BrTax.inss.ceiling`) apply to the sum of monthly
remunerations, so employee wages fill both the floor and the ceiling first. -/
def ciBase (se w : Int) : Int :=
  let wMonth := divR .down (pos w * 100) 12
  min (pos (BrTax.inss.ceiling - wMonth)) (max (divR .down (pos se * 100) 12) (pos (salMin - wMonth)))

/-- Lei 8.212 art. 21: 20 % of the monthly salário-de-contribuição, 12 months (reais, down). -/
def ciAnnual (se w : Int) : Int := if se ≤ 0 then 0 else divR .down (12 * 2000 * ciBase se w) (BP * 100)

def ciF : Family :=
  { name := "2300 contribuinte individual (Lei 8.212 art. 21)", covers := [.sscSelf],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      (g.household.adults.zipIdx.filter fun (a, _) => a.selfEmployment > 0).map fun (a, i) =>
        charge .sscSelf "Contribuição do contribuinte individual (20 %)" a.selfEmployment id (fun se => ciAnnual se a.wages)
          (event := s!"adult {i + 1}") (level := .social)
          (statute := "Lei 8.212/1991 art. 21 (20 %), art. 28 III, § 3 (salário mínimo R$ 1.518,00), § 5 (teto R$ 8.157,41 less the wage month)") }

def families : List Family := [sscF, ratF, seF, ciF]

def absent : List Absent :=
  []

def notes : List String := []

def isSimplesCompany (g : CanonGlobal) : Bool :=
  if g.entity != .company then false else
  let c := g.raw.getObjValD TaxKernel.K.«company».name
  let reg := TaxKernel.K.«regime».str g.raw
  let cReg := TaxKernel.K.«regime».str c
  reg == "simplesNacional" || reg == "simples"
    || cReg == "simplesNacional" || cReg == "simples"
    || (strList c "flags").contains "simplesNacional" || (strList c "flags").contains "simples"
    || (strList g.raw "flags").contains "simplesNacional" || (strList g.raw "flags").contains "simples"

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  -- LC 123/2006 art. 13 VI and § 3º: Simples Nacional Anexo I replaces art. 22 I-III CPP/RAT and dispenses salário-educação
  when (g.household.adults.any (·.wages > 0) || (g.entity == .company && g.company.payroll > 0 && !isSimplesCompany g))
    "employer 20 % (art. 22 I) and salário-educação 2.5 % charged; RAT only for a stated risk class, with FAP not applied; Sistema S and INCRA (sector-dependent) not modelled"
  ++ when (if g.entity == .company then g.company.payroll > 0 && !isSimplesCompany g && (ratForRisk (companyEmployer g).riskClass).isNone
       else (g.household.adults.zipIdx).any fun (a, i) => a.wages > 0 && (ratForRisk (employerOf g i).riskClass).isNone)
    "RAT/GILRAT: activity risk class absent or unrecognized; no rate selected"
  ++ when (g.household.adults.any (·.selfEmployment > 0))
    "contribuinte individual: selfEmployment read as the remuneration of 12 equal months; the 11 % / 5 % (MEI) plans (art. 21 § 2), the company's 20 % and 11 % withholding on services to companies (art. 22 III, Lei 10.666 art. 4) and the 13th wage in the teto not modelled"
  ++ when (g.entity == .company && insuredIndividualServicePaid g > 0
      && !contractorEligible g)
    "individual service providers: company art. 22 III contribution not computed; ordinary employer contribution regime must be asserted separately from Simples or payroll relief"


-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard inssEmp 100000 == 20000
#guard rat.amount 100000 == 1000
#guard ((ratForRisk (.num 2)).map (·.amount 100000)) == some 2000
#guard ((ratForRisk (.num 3)).map (·.amount 100000)) == some 3000
#guard ((ratForRisk (.num 1)).map (·.amount 100000)) == some 1000
#guard (ratForRisk (.num 0)).isNone
#guard salEdu.amount 100000 == 2500
#guard BrTax.inss.ceiling == 815741
#guard ciAnnual 60000 0 == 12000
#guard ciAnnual 200000 0 == 19577
#guard ciAnnual 10000 0 == 3643
#guard ciAnnual 60000 120000 == 0
#guard ciAnnual 60000 60000 == 7577
#guard ciAnnual 6000 30000 == 1200
#guard ciAnnual 6000 6000 == 2443
#guard ciAnnual 0 0 == 0

end BrGlobal.Social
