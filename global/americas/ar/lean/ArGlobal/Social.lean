import ArGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Argentina 2025: employer contributions to the national social security subsystems (2200); obra social and ART grade C

Source: Ley 27.541 (Ley de Solidaridad Social y Reactivación Productiva), texto actualizado, InfoLEG (fetched 2026-11-21;
`ar/law/ley27541_texact.htm`). Grade A.
* **art. 19**: the employer contributions to INSSJP (ley 19.032), Fondo Nacional de Empleo (24.013), SIPA (24.241) and
  Asignaciones Familiares (24.714): "a) Veinte con cuarenta centésimos (20,40%) para los empleadores pertenecientes al
  sector privado cuya actividad principal encuadre en el sector 'Servicios' o en el sector 'Comercio' ... siempre que sus
  ventas totales anuales superen ... empresa mediana tramo 2 ...; b) Dieciocho por ciento (18%) para los restantes
  empleadores pertenecientes al sector privado". The employer's sector and size are not in the line: 18 % (flagged).
* **art. 22**: "se detraerá mensualmente, por cada uno de los trabajadores, un importe de pesos siete mil tres con
  sesenta y ocho centavos ($ 7.003,68)", and 50 % of it from each semi-annual SAC installment: 13 x 7,003.68 =
  91,047.84 a year when the annual wage includes the SAC (read so). No ceiling applies to employer contributions.

Obra social (added in pass 3): Ley 23.660 (Obras Sociales), texto actualizado InfoLEG (`ar/law/ley23660_texact.htm`,
fetched 2026-11-21) **art. 16 a)**: "Una contribución a cargo del empleador equivalente al seis por ciento (6%) de la
remuneración de los trabajadores que presten servicios en relación de dependencia". Charged on the whole wage (SAC
included), without the art. 22 detracción of Ley 27.541 (which applies to the art. 19 contributions). Grade A. The ART
(riesgos del trabajo) premium is a private insurance price, not a tax: not modelled.
-/

namespace ArGlobal.Social
open TaxKernel TaxKernel.Global AmerCommon ArGlobal

/-- Annual deduction (centavos): 12 months + 2 x 50 % on the SAC installments = 13 x $7,003.68. -/
def detraccion : Int := 13 * 700368

/-- Employer contributions, 18 % of the annual wage less the art. 22 deduction (pesos, down). -/
def employerAr (w : Int) : Int := if w ≤ 0 then 0 else divR .down (1800 * pos (pos w * 100 - detraccion)) (BP * 100)

/-- Ley27.541arts19(a)/(b),22,23. InfoLEG updatedprimarytext read.
https://servicios.infoleg.gob.ar/infolegInternet/anexos/330000-334999/333564/texact.htm
arHigherEmployerRate declares all19(a)conditions: qualifyingprivatecommerce/services,
annualsales above applicable mediumtier2threshold, andnostatutoryinstitutionexception.
Ordinarynoneducational2025profile only; recognisedprivateschools remain governed
by the extendedart24exception. No currentturnover-to-SMEclassification inference.
Art23 additional10000monthly employer-widebase deduction applies to payrolls
with at most25employees. Companycount is assumedconstant for12months; unknown0
headcount does not establish eligibility. Existingindividualbase convention retained. -/
def employerRate2025 (g : CanonGlobal) : Int :=
  if g.year == 2025 && (g.raw.getObjValAs? Bool "arHigherEmployerRate").toOption.getD false
  then 2040 else 1800

def employerArAt (rate w : Int) : Int :=
  if w <= 0 then 0 else divR .down (rate * pos (pos w * 100 - detraccion)) (BP * 100)

def employerCompany2025 (g : CanonGlobal) : Int :=
  let rate := employerRate2025 g
  let gross := payrollAmount (employerArAt rate) g.company
  if g.year == 2025 && g.company.employees > 0 && g.company.employees <= 25 then
    pos (gross - divR .down (rate * 120000) BP)
  else gross

/- National,2025/2026: Ley24.241 arts2(d)(1.1),3(a)(2),10 excludes the declared
partner from compulsory dependent SIPA. Ley27.541 art20: "se distribuirán en igual
proporción a la aplicable hasta el momento de entrada en vigencia de la presente ley".
Art19 gives "Dieciocho por ciento (18%)" / "Veinte con cuarenta centésimos (20,40%)".
Held official text ar/law/ley27541_texact.htm, current snapshot fetched2026-11-21:
https://servicios.infoleg.gob.ar/infolegInternet/anexos/330000-334999/333564/texact.htm
SHA256 59c6a6fa8f4e0cbd1f904cc47291178a5abe81137c905484de7aa93a4aa8afc1.
Allocation source: official ARCA SICOSS47R9, published2026-11-02,
https://www.arca.gob.ar/aplicativos/seguridadSocial/archivos/sicoss_v47_r9-master.zip
SHA256 30506e37e409743aa3be62de31f18a8a9dfefe431ead36bacb6853d50a5b79e4.
02Alicuotas_Generales: "Contribución SIJP" / subsystem total, Regimen1(SIPA),
TipoEmpresa1(art19b):107700/180000 of18%=10.77%(1077bp);
TipoEmpresa4(art19a):123500/204000 of20.40%=12.35%(1235bp).
Both TipoOS1/4 rows agree; VigenciaDesde201901/Hasta999999 covers2025 and2026.
Ratios cancel Access currency storage scaling; no indexed figure is carried forward.
Adult arPartnerEmployerRateBp declares the applicable art19 rate and ordinary private,
noneducational status for all represented periods in either 2025 or 2026. All wages
must be declared from that single payer. An explicit global arHigherEmployerRate
must agree; an absent global flag does not negate the adult's declared classification.
Partial/missing/conflicting payer facts retain the legacy rate, with no employer SIPA
exclusion. A valid classification keeps the full ordinary rate unless the partner
conditions also hold. Existing art22 base convention is retained; other employer
subsystems and independent contributions are not exempted by this rule. -/
def declaredPartnerPayerRate (g : CanonGlobal) (i : Nat) : Option Int :=
  let a := g.household.adults.getD i default
  let rawAdults := (g.household.raw.getObjValAs? (Array Lean.Json) "adults").toOption.getD #[]
  let rawAdult := rawAdults.getD i Lean.Json.null
  let declared := (rawAdult.getObjValAs? Int "arPartnerEmployerRateBp").toOption.getD 0
  let conflicting := match (g.raw.getObjValAs? Bool "arHigherEmployerRate").toOption with
    | some higher => higher != (declared == 2040)
    | none => false
  if (g.year != 2025 && g.year != 2026) || a.age < 18 || a.wages <= 0 ||
      (rawAdult.getObjValAs? Int "arPartnerWages").toOption.getD 0 != a.wages ||
      (declared != 1800 && declared != 2040) || conflicting then none
  else some declared -- Ley27.541 art19(a)/(b): declared private payer classification.

def partnerEmployerSipaExcluded (g : CanonGlobal) (i : Nat) : Bool :=
  (declaredPartnerPayerRate g i).isSome &&
    ArTax.excludedPartnerWages g.household i == (g.household.adults.getD i default).wages

/-- RG 712/99 t.o. RG 3834 Anexo II: for a re-employed SIPA retiree («Condición Jubilado») only the SIPA (jubilación)
component of the Ley 27.541 art. 19 contribution is assessed (INSSJP, asignaciones familiares, FNE at 0 %): 10.77 % (19 b))
or 12.35 % (19 a)) to October 2026 and 10.17 % or 11.74 % from November 2026 (RG ARCA 5907/2026 art. 18), here
averaged over the year: 10.67 % or 12.25 %. 2026. -/
def arRetireeG (g : CanonGlobal) (i : Nat) : Bool :=
  match g.household.adults[i]? with
  | some a => g.year == 2026 && a.wages > 0 &&
      (match ((TaxKernel.K.«adults».arr g.household.raw)[i]?.getD Lean.Json.null).getObjValD TaxKernel.K.«arCondicionJubilado».name with
       | .bool b => b | _ => a.pension > 0)
  | none => false

def employerPartnerRate (g : CanonGlobal) (i : Nat) : Int :=
  let rate := (declaredPartnerPayerRate g i).getD (employerRate2025 g)
  if arRetireeG g i then (if rate == 2040 then 1225 else 1067) else
  if !partnerEmployerSipaExcluded g i then rate -- Ley24.241 art2(d)(1.1): ordinary rate otherwise.
  else if rate == 1800 then rate - 1077 -- Ley27.541 art20; SICOSS Contribución SIJP, 2025/2026.
  else if rate == 2040 then rate - 1235 -- Same operative allocation, art19(a) employer.
  else rate

def sscF : Family :=
  { name := "2200 contribuciones patronales (SIPA, INSSJP, FNE, asignaciones familiares)", covers := [.sscEmployer],
    run := fun _ g _ =>
      if g.entity == .company then
        [charge .sscEmployer "Contribuciones patronales" g.company.payroll id (fun _ => employerCompany2025 g)
          (event := "payroll") (level := .social) (bearer := .entity) (statute := if g.year == 2025 then "Ley27.541arts19(a)/(b),22/23:18%or20.40%bydeclaredclassification;10000monthlyemployerbase deduction forup to25employees;individual7003.68x13deduction" else "Ley 27.541 arts. 19 b) (18 %), 22")]
      else
        (g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, i) =>
          charge .sscEmployer "Contribuciones patronales" a.wages id (employerArAt (employerPartnerRate g i)) (event := s!"adult {i + 1}") (level := .social)
            (bearer := .employer) (statute := if partnerEmployerSipaExcluded g i then
              "Ley24.241arts2(d)(1.1),3(a)(2),10;Ley27.541arts19/20/22:dependentSIPAcomponentexcludedforcompletequalifiedpartnerpay;ARCA SICOSS Contribución SIJP allocation1077/1235bp;otherfundsretained"
              else if (declaredPartnerPayerRate g i).isSome then
                "Ley27.541arts19(a)/(b),22:fullordinary18%or20.40%bydeclaredsinglepayerclassification;7003.68monthlydeductionx13withSAC"
              else if g.year == 2025 then "Ley27.541arts19(a)/(b),22:18%or20.40%bydeclaredclassification;7003.68monthlydeductionx13withSAC" else "Ley 27.541 art. 19 b) 18 %; art. 22 detracción $7.003,68 por mes (x 13 con el SAC)") }


/-- Ley 23.660 art. 16 a): "Una contribución a cargo del empleador equivalente al seis por ciento (6%) de la
remuneración de los trabajadores que presten servicios en relación de dependencia". -/
def obraSocial : Contribution := { name := "Obra social (contribución del empleador)", sched := Schedule.flat 600 }

-- provenance: property (well-formedness of the parameter record)
theorem obraSocial_valid : TaxKernel.Contribution.wf obraSocial = true := by decide
def osF0 : Family := employerFamily "2200 obra social (employer)" [obraSocial] "Ley 23.660 art. 16 a): 6 % de la remuneración (texto actualizado, InfoLEG)"
/-- RG 3834 Anexo II: obra social for «Condición Jubilado» «a tasa CERO (0)»: the retiree is covered as a pensioner. -/
def osF : Family :=
  { osF0 with run := fun a g p => (osF0.run a g p).filter fun ch =>
      !((List.range g.household.adults.length).any fun i => arRetireeG g i && ch.event == s!"adult {i + 1}") }

def families : List Family := [sscF, osF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if g.year == 2025 then
    ["2025ordinarynoneducationalemployerprofile: arHigherEmployerRate declares final19(a)sector/sales/institutionclassification; a complete adult single-payer declaration can also establish18%or20.40%, otherwise18%. AnnualwagesincludeSAC;companycount/payconstant12months,art23employer-wide10000monthlybase deduction for1..25workers. Article22minimumcontributionbase underLaw24.241art9, part-timeproration, enhancedsectoral17509.20deduction andrecognisedschoolart24regime remainunrepresented. Employer-wideart23deduction is not allocated to individualhouseholdworkers without fullpayrollfacts. Obra social6%unchanged;ARTprivateinsurance excluded."]
  else
  when (g.household.adults.any (·.wages > 0) || g.entity == .company) "2026 employer contributions use 18 % (art. 19 b)) by default; a complete adult single-payer declaration establishes 18 % or 20.40 % (art. 19 a)) before any qualified SIPA exclusion. The global higher-rate flag alone remains unimplemented in this year. Annual wages include the SAC; other base adjustments and employer-wide deductions need full payroll facts."
  ++ when (g.household.adults.any (·.wages > 0) || g.entity == .company) "obra social employer contribution 6 % on the whole wage (no detracción, no ceiling); the ART premium (insurance price) is not modelled")
  ++ ArTax.partnerSipaNotes g.household
  ++ when (g.household.adults.any (·.selfEmployment > 0))
    "2300 monotributo: qualifying enrolled sole self-employed profile; gross receipts select A..K, no adherents, 12 identical monthly payments from the published snapshot for the year. Other eligibility/category/period facts, provincial professional coverage and special regimes are unrepresented. General autonomous contributions above category K remain uncomputed; wage/pension concurrent cases need their distinct coverage facts."

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard detraccion == 9104784
#guard employerAr 0 == 0
#guard employerAr 10000000 == 1783611
#guard obraSocial.amount 1000000 == 60000

end ArGlobal.Social

-- B3 social statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/ley23660_texact.txt: "ndencia; (Inciso sustituido por art. 23 de la Ley N° 25.239 B.O. 31/12/1999). ( Nota Infoleg : por art. 80 de la Ley N° 25.565 B.O. 21/3/2002, se restituye al (6 %) la alícuota en concepto de contribu", quoted; employer 6 %): earnings 10,000 and 50,000, below any ceiling, bear 600 and 3,000
#guard ArGlobal.Social.obraSocial.amount 10000 == 600
#guard ArGlobal.Social.obraSocial.amount 50000 == 3000
-- B3 social statute tests: end
