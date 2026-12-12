import HnGlobal.Pit
import TaxKernel.WellFormed

/-!
# Honduras 2025: employer IHSS contributions (2200); INFOP grade C

Sources (`hn/law/`, ARCHIVE_INDEX.tsv):
* **Decreto 48-2024**, Ley para la Regulación de las Aportaciones y Cotizaciones del IHSS (La Gaceta 36,545, 28 May 2024,
  in force on publication, art. 4): **art. 1** IVM "la tasa de cotización será el tres punto cinco por ciento (3.5%) para
  el empleador, de dos puntos cinco por ciento (2.5%) para el trabajador ... Estos porcentajes se aplicarán sobre los
  techos de cotización vigentes para este régimen"; **art. 2** techos for 2025: IVM L. 11,903.13 and EM L. 11,903.13 (a
  month). Its considerandos record that the Sala Constitucional struck down the whole Ley Marco del Sistema de
  Protección Social (Decreto 56-2015; sentence published 27 Oct 2022).
* **Reglamento de Aplicación de la Ley del Seguro Social** (Acuerdo 193 of 17 Dec 1971, TSC and BVS copies) **art. 28**:
  enfermedad, accidente común, maternidad, accidente de trabajo y enfermedad profesional: "Los patronos ... aportarán una
  cotización equivalente al 5% de los salarios de sus trabajadores" (art. 31: rates may change by Junta Directiva
  agreement; no change found; the EM ceiling of Decreto 48-2024 art. 2 applies).
Each rate on the wage up to 12 x L. 11,903.13 = L. 142,837 a year (whole lempiras, down). The 13th and 14th month
salaries are not split from the wage (the 1.x model does not split them either). Not modelled: INFOP 1 % (Ley del
INFOP, not held: C row); RAP employer 1.5 % (Ley Marco struck down; the RAP is a privately managed individual-account
scheme, not a tax in the OECD sense).

**Owner review (2026-11-26):** Held official IAIP copy, an archived copy 2025-12-02,
`hn/law/ley_infop_iaip_wb20251202.pdf`, SHA256
e66bbdd13ea558f06858a492857728a96593d21fe3c1fd61b977085c3a241d46.
Original art. 23 said "Las empresas que ocupen cinco (5) o más trabajadores ... el uno por
ciento (1%)". Decreto 194-2002 art. 11 replaces art. 23 with "Las empresas que aporten
mensualmente ... el uno por ciento (1%) ... podrán deducir dicho aporte de la renta
bruta". Art. 24 still says "Las empresas con un capital en giro mayor de veinte mil
lempiras (L.20,000.00) aportarán ... el uno por ciento (1%) ... aunque empleen menos de
cinco (5) trabajadores". `Company` has employees, equity and assets, but not capital
in operation; a household line has no employer class. No unconditional 2025 employer
charge is established from these inputs. The 2026 amendment chain is unread. INFOP
therefore stays uncomputed on both year keys until that fact and the current law are read.
Official held-copy URL: https://portalunico.iaip.gob.hn/ver_archivo/MTQwNDYzNg==

-/

namespace HnGlobal.Social
open TaxKernel TaxKernel.Global AmerCommon HnGlobal

/-- 12 x L. 11,903.13 (Decreto 48-2024 art. 2, 2025), whole lempiras down. -/
def techo : Int := 142837

def em : Contribution := Contribution.flatCapped "IHSS Enfermedad y Maternidad (patrono)" 500 techo

-- provenance: property (well-formedness of the parameter record)
theorem em_valid : TaxKernel.Contribution.wf em = true := by decide
def ivm : Contribution := Contribution.flatCapped "IHSS Invalidez, Vejez y Muerte (patrono)" 350 techo

-- provenance: property (well-formedness of the parameter record)
theorem ivm_valid : TaxKernel.Contribution.wf ivm = true := by decide

def sscF : Family := employerFamily "2200 IHSS employer contributions" [em, ivm] "Reglamento de Aplicación de la Ley del Seguro Social art. 28 (EM 5 %); Decreto 48-2024 art. 1 (IVM 3.5 %), art. 2 (techos 2025 L. 11,903.13 a month)"

def infop : Contribution := { name := "INFOP (patrono, 1 %)", sched := Schedule.flat 100 }

-- provenance: property (well-formedness of the parameter record)
theorem infop_valid : TaxKernel.Contribution.wf infop = true := by decide
def infopF : Family := employerFamily "3000 INFOP" [infop] "Ley del INFOP (Decreto 10 de 1972) art. 23 as reformed by Decreto 194-2002 art. 11, art. 24: 1 % of wages earned" (inBp := 10000) (oecd := .payroll) (level := .central)

def families : List Family := [sscF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (g.household.adults.any (·.wages > 0) || g.entity == .company) "IHSS employer EM 5 % and IVM 3.5 % on the wage up to 12 monthly ceilings (13th/14th month not split); INFOP employer contribution uncomputed: capital in operation is not an input; RAP 1.5 % treated as non-tax"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard em.amount 100000 == 5000
#guard ivm.amount 100000 == 3500
#guard ivm.amount 1000000 == ivm.amount techo
#guard em.amount 1000000 == em.amount techo
#guard infop.amount 1000000 == 10000

/-! ## 2026 RAP FOVIIF employer contribution (1.5 % above IHSS IVM ceiling L 11,903.13/month)

Sources (national rules, fiscal year 2026):
* **Ley del RAP** (Decreto 107-2013, official RAP copy SHA256 `7463688dad416620e2e45458b35e600b2635d4bce148c56215f310e6ba9edb47`)
  **arts. 42-43** as reformed by **Decreto 47-2024 art. 16** (La Gaceta 36,545, 28 May 2024; official TSC copy
  `https://www.tsc.gob.hn/web/leyes/Decreto-47-2024.pdf`, SHA256 `ca771eac54525484202b1d2fbca6427119cc6da0ec34e0a71415da272c3a25ffc`):
  art. 42 removes the former 10-worker minimum ("Todo patrono, persona natural o jurídica, está obligado a inscribirse e
  inscribir a sus trabajadores en el registro de cotizantes del Régimen de Aportaciones Privadas (RAP)"); art. 43 mandates
  "retener el uno punto cinco por ciento (1.5%) del salario mensual ordinario de cada trabajador ... juntamente con la
  aportación patronal del uno punto cinco por ciento (1.5%) para totalizar el tres por ciento (3%) ... sobre el monto que
  exceda el techo establecido para las contribuciones destinadas al Régimen de Invalidez, Vejez y Muerte (IVM) del Instituto
  Hondureño de Seguridad Social (IHSS)."
* **RAP Comunicado de Techos 2026** (Tegucigalpa, M.D.C., 12 May 2026; official URL
  `https://www.rap.hn/wp-content/uploads/2026/05/Comunicado-de-Techos-2026.pdf`, an archived copy `20261010033935`,
  SHA256 `53d44690b28e1119f23fb68aa4b111378b719865315ed395c83fa633a7e28f48`):
  "A partir de enero de 2026, el cálculo deberá realizarse bajo los siguientes parámetros: Piso de cotización establecido:
  L 11,903.13; Aportación patronal: 1.5% del salario ordinario que exceda el piso mencionado; Cotización del trabajador:
  1.5% del salario ordinario que exceda el piso mencionado." Also confirms that the FOVIIF floor equals "el techo establecido
  por el Instituto Hondureño de Seguridad Social (IHSS), correspondiente al Régimen de IVM".
* Conditions: compulsory for all employers and workers (art. 42; modelled by default `hnRAPMember1/2 = true`, explicit `false`
  excludes non-covered workers); ordinary monthly wage exceeding L 11,903.13 (modelled on annual wage / 12; 13th/14th month
  salaries not split). The separate Fondo de Reserva Laboral (4 % employer up to L 57,896.16/month under Decreto 47-2024 art. 4)
  is an individual labour-severance reserve account, not an OECD 2200 social security contribution. -/

/-- 2026 RAP FOVIIF employer contribution: 1.5 % on monthly ordinary wage above L 11,903.13 (Decreto 47-2024 art. 16; RAP Comunicado de Techos 2026). -/
def employerRap2026 (annualWage : Int) : Int :=
  HnTax.employeeContributionAt2025 0 false true annualWage

def rapStatute26 : String :=
  "Ley del RAP (Decreto 107-2013) arts. 42-43 as reformed by Decreto 47-2024 art. 16 (La Gaceta 36,545, 28 May 2024); RAP Comunicado de Techos 2026 (12 May 2026): 1.5 % employer FOVIIF contribution on ordinary wage exceeding IHSS IVM ceiling L 11,903.13/month"

def rapF26 : Family :=
  { name := "2200 RAP FOVIIF employer contributions", covers := [.sscEmployer],
    run := fun _ g _ =>
      if g.entity == .company then
        [charge .sscEmployer "RAP FOVIIF (patrono, 1.5 %)" g.company.payroll id
          (fun _ => payrollAmount employerRap2026 g.company)
          (event := "payroll") (level := .social) (bearer := .entity) (statute := rapStatute26)]
      else
        (g.household.adults.zipIdx.filter fun (a, i) =>
          a.wages > 0 && (g.household.bool? (if i == 0 then "hnRAPMember1" else "hnRAPMember2")).getD true).map fun (a, i) =>
          charge .sscEmployer "RAP FOVIIF (patrono, 1.5 %)" a.wages id employerRap2026
            (event := s!"adult {i + 1}") (level := .social) (bearer := .employer) (statute := rapStatute26) }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard employerRap2026 100000 == 0
#guard employerRap2026 165819 == 345
#guard employerRap2026 331638 == 2832
#guard employerRap2026 663276 == 7807
#guard employerRap2026 1658190 == 22730

end HnGlobal.Social
