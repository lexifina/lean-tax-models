import HnGlobal.Pit

/-!
# Honduras 2025: employer IHSS contributions (2200); INFOP incomplete

Sources (ARCHIVE_INDEX.tsv):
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

**Owner review (2026-11-26):** Held official IAIP copy, copy of 2025-12-02,
SHA256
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
def ivm : Contribution := Contribution.flatCapped "IHSS Invalidez, Vejez y Muerte (patrono)" 350 techo

def sscF : Family := employerFamily "2200 IHSS employer contributions" [em, ivm] "Reglamento de Aplicación de la Ley del Seguro Social art. 28 (EM 5 %); Decreto 48-2024 art. 1 (IVM 3.5 %), art. 2 (techos 2025 L. 11,903.13 a month)"

def infop : Contribution := { name := "INFOP (patrono, 1 %)", sched := Schedule.flat 100 }
def infopF : Family := employerFamily "3000 INFOP" [infop] "Ley del INFOP (Decreto 10 de 1972) art. 23 as reformed by Decreto 194-2002 art. 11, art. 24: 1 % of wages earned" (inBp := 10000) (oecd := .payroll) (level := .central)

def families : List Family := [sscF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (g.household.adults.any (·.wages > 0) || g.entity == .company) "IHSS employer EM 5 % and IVM 3.5 % on the wage up to 12 monthly ceilings (13th/14th month not split); INFOP employer contribution uncomputed: capital in operation is not an input; RAP 1.5 % treated as non-tax"

#guard em.amount 100000 == 5000
#guard ivm.amount 100000 == 3500
#guard ivm.amount 1000000 == ivm.amount techo
#guard em.amount 1000000 == em.amount techo
#guard infop.amount 1000000 == 10000

end HnGlobal.Social
