import TaxKernel.World
import TaxKernel.WellFormed

/-!
# Paraguay 2025: Impuesto a la Renta Personal (IRP), rentas de servicios personales and rentas del capital; IPS

Sources (read 2026-11-20):
* Ley 6380/2019 "De modernizacion y simplificacion del sistema tributario nacional", text served by the DNIT
  (`https://www.dnit.gov.py/web/portal-institucional/w/d-ley-n-6380-19`): arts. 43 (IDU), 60 (capital 8 %),
  62-69 (servicios personales), 139 (amounts in arts. 62 and 69 "podran ser actualizados por el Poder Ejecutivo").
  The DNIT decree list (`/web/portal-institucional/decretos`) shows no decree updating the art. 62/69 amounts, and its
  law list no amendment of arts. 62-69 (only Ley 7067/2023 on art. 100): the printed amounts are taken as in force.
* Ordinary employee IPS, both2025/2026: Ley98/1992 art2 replacing DL1860/1950 art17(a),
  "La cuota mensual de los trabajadores que será el9% (nueve por ciento) de sus salarios".
  Held official BACN HTML SHA25679d04aaa57c9bbd129c989f69da2b16b7566733a91d83165453ed5cec6a43767.
  Ley4169/2010 art1: "Suspéndase sine die la entrada en vigencia de la Ley Nº3.990/10"; held official
  HTML SHA256f78d5e5f8495c15ad1af2608a913d66da8890c692c4186a766a5b39253e6fc43.
  Full official URLs and condition map: owners/PY/WAGES_REVIEW.md, EMPLOYER_REVIEW.md and SOCIAL_CITES_REVIEW.md.
  No annually indexed minimum, special scheme or aguinaldo split is added here.

Unit: the individual (art. 62 "Toda persona fisica"). Amounts in guaranies.
-/

namespace PyTax
open TaxKernel

/-- National Paraguay, both2025/2026. Ley6380/2019 arts62,63,69:
"ingresos brutos gravados ... superior a G.80.000.000"; art63 excludes
"los aportes del trabajador ... al sistema de seguridad social creado o admitido por ley".
Current official act, read26November2026:
https://www.dnit.gov.py/web/portal-institucional/w/d-ley-n-6380-19
SHA256b25dca84562552ecee71a80e2d1c7c28a47e7cd35ece05b12f5f8eddbf43937c.
Official nonbinding interpretation, publishedJanuary-June2021, page1:
"para el cálculo del monto no alcanzado de ochenta millones ... excepto ...
los aportes del trabajador por jubilación y seguridad social".
https://www.dnit.gov.py/documents/47797/47809/IRP-RSP+Deducibilidad+de+aportes+voluntarios.pdf/65ed5e18-e086-8138-7912-40b1a9b552e5?t=1680726477966
SHA25606421980f421fe60ade9d540fe4c137dc76e682a45304cd6016499e78663d0b8.
Mandatory contributions reduce entry income; personal expenses and voluntary pension
payments do not. Separate employer-medical/aguinaldo facts and first-year expense timing
are not reconstructed. Article139 permits updates, not automatic wage indexation;
current official decree index reviewed for bothyears, no62/69amount update identified. -/
def threshold : Int := 80000000
/-- Art. 69: "Hasta G 50.000.000 8%; Desde G 50.000.001 hasta G 150.000.000 9%; Igual o mayor a G 150.000.001 10%",
applied band by band ("a la porcion de renta neta comprendida en cada tramo"). -/
def art69 : Schedule := Schedule.ofList [(0, 800), (50000000, 900), (150000000, 1000)]

-- provenance: property (well-formedness of the parameter record)
theorem art69_valid : TaxKernel.Schedule.wf art69 = true := by decide
/-- Art. 60: "La tasa aplicable para las rentas y ganancias del capital sera del 8% (ocho por ciento)". -/
def capitalRate : Int := 800
/-- Art. 56 num. 10 (src/l6380page.txt, sha256 4a2790db…): exonerated are "Los intereses, los rendimientos y las
utilidades provenientes del mayor valor, obtenidos por la negociación de títulos y valores a través de las Bolsas de
Valores reguladas por la Comisión Nacional de Valores" (num. 9 the same for listed bonds). The contract's `capitalGains`
are gains on long-held listed shares (cmp/shared/CONTRACT.md: "domestic, long-held listed shares"), so they are
exempt. Fix 2026-11-21 (found by the R2 Americas builder, PROGRESS_AMERICAS.md pass 11; confirmed from the text):
the model charged them 8 % (art. 60). -/
def listedGainsExempt : Bool := true
/-- Art. 43 num. 1: IDU "8% (ocho por ciento) cuando el perceptor de los dividendos ... sea una persona fisica ...
residente en el pais". -/
def iduRate : Int := 800
/-- Ley98/1992 art2/replacedDL1860art17(a): worker9%; Ley4169/2010 art1. Fixed2025/2026. -/
def ipsRate : Int := 900

structure Person where
  gross : Int
  ips : Int
  rentaBruta : Int
  rentaNeta : Int
  liable : Bool
  tax : Int
  deriving Repr

/-- Servicios personales of one person. `expenses` = documented deductible expenditure of art. 64 (personal and
family spending on food, clothing, housing, health, education ...), an optional input (default 0). -/
def person (wage se expenses : Int) : Person :=
  let gross := pos wage + pos se
  let ips := divR .halfUp (pos wage * ipsRate) BP
  -- art. 63: the worker's social-security contributions are excluded from the renta bruta
  let rentaBruta := pos (gross - ips)
  let rentaNeta := pos (rentaBruta - pos expenses)
  let liable := decide (rentaBruta > threshold)
  let tax := if liable then art69.tax { mode := .halfUp, step := 1 } rentaNeta else 0
  { gross, ips, rentaBruta, rentaNeta, liable, tax }

/-- Ley 6380/2019 art. 59(2)(a): "El 50% (cincuenta por ciento) del precio de arrendamiento";
art. 60: "La tasa ... sera del 8% (ocho por ciento)". Fixed provisions for 2025 and 2026.
`rentalIncome` is private immovable-property rent excluding VAT; the statutory 50% option is used.
DNIT current law fetched 2026-11-26: https://www.dnit.gov.py/web/portal-institucional/w/d-ley-n-6380-19
SHA256 b25dca84562552ecee71a80e2d1c7c28a47e7cd35ece05b12f5f8eddbf43937c.
The alternative documented-expense method is not represented by this input. -/
def rentalTax (rent : Int) : Int := divR .halfUp (pos rent * capitalRate) (2 * BP)

def out (c : HouseholdLine) : Out :=
  let n := c.adults.length
  let sh := fun (x : Int) => if n == 2 then [half1 x, half2 x] else [x]
  let exps := (c.int? "pyDeductibleExpenses").getD 0
  let ps := ((c.adults.zip (sh exps))).map fun (a, e) => person a.wages a.selfEmployment e
  let labour := sumInts (ps.map (·.tax))
  let idu := divR .halfUp (pos c.dividends * iduRate) BP
  let capital := rentalTax c.rentalIncome + divR .halfUp ((if listedGainsExempt then 0 else pos c.capitalGains) * capitalRate) BP
  let unsup :=
    ["art. 64 deductible personal and family expenses taken as 0 (pass pyDeductibleExpenses, household total, split equally): with documented spending the IRP falls towards a tax on saving",
     "IPS 9 % of ordinary insured wages: Ley98/1992 art2/replacedDL1860art17(a), Ley4169/2010 art1; fixed2025/2026. Aguinaldo split, monthly minimum contribution base and special schemes are not modelled.",
     "first year of liability (art. 62: expenses only from the day after the threshold is passed) not modelled: steady state"] ++
    (if c.interest != 0 then ["interest: arts. 57-60 exemptions not checked; not taxed"] else []) ++
    (if c.rentalIncome != 0 then ["rent: art. 59(2)(a) 50 % base, art. 60 8 % rate; rentalIncome excludes VAT; alternative documented-expense method not modelled"] else []) ++
    (if c.capitalGains != 0 then ["capitalGains (long-held listed shares, traded through the Bolsa): exempt, art. 56 num. 10; gains on other assets (8 % on the lesser of 30 % of the price and the gain, arts. 59-60) are not in the contract"] else []) ++
    (if c.adults.any (·.pension != 0) then ["pensions: not modelled"] else [])
  Out.make c "PY" "PYG" (labour + capital) (surtaxes := [("IDU_dividendos", idu)])
    (employeeSocial := sumInts (ps.map (·.ips)))
    (detail := [Out.d "taxableIncome" (sumInts (ps.map (·.rentaNeta))),
                Out.d "rentaBruta" (sumInts (ps.map (·.rentaBruta))),
                Out.d "irpServicios" labour, Out.d "irpCapital" capital,
                Out.d "liablePersons" (ps.filter (·.liable)).length])
    (unsupported := unsup)

def country : Country :=
  { code := "PY", name := "Paraguay (IRP servicios personales y capital; IDU; IPS)", currency := "PYG", year := "2025",
    compute := out }

/- Entry uses taxable gross after compulsory worker contributions; expense deductions do not alter it. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (person 80000000 0 0).tax == 0
#guard (person 80000001 0 0).tax == 0
#guard (person 87912088 0 0).tax == 0
#guard (person 87912089 0 0).tax == 6700000
#guard (person 0 80000001 0).tax == 6700000
/- Listed-share gains exempt (art. 56 num. 10), rent at 8 % of its 50 % base: G 10.000.000 of each -> IRP capital 400.000. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (out { id := "p", adults := [{ wages := 0 }], capitalGains := 10000000, rentalIncome := 10000000 }).incomeTax == 400000

end PyTax
