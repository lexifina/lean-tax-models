import TaxKernel.World
import TaxKernel.Global.Types
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Equatorial Guinea: Impuesto sobre Sueldos y Salarios (ISS), 2025

Access tier B (rescue pass 3, 2026-11-20). Statute text: **Ley núm. 1/2024, de fecha 19 de noviembre, General Tributaria
de la República de Guinea Ecuatorial**, as printed by the Boletín Oficial del Estado ("Imprime: Dirección General del
BOE, Presidencia del Gobierno", 268 pages, signed in Malabo on 19 November 2024; in force on publication, Disposición
final; it repeals Ley 4/2004, Disposición derogatoria primera). The copy reached is a scan of that BOE print with a law
firm's watermark on every page, published by the firm on its own site (`jonesandsacristan.es/assets/uploads/
leytributaria.pdf`, found through the site's own public law search; sha256 442b86ac…; OCR spa + page images;
`gq/law/rescue3/`). Why B and not A: secondary host (the Ministry of Finance's current site, minhacienda-gob.com,
still offers only Ley 4/2004 under "Ley Tributaria"), and the 2025 budget law was not reached (the 2026 budget law,
Ley 9/2025, cites Ley 1/2024 art. 94 only). Version: Ley 1/2024 as enacted (19 Nov 2024), no later amendment seen.

* art. 122: the ISS "grava los ingresos netos obtenidos por las personas físicas, que trabajan por cuenta ajena".
  art. 123(1): "Los sueldos, salarios, emolumentos y remuneraciones similares o conexas, así como las rentas
  vitalicias, estarán sujetos". art. 128(1): the base takes "el monto neto de los sueldos, salarios, dietas,
  remuneraciones, emolumentos, pensiones, rentas vitalicias y similares".
* art. 129: deductible: (1) employer pension-fund retentions for expatriates (limit), (2) "Las cotizaciones a los seguros
  sociales obligatorios de INSESO, a cargo del empleado", (3) the employee's Fondo de protección al trabajador.
* art. 130(1) (read on the page image, BOE p. 92): "gravará el total de la renta neta anual imponible con arreglo al
  siguiente baremo": De 0 a 1.400.000 0 % Exento; De 1.400.001 a 5.000.000 10 % 360.000; De 5.000.001 a 12.500.000
  15 % 1.485.000; De 12.500.001 a 20.000.000 20 % 2.985.000; Más de 20.000.000 25 %. (The "Impuesto" column is the
  cumulative tax at each band's top: checked below.) art. 130(3): non-residents 15 % of gross.
* art. 105(1)(a): IRCM withheld at "10% sobre las rentas percibidas por las personas físicas residentes".
* art. 29: optional Declaración Global de Rentas Anuales (art. 133(3): withholding is a payment on account only "siempre
  y cuando que el contribuyente opte por la declaración global"): 20 % professional expenses capped at the annual
  Salario Mínimo Interprofesional (29(5)); exempt up to the annual SMI (29(6)). The SMI is fixed outside this law (not
  reached): the DGRA option is not modelled.

Household mapping: each adult's `wages` + `pension` = ISS base (residents, annual baremo; actual employee-borne INSESO and FPT annual amounts
are deducted when supplied per adult (art. 129(2)-(3)); automatic computation not modelled); `dividends` + `interest` at 10 %. Rounding: not printed; whole francs
down. Ley 4/2004 art. 252 (repealed; ministry print, minhacienda-gob.com media/stream/8243) is kept for comparison only.
-/

namespace GqTax
open TaxKernel

/-- Ley 1/2024 art. 130(1): annual baremo (FCFA; each rate applies above the lower bound). -/
def baremo : Schedule := Schedule.ofList [(0, 0), (1400000, 1000), (5000000, 1500), (12500000, 2000), (20000000, 2500)]

-- provenance: property (well-formedness of the parameter record)
theorem baremo_valid : TaxKernel.Schedule.wf baremo = true := by decide

def issTax (base : Int) : Int := baremo.tax (Rule.downTo 1) (pos base)

/-- art. 105(1)(a): residents' capital-income withholding, 10 %. -/
def ircmTax (x : Int) : Int := pos x * 10 / 100

/-- Repealed Ley 4/2004 art. 252(1) baremo (comparison only). -/
def baremo2004 : Schedule := Schedule.ofList
  [(0, 0), (1000000, 1000), (3000000, 1500), (5000000, 2000), (10000000, 2500), (15000000, 3000), (20000000, 3500)]

-- provenance: property (well-formedness of the parameter record)
theorem baremo2004_valid : TaxKernel.Schedule.wf baremo2004 = true := by decide
/-- Ley 4/2004 art. 252(2) read as a 20 % professional-expense deduction from the base (comparison only). -/
def tax2004 (gross : Int) : Int := baremo2004.tax (Rule.downTo 1) (pos gross - pos gross * 20 / 100)

-- The statute's own figures: art. 130(1) "Impuesto" column = cumulative tax at each band's top.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard issTax 1400000 = 0
#guard issTax 5000000 = 360000
#guard issTax 12500000 = 1485000
#guard issTax 20000000 = 2985000
#guard issTax 20000001 - issTax 20000000 = 0 ∧ issTax 20000004 - issTax 20000000 = 1
-- Ley 4/2004 art. 252(1) printed column (200.000; 500.000; 1.500.000; 2.750.000; 4.250.000).
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [3000000, 5000000, 10000000, 15000000, 20000000].map (baremo2004.tax (Rule.downTo 1)) =
  [200000, 500000, 1500000, 2750000, 4250000]
-- The 2024 reform without the optional DGRA: dearer below ~12 M, cheaper above (2004 reading with the 20 % deduction).
#guard tax2004 3600000 = 188000 ∧ issTax 3600000 = 220000
#guard tax2004 5000000 = 350000 ∧ issTax 5000000 = 360000
#guard tax2004 12500000 = 1500000 ∧ issTax 12500000 = 1485000
#guard tax2004 20000000 = 3050000 ∧ issTax 20000000 = 2985000

/-- Ley 1/2024 art. 129(2)-(3): actual annual mandatory contributions borne by
the employee. Each amount belongs to the adult and tax year on this input; it is
not a pension-fund contribution or an employer contribution. Rates, coverage,
monthly minimum bases and payment evidence are supplied facts, not inferred.
The same non-indexed deduction provision is used on the 2025 and 2026 keys. -/
def employeeContributions (c : HouseholdLine) (i : Nat) : Int :=
  match (TaxKernel.K.«adults».arr c.raw)[i]? with
  | none => 0
  | some a =>
    /- Decreto 13/1985 arts. 1-2 (INSESO official compilation, owners/GQ/law/inseso_social.txt): « La Cuota de la
    Seguridad Social correspondiente al Régimen General-Trabajadores por cuenta Ajena ... se fija en el 26% sobre los
    Salarios »; « Aportación del Asegurado » 4,5: when the amount actually withheld is not supplied, the employee
    share is 4,5 % of this adult's wages (no ceiling in the decree). -/
    (if (a.getObjVal? TaxKernel.K.«insesoEmployeeContributions».name).toOption.isSome then pos (TaxKernel.K.«insesoEmployeeContributions».int a)
     else pos ((c.adults.getD i {}).wages) * 45 / 1000) +
              pos (TaxKernel.K.«workerProtectionEmployeeContributions».int a)

/-- The registered adult tax-residence fact; absence is the resident profile.
The composer supplies false on a GQ-source wage line for a nonresident. -/
def adultTaxResident (c : HouseholdLine) (i : Nat) : Bool :=
  match (TaxKernel.K.«adults».arr c.raw)[i]? with
  | none => true
  -- N1 (30 Nov 2026), tax year 2026 on: the household key `resident` (false = non-resident) is read as `taxResident`
  -- is (Ley 1/2024 arts. 126(1)(b), 130(3), 103-105); 2025 unchanged
  | some a => TaxKernel.K.«taxResident».bool a true && !(decide (c.year ≥ 2026) && a.getObjValD TaxKernel.K.«resident».name == Lean.Json.bool false)

/-- Ley 1/2024 art. 124(4)(a): "Las asignaciones y subsidios pagados por
el Estado, las Corporaciones Locales o las Instituciones Públicas"; "Las
asignaciones o ventajas de carácter familiar o de seguridad social".
Actual qualifying GQ public social-security pension amount already included
in this adult's pension. Payer/nature are supplied legal payment facts; no
age/provider inference or benefit calculation. Cap to this same pension,
never wages or another adult. Fixed 2025 rule carried on 2026, unverified.
Held BOE19November2024, https://jonesandsacristan.es/assets/uploads/leytributaria.pdf,
SHA256442b86ac45004267dccc187db57c95492b197ea5cb559391a8026c52e5416b27. -/
def stateSocialPensionExempt (c : HouseholdLine) (i : Nat) (a : Adult) : Int :=
  match (TaxKernel.K.«adults».arr c.raw)[i]? with
  | none => 0
  | some j => min (pos a.pension) (pos (TaxKernel.K.«gqStateSocialSecurityPensionAmount».int j))

/-- Ley 1/2024 art. 129(1): "retenciones hechas por el empleador ... fondo
de pensión ... empleados expatriados residentes ... límite de 50% ... cotización
a la seguridad social del empleado en Guinea Ecuatorial". Actual qualifying
same-year employer retention supplied by this exception amount, not inferred
from nationality, age or generic pension contributions. Known employee INSESO
payment (129(2); social-security law 58(a)) supplies the cap component; FPT and
other unverified components do not enlarge it. Half-franc units preserve an odd
contribution amount until final tax rounding. Fixed 2025 provision carried on
2026, amendments unverified. Held BOE19November2024,
https://jonesandsacristan.es/assets/uploads/leytributaria.pdf,
SHA256442b86ac45004267dccc187db57c95492b197ea5cb559391a8026c52e5416b27. -/
def expatFundDeductionTwice (c : HouseholdLine) (i : Nat) : Int :=
  if !(adultTaxResident c i) then 0 else
  match (TaxKernel.K.«adults».arr c.raw)[i]? with
  | none => 0
  | some a => min (2 * pos (TaxKernel.K.«gqResidentExpatPensionFundRetention».int a))
      (pos (TaxKernel.K.«insesoEmployeeContributions».int a))

/-- The existing baremo in half-franc base units; final tax remains whole XAF.
No intermediate cap/base rounding is introduced. -/
def issTaxTwice (base : Int) : Int :=
  let scaled : Schedule := { baremo with
    bands := baremo.bands.map (fun (b : Band) => { b with lo := 2 * b.lo }) }
  divR .down (scaled.ticks (pos base)) (2 * BP)

/-- Ley 1/2024 arts. 126(1)(b), 130(3): ordinary nonresident GQ-source
employment income is withheld at "15% de los ingresos brutos". The resident
branch keeps the annual net-income scale and art. 129 deductions. -/
def employmentTax (c : HouseholdLine) (i : Nat) (a : Adult) : Int :=
  let taxable := a.wages + a.pension - stateSocialPensionExempt c i a
  if adultTaxResident c i then
    let base := taxable - employeeContributions c i
    let deduction := expatFundDeductionTwice c i
    if deduction == 0 then issTax base else issTaxTwice (2 * base - deduction)
  else pos taxable * 15 / 100

/-- Ley 1/2024 arts. 110(1), 114(1), 115(1), 117(1): "importe neto de los
arrendamientos percibidos" and "5%". Existing rentalIncome is ordinary domestic
net rent received before this withholding. Amounts already included in taxable
CIT/IBN business profits are an exception, not an additional IRCI base.
Both keys use the fixed provision; 2026 amendments remain unverified. -/
def rentalTax (c : HouseholdLine) : Int :=
  if TaxKernel.K.«rentalIncomeIncludedInBusinessProfit».bool c.raw then 0
  else pos c.rentalIncome * 5 / 100

/-- Ley 1/2024 arts. 110, 112-114, 116-117, 120: national IRCI on
ordinary direct private domestic property sales. Art. 117(2): "10% para las
plusvalías de cesión de bienes inmuebles"; art. 116: "la diferencia entre el
precio de transmisión y el de adquisición". Existing proceeds and historical
cost supply deed consideration and statutory acquisition basis (including any
justified acquisition/improvement expenditure already included there).
Art. 113: main home "poseída ... durante al menos cinco (5) años"; mainHome
declares the statutory habitual family home, heldMonths supplies duration.
The generic costs field mixes purchase and sale costs, so nonzero costs cannot
be deducted as if all were permitted by art. 116(3). A supplied marketValue
applies art. 116(4)'s sale-price floor. No inflation index or annual loss offset
is inferred. Fixed 2025 provision carried on 2026; consolidation unverified.
Held BOE, 19 November 2024, https://jonesandsacristan.es/assets/uploads/leytributaria.pdf,
SHA256 442b86ac45004267dccc187db57c95492b197ea5cb559391a8026c52e5416b27. -/
def propertySaleReason (c : HouseholdLine) (j : Lean.Json) : String :=
  let d := TaxKernel.Global.parseDisposal j
  if d.person >= max 1 c.adults.length then "seller outside household; not modelled"
  else if TaxKernel.K.«foreign».bool j then "foreign-property nexus and credits; not modelled"
  else if TaxKernel.K.«includedInBusinessProfit».bool j then "included in taxable business profits; separate IRCI excluded (art. 110)"
  else if TaxKernel.K.«gift».bool j then "gratuitous-transfer market basis; not modelled"
  else if d.mainHome && d.heldMonths == 0 then "main-home holding duration missing; not modelled"
  else if d.mainHome && d.heldMonths >= 60 then "statutory main home held at least five years; exempt (art. 113)"
  else if d.cost <= 0 || d.proceeds < 0 then "actual acquisition basis or consideration missing/invalid; not modelled"
  else if d.costs != 0 then "mixed acquisition/selling costs not classified under art. 116(3); not modelled"
  else ""

def propertySales (c : HouseholdLine) : List Lean.Json :=
  (TaxKernel.K.«disposals».arr c.raw).toList.filter fun j =>
    (TaxKernel.Global.parseDisposal j).kind.isRealEstate

def propertyGainTax (c : HouseholdLine) : Int :=
  sumInts ((propertySales c).map fun j =>
    let d := TaxKernel.Global.parseDisposal j
    if !(propertySaleReason c j).isEmpty then 0
    else pos (max d.proceeds (TaxKernel.K.«marketValue».int j (-1)) - d.cost) * 10 / 100)

def propertyGainNotes (c : HouseholdLine) : List String :=
  if (propertySales c).isEmpty then [] else
  ["IRCI property sales (Ley 1/2024 arts. 110-120): ordinary domestic private direct sales at 10% positive deed-price gain using supplied statutory acquisition basis; known five-year habitual-home exemption; no annual loss offset or indexation; acquisition/improvement evidence, missing market floor, indirect interests, DGRA and payment procedure not modelled; fixed 2025 rule carried on 2026, amendments unverified"] ++
  ((propertySales c).zipIdx.filterMap fun (j, i) =>
    let reason := propertySaleReason c j
    if reason.isEmpty then none else some s!"IRCI property sale {i + 1}: {reason}")

/-- Ley 1/2024 arts. 96(5), 101, 104(7)-(8), 105(1)(a), 108:
ordinary resident securities-sale IRCM. "10% sobre las rentas percibidas por
las personas físicas residentes"; base "la diferencia entre el precio real
y el valor neto". Existing cost supplies the statutory acquisition/net basis;
proceeds supplies actual document consideration. Generic mixed costs are not
deducted or indexed. Fixed 2025 provision carried on 2026, unverified.
Held official BOE19November2024, https://jonesandsacristan.es/assets/uploads/leytributaria.pdf,
SHA256442b86ac45004267dccc187db57c95492b197ea5cb559391a8026c52e5416b27. -/
def isSecuritySale (j : Lean.Json) : Bool :=
  let k := (TaxKernel.Global.parseDisposal j).kind
  k.isShares || k == .bonds

def securitiesSales (c : HouseholdLine) : List Lean.Json :=
  (TaxKernel.K.«disposals».arr c.raw).toList.filter isSecuritySale

/-- Art. 102(5): securities of a company listed on BVMAC. An ordinary
listedShares sale declared on BVMAC or the issuer-specific exception fact
establishes this condition; listing elsewhere does not. -/
def issuerBvmac (j : Lean.Json) : Bool :=
  TaxKernel.K.«issuerListedBvmac».bool j ||
    ((TaxKernel.Global.parseDisposal j).kind == .listedShares &&
      (TaxKernel.K.«exchange».str j).toUpper == "BVMAC")

/-- Art. 104(9) permits eligible losses against later gains through the end
of the third following year. Unclassified reported carry-forward or a possible
same-seller loss requires eligibility/age/order facts; no offset is denied by
charging all positive sales without those facts. -/
def securitiesLossUnresolved (c : HouseholdLine) (person : Nat) : Bool :=
  c.capitalGains < 0 || TaxKernel.K.«capitalLossBroughtForward».int c.raw > 0 ||
    (match (TaxKernel.K.«adults».arr c.raw)[person]? with
     | none => false
     | some a => TaxKernel.K.«capitalLossBroughtForward».int a > 0) ||
    (securitiesSales c).any (fun j =>
      let d := TaxKernel.Global.parseDisposal j
      d.person == person && d.cost > 0 && d.proceeds >= 0 &&
        d.proceeds < d.cost && !(issuerBvmac j) &&
        !(TaxKernel.K.«includedInBusinessProfit».bool j))

def securitiesSaleReason (c : HouseholdLine) (j : Lean.Json) : String :=
  let d := TaxKernel.Global.parseDisposal j
  if d.person >= max 1 c.adults.length then "seller outside household; not modelled"
  else if !(adultTaxResident c d.person) then "nonresident GQ-issuer nexus, 183-day holding or 25% stake (art. 103(2)); not modelled"
  else if TaxKernel.K.«includedInBusinessProfit».bool j then "included in taxable business profits; separate IRCM excluded (arts. 96, 102(6))"
  else if issuerBvmac j then "securities of issuer listed on BVMAC; exempt (art. 102(5))"
  else if TaxKernel.K.«foreign».bool j then "foreign-security nexus and convention-dependent credit (art. 104(10)); not modelled"
  else if TaxKernel.K.«gift».bool j then "gratuitous-transmission market basis (art. 104(8)); not modelled"
  else if d.cost <= 0 || d.proceeds < 0 then "actual acquisition/net basis or consideration missing/invalid; not modelled"
  else if d.costs != 0 then "mixed acquisition/selling costs not classified in statutory net basis; not modelled"
  else if securitiesLossUnresolved c d.person then "possible securities-loss offset requires eligible class, age and sequence (art. 104(9)); not modelled"
  else ""

def securitiesGainTax (c : HouseholdLine) : Int :=
  sumInts ((securitiesSales c).map fun j =>
    let d := TaxKernel.Global.parseDisposal j
    if !(securitiesSaleReason c j).isEmpty then 0
    else pos (d.proceeds - d.cost) * 10 / 100)

def securitiesGainNotes (c : HouseholdLine) : List String :=
  (if (securitiesSales c).isEmpty then [] else
    ["IRCM securities sales (Ley 1/2024 arts. 96-108): ordinary domestic private resident listed/unlisted shares and bonds at 10% positive actual-price/net-basis gain; BVMAC issuer and taxable business-profit inclusion exceptions; generic capitalGains unclassified; reported loss offsets require eligibility/age/sequence, foreign credits/nonresident nexus/indirect or gratuitous transactions/DGRA not modelled; fixed 2025 provision carried on 2026, amendments unverified"] ++
    ((securitiesSales c).zipIdx.filterMap fun (j, i) =>
      let reason := securitiesSaleReason c j
      if reason.isEmpty then none else some s!"IRCM securities sale {i + 1}: {reason}")) ++
  (if (TaxKernel.K.«disposals».arr c.raw).any (fun j =>
      !(TaxKernel.Global.parseDisposal j).kind.isRealEstate && !(isSecuritySale j)) then
    ["disposal gains outside direct property/shares/bonds classes: legal income classification not modelled; no tariff assigned to an unhandled asset class"] else [])

/-- Actual parsed capital receipts retained by the native global route. The
existing MF route still includes their amounts in gross aggregates. No tax
amount, new confirmation flag or recipient-residence inference is supplied. -/
def capitalRecordRows (c : HouseholdLine) : List Lean.Json :=
  (TaxKernel.K.«_gqCapitalRecords».arr c.raw).toList

def capitalRecordTotal (c : HouseholdLine) (kind : String) : Int :=
  sumInts ((capitalRecordRows c).filterMap fun j =>
    if TaxKernel.K.«kind».str j == kind then some (TaxKernel.K.«amount».int j) else none)

def scalarCapitalAmount (c : HouseholdLine) (kind : String) : Int :=
  (if kind == "dividend" then c.dividends else c.interest) - capitalRecordTotal c kind

/-- A household scalar has no recipient allocation. A uniform residence class
is sufficient; mixed residence requires the existing person-tagged records. -/
def scalarCapitalRate (c : HouseholdLine) : Int :=
  if c.adults.zipIdx.all (fun (_, i) => adultTaxResident c i) then 10
  else if c.adults.zipIdx.all (fun (_, i) => !(adultTaxResident c i)) then 15
  else 0

def capitalRecordReason (c : HouseholdLine) (j : Lean.Json) : String :=
  let i := TaxKernel.K.«person».nat j
  if i >= c.adults.length then "recipient outside household; not modelled"
  else if TaxKernel.K.«amount».int j < 0 then "negative capital receipt/correction; not classified"
  else if TaxKernel.K.«foreign».bool j && !(adultTaxResident c i) then
    "nonresident foreign capital receipt: GQ payor/source nexus under art. 103(1) not established"
  else if TaxKernel.K.«foreign».bool j && TaxKernel.K.«withheld».int j > 0 then
    "foreign capital tax credit requires convention and eligible paid tax under art. 104(10); not modelled"
  else ""

def capitalRecordRate (c : HouseholdLine) (j : Lean.Json) : Int :=
  if !(capitalRecordReason c j).isEmpty then 0
  else if adultTaxResident c (TaxKernel.K.«person».nat j) then 10 else 15

/-- Ley 1/2024 arts. 103(1), 104(1),(2),(5), 105(1)(a),(b): "10% ...
personas fisicas residentes" / "15% ... personas fisicas y juridicas no
residentes". Ordinary domestic dividend/interest aggregates; actual records
retain recipient/source facts. Resident foreign receipts without paid-credit
amounts retain the residence nexus. Foreign paid-credit cases remain uncomputed.
No allocation between mixed-residence adults is invented. Separate kind/rate
buckets preserve the existing resident aggregate whole-franc rounding.
National GQ, fixed 2025 provision carried on 2026, amendments unverified.
Held official BOE 19 November 2024,
https://jonesandsacristan.es/assets/uploads/leytributaria.pdf,
SHA256442b86ac45004267dccc187db57c95492b197ea5cb559391a8026c52e5416b27. -/
def capitalIncomeTax (c : HouseholdLine) : Int :=
  sumInts (["dividend", "interest"].flatMap fun kind =>
    [10, 15].map fun rate =>
      let scalar := if scalarCapitalRate c == rate then pos (scalarCapitalAmount c kind) else 0
      let records := sumInts ((capitalRecordRows c).filterMap fun j =>
        if TaxKernel.K.«kind».str j == kind && capitalRecordRate c j == rate then
          some (pos (TaxKernel.K.«amount».int j)) else none)
      (scalar + records) * rate / 100)

def capitalIncomeNotes (c : HouseholdLine) : List String :=
  (if scalarCapitalRate c == 0 &&
      (scalarCapitalAmount c "dividend" > 0 || scalarCapitalAmount c "interest" > 0) then
    ["IRCM scalar dividend/interest in a mixed-residence household: recipient allocation missing; use person-tagged income records; no rate assigned to the unallocated amount"] else []) ++
  ((capitalRecordRows c).zipIdx.filterMap fun (j, i) =>
    let reason := capitalRecordReason c j
    if reason.isEmpty then none else some s!"IRCM capital receipt {i + 1}: {reason}")

/-- Ley 1/2024 arts. 81, 87 (1)-(2): « Los beneficios obtenidos por las personas físicas que realizan de forma habitual
por cuenta propia, una actividad económica de carácter lucrativo, estarán sujetos a ... Impuesto sobre Beneficios de
Negocios »; « no se tendrá en cuenta la fracción del beneficio imponible que sea inferior a mil (1.000) Francos CFA »;
« El tipo de gravamen ... se fija en 25% ». Art. 91 (1) keeps in the REAM only those whose « volumen de ingresos brutos
anuales sea igual o inferior a Treinta Millones (30.000.000) de FCFA »: a net profit above 30 000 000 cannot come from
receipts within that line, so it is under the IBN; a smaller profit is under the IBN when `gqIbn` is true on the adult
(option of art. 91 (2)), otherwise it stays uncomputed (REAM / Patente Tributario Único table not read). The 1,5 %
minimum of art. 87 (3) / 75 (3) needs the receipts and is applied when `businessRevenue` is given on the adult. -/
def ibn (c : HouseholdLine) (i : Nat) (a : Adult) : Int :=
  let j := (TaxKernel.K.«adults».arr c.raw)[i]?.getD Lean.Json.null
  let rev := pos (TaxKernel.K.«businessRevenue».int j)
  if a.selfEmployment ≤ 0 then 0
  else if a.selfEmployment > 30000000 || rev > 30000000 || TaxKernel.K.«gqIbn».bool j then
    max ((a.selfEmployment / 1000) * 1000 * 25 / 100) (rev * 15 / 1000)
  else 0

/-- INSESO Subsidio Familiar (2026 key): Decreto Núm. 104/1984 (Ley de Seguridad Social)
Cap. VIII arts. 53-54 and Decreto Núm. 100/1990 (Reglamento del Régimen General)
Cap. 9 arts. 73-81 (INSESO official compilation, https://www.inseso.org/descargas/normativas/seguridad-social,
held at owners/GQ/law/inseso_social.txt), together with the 2026 published INSESO
schedule (https://www.inseso.org/prestacion/prestaciones-familiares, © 2026 INSESO):
- Art. 73 & INSESO Q03: insured employees in active affiliation/contribution ("en situación de alta");
  an adult is insured when explicit `insesoEmployeeContributions > 0`, or when absent and `wages > 0`.
- Art. 74(b) & INSESO Q01/Q04: children under 14 qualify; children aged 14-19 qualify when
  declared `student`/`studying` or `disabled`/`incapacitated` on the child object.
  (Ascendants >= 60 and orphan siblings < 14 under art. 74(c)-(d) are not modelled.)
- Art. 76(2)-(3) & INSESO Q06: monthly point schedule at 1,000 FCFA per point (12,000 FCFA/year):
  married 0 children = 5 pts; 1..3 children = 5 + k pts; 4 children = 10 pts;
  5..9 children = 10 + 3*(k - 4) pts; 10+ children = 25 + 5*(k - 9) pts.
- Art. 78(1) & INSESO Q07: when both spouses are insured, only one receives the allowance.
- Art. 81(2) & Ley 1/2024 art. 124(4)(a): exempt from income tax and contributions.
- Guarded to `c.year ≥ 2026`; 2025 outputs are unchanged. -/
def adultInsuredInseso (c : HouseholdLine) (i : Nat) : Bool :=
  match (TaxKernel.K.«adults».arr c.raw)[i]? with
  | some a =>
    if (a.getObjVal? TaxKernel.K.«insesoEmployeeContributions».name).toOption.isSome then
      TaxKernel.K.«insesoEmployeeContributions».int a > 0
    else (c.adults.getD i {}).wages > 0
  | none => (c.adults.getD i {}).wages > 0

def childQualifiesForSubsidio (c : HouseholdLine) (i : Nat) (ch : Child) : Bool :=
  if ch.age < 14 then true
  else if ch.age ≤ 19 then
    match (TaxKernel.K.«children».arr c.raw)[i]? with
    | some j =>
      TaxKernel.K.«student».bool j || TaxKernel.K.«studying».bool j ||
        TaxKernel.K.«disabled».bool j || TaxKernel.K.«incapacitated».bool j
    | none => false
  else false

def subsidioFamiliarPoints (married : Bool) (k : Nat) : Int :=
  if k == 0 then
    if married then 5 else 0
  else if k ≤ 3 then (5 + k : Nat)
  else if k == 4 then 10
  else if k ≤ 9 then (10 + 3 * (k - 4) : Nat)
  else (25 + 5 * (k - 9) : Nat)

def subsidioFamiliar (c : HouseholdLine) : Int :=
  if c.year < 2026 then 0
  else if !(c.adults.zipIdx.any fun (_, i) => adultInsuredInseso c i) then 0
  else
    let k := (c.children.zipIdx.filter fun (ch, i) => childQualifiesForSubsidio c i ch).length
    subsidioFamiliarPoints c.married k * 1000 * 12

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard subsidioFamiliarPoints false 0 = 0
#guard subsidioFamiliarPoints true 0 = 5
#guard [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11].map (subsidioFamiliarPoints false) =
  [6, 7, 8, 10, 13, 16, 19, 22, 25, 30, 35]
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard subsidioFamiliar ({ id := "t25", year := 2025, married := true, adults := [{ wages := 5000000 }], children := [{ age := 4 }, { age := 7 }, { age := 10 }] } : HouseholdLine) = 0
#guard subsidioFamiliar ({ id := "t26s0", year := 2026, married := false, adults := [{ wages := 5000000 }], children := [] } : HouseholdLine) = 0
#guard subsidioFamiliar ({ id := "t26m0", year := 2026, married := true, adults := [{ wages := 5000000 }, {}], children := [] } : HouseholdLine) = 60000
#guard subsidioFamiliar ({ id := "t26s3", year := 2026, married := false, adults := [{ wages := 5000000 }], children := [{ age := 4 }, { age := 7 }, { age := 10 }] } : HouseholdLine) = 96000
#guard subsidioFamiliar ({ id := "t26m3", year := 2026, married := true, adults := [{ wages := 5000000 }, {}], children := [{ age := 4 }, { age := 7 }, { age := 10 }] } : HouseholdLine) = 96000
#guard subsidioFamiliar ({ id := "t26u", year := 2026, married := true, adults := [{ wages := 0 }, {}], children := [{ age := 4 }] } : HouseholdLine) = 0
#guard subsidioFamiliar ({ id := "t26age14", year := 2026, married := false, adults := [{ wages := 5000000 }], children := [{ age := 14 }] } : HouseholdLine) = 0

def out (c : HouseholdLine) : Out :=
  let ibnTax := sumInts (c.adults.zipIdx.map fun (a, i) => ibn c i a)
  let iss := sumInts (c.adults.zipIdx.map fun (a, i) => employmentTax c i a)
  let social := sumInts (c.adults.zipIdx.map fun (_, i) => employeeContributions c i)
  let familyAllowance := subsidioFamiliar c
  let securityTax := securitiesGainTax c
  let rcm := capitalIncomeTax c + securityTax
  let gainTax := propertyGainTax c
  let rci := rentalTax c + gainTax
  Out.make c "GQ" "XAF" (iss + rcm + rci + ibnTax)
    (employeeSocial := social)
    (benefits := familyAllowance)
    (detail := [Out.d "impuestoSueldosSalarios" iss, Out.d "impuestoBeneficiosNegocios" ibnTax, Out.d "ircm" rcm,
      Out.d "law2004Comparison" (sumInts (c.adults.map fun a => tax2004 (a.wages + a.pension))),
      Out.dStr "note" (if (c.dividends != 0 || c.interest != 0) &&
          c.adults.zipIdx.any (fun (_, i) => !(adultTaxResident c i)) then
        "Ley 1/2024 arts. 103-105: ordinary capital receipts at 10% resident / 15% nonresident by actual recipient; mixed-residence scalar allocation and foreign-credit/source conditions uncomputed where unresolved; nonresident employment remains 15% gross; fixed 2025 provision carried on 2026, amendments unverified"
      else if c.adults.zipIdx.any (fun (_, i) => !(adultTaxResident c i)) then
        "Ley 1/2024 arts. 126(1)(b), 130(3): nonresident ordinary GQ-source employment at 15% gross; resident adults at the net ISS scale; capital-income residence treatment and DGRA not extended"
      else "Ley 1/2024 General Tributaria (BOE print, secondary host) arts. 105, 122-130; residents; DGRA option not modelled")] ++
      (if c.adults.any (fun a => a.pension != 0) then
        [Out.d "pensionGross" (sumInts (c.adults.map (fun a => a.pension))),
         Out.d "stateSocialSecurityPensionExempt"
           (sumInts (c.adults.zipIdx.map (fun (a, i) => stateSocialPensionExempt c i a)))] else []) ++
      (if (TaxKernel.K.«adults».arr c.raw).any (fun a =>
          TaxKernel.K.«gqResidentExpatPensionFundRetention».int a > 0) then
        [Out.d "expatPensionFundDeductionTwiceXaf"
          (sumInts (c.adults.zipIdx.map (fun (_, i) => expatFundDeductionTwice c i))),
         Out.dStr "expatPensionFundScope"
          "Ley 1/2024 art. 129(1): actual qualifying resident-expatriate employer pension-fund retention; half of known own employee INSESO payment only; numerator in half-XAF units; FPT/other unverified cap components not included; no separate gross/social reclassification"] else []) ++
      (if !(securitiesSales c).isEmpty then [Out.d "ircmSecuritiesGains" securityTax] else []) ++
      (if !(propertySales c).isEmpty then [Out.d "irciPropertyGains" gainTax] else []) ++
      (if c.rentalIncome != 0 then [Out.d "irci" (rentalTax c),
        Out.dStr "rentalScope" "Ley 1/2024 arts. 110, 114-117: ordinary domestic net rent received before IRCI withholding, 5%; rent included in taxable business profits excluded by its declared exception fact; foreign-rent credit and DGRA not modelled"] else []) ++
      (if familyAllowance > 0 then [Out.d "insesoSubsidioFamiliar" familyAllowance] else []))
    (unsupported := capitalIncomeNotes c ++ ["INSESO: employee share 4,5 % of wages (Decreto 13/1985 arts. 1-2) unless the amount withheld is supplied per adult; deducted and booked (Ley 1/2024 art. 129(2)-(3)); Fondo de protección al trabajador only when supplied; current-year minimum bases and FPT rates not modelled",
      "optional Declaración Global de Rentas Anuales (art. 29: 20 % professional expenses capped at the annual SMI; exemption up to the SMI): SMI not reached",
      "2025 budget law not reached (Ley 1/2024 as enacted)"] ++
      (if c.adults.any (fun a => a.selfEmployment ≠ 0) then ["self-employment: Impuesto sobre Beneficios de Negocios 25 % (arts. 81, 87) computed for a profit above 30 000 000 FCFA, receipts above it (businessRevenue) or gqIbn = true; below, the REAM liberatory quota (arts. 90-94, Patente Tributario Único table) is not computed; the 1,5 % minimum needs businessRevenue; INSESO cover of the self-employed (Ley de Seguridad Social art. 7 c): contribution base not read"] else []) ++
      (if c.adults.any (fun a => a.pension ≠ 0) then ["ordinary pensions under Ley 1/2024 arts. 123/128(1); actual qualifying GQ public social-security pension amount supplied within the same pension excluded under art. 124(4)(a), capped to that payment; automatic award/age/provider eligibility, other pension exemptions and foreign credits not modelled"] else []) ++
      (if c.rentalIncome ≠ 0 then
        (if TaxKernel.K.«rentalIncomeIncludedInBusinessProfit».bool c.raw then
          ["rental income included in taxable business profits (art. 110): separate IRCI excluded; business-profit tax treatment is not computed by this PIT component"]
        else ["IRCI (arts. 110, 114-119): net taxable domestic rental receipts supplied; expense/collection evidence, special exemptions, foreign-rent treaty credit, DGRA and monthly payment procedure not modelled"])
      else []) ++
      (if c.capitalGains ≠ 0 then ["capital gains: not modelled"] else []) ++ propertyGainNotes c ++ securitiesGainNotes c)

def country : Country := { code := "GQ", name := "Equatorial Guinea", currency := "XAF", year := "2025", compute := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem baremo_progressive : baremo.progressive = true := by decide

end GqTax

-- B3 band statute tests: begin (expected values: marginal-band arithmetic on the band starts and rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/gq_ley1-2024_boe_print_ocr.txt: "e e Articulo 130.-1) El Impuesto sobre los Sueldos y Salarios gravara el total de la renta neta anual imponible con arreglo al siguiente baremo: - Tramo de la Renta Neta Imponible Tipo de Impuesto Gravamen - De 0 a 1.400.000 0% Exento De 1.400.001 a 5.000.000 10% 360.000 - De 5.000.001 a 12.500.000 15% 1.485.000 De 12.500.001 a 20.000.000 20% 2.985.000 Mas de 20.000.000 25% 3) Para los c", quoted; bands as printed: from 0: 0 %; from 1,400,000: 10 %; from 5,000,000: 15 %; from 12,500,000: 20 %; from 20,000,000: 25 %): exact ticks (rate x amount) at each band start - 1, the start, + 1 and 10 % above the top start
#guard GqTax.baremo.ticks 1399999 == 0
#guard GqTax.baremo.ticks 1400000 == 0
#guard GqTax.baremo.ticks 1400001 == 1000
#guard GqTax.baremo.ticks 4999999 == 3599999000
#guard GqTax.baremo.ticks 5000000 == 3600000000
#guard GqTax.baremo.ticks 5000001 == 3600001500
#guard GqTax.baremo.ticks 12499999 == 14849998500
#guard GqTax.baremo.ticks 12500000 == 14850000000
#guard GqTax.baremo.ticks 12500001 == 14850002000
#guard GqTax.baremo.ticks 19999999 == 29849998000
#guard GqTax.baremo.ticks 20000000 == 29850000000
#guard GqTax.baremo.ticks 20000001 == 29850002500
#guard GqTax.baremo.ticks 22000000 == 34850000000
-- B3 band statute tests: end

-- O2B step-2 pins (13 Dec 2026): exact-value tests; expected values worked by hand from Ley 1/2024
-- (law/gq_ley1-2024_boe_print_ocr.txt, sha256 4ad6fc17...), large non-round inputs; national GQ, year key 2026 where stated.
namespace GqPin2026
open Lean in
def disp (kind : String) (proceeds cost : Int) (extra : List (String × Json) := []) : Json :=
  Json.mkObj ([("kind", Json.str kind), ("proceeds", toJson proceeds), ("cost", toJson cost)] ++ extra)
open Lean in
def hh (adult : Json) (disps : List Json := []) : Json :=
  Json.mkObj [("adults", Json.arr #[adult]), ("disposals", Json.arr disps.toArray)]
end GqPin2026

-- provenance: statute (art. 105(1)a "10% sobre las rentas percibidas por las personas fisicas residentes"): 1234567 * 10/100 = 123456.7 -> 123456
#guard GqTax.ircmTax 1234567 == 123456
-- provenance: statute (art. 117 "5% ... arrendamientos"): 1234567 * 5/100 = 61728.35 -> 61728
#guard GqTax.rentalTax { id := "p1", year := 2026, rentalIncome := 1234567 } == 61728
-- provenance: statute (art. 105(1)a resident 10 %): dividends 1234567 -> 123456
#guard GqTax.capitalIncomeTax { id := "p2", year := 2026, dividends := 1234567, raw := GqPin2026.hh (Lean.Json.mkObj []) } == 123456
-- provenance: statute (art. 105(1)b "15% ... no residentes"): 1234567 * 15/100 = 185185.05 -> 185185
#guard GqTax.capitalIncomeTax { id := "p3", year := 2026, dividends := 1234567, raw := GqPin2026.hh (Lean.Json.mkObj [("resident", Lean.Json.bool false)]) } == 185185
-- provenance: statute (art. 130(3) "15% de los ingresos brutos", non-resident employee): 1234567 * 15/100 -> 185185
#guard (let c : TaxKernel.HouseholdLine := { id := "p4", year := 2026, adults := [{ wages := 1234567 }], raw := GqPin2026.hh (Lean.Json.mkObj [("resident", Lean.Json.bool false)]) }
        GqTax.employmentTax c 0 { wages := 1234567 }) == 185185
-- provenance: statute (art. 87(1) fraction under 1.000 FCFA ignored, (2) "25%"; art. 91 "30.000.000"): 34567000 * 25/100 = 8641750
#guard (let c : TaxKernel.HouseholdLine := { id := "p5", year := 2026, adults := [{ selfEmployment := 34567890 }], raw := GqPin2026.hh (Lean.Json.mkObj []) }
        GqTax.ibn c 0 { selfEmployment := 34567890 }) == 8641750
-- provenance: statute (art. 87(3)/75(3) minimum "1,5%" of receipts; receipts 40000000 > 30.000.000): max(1234000*25/100 = 308500, 40000000*15/1000 = 600000) = 600000
#guard (let c : TaxKernel.HouseholdLine := { id := "p6", year := 2026, adults := [{ selfEmployment := 1234567 }], raw := GqPin2026.hh (Lean.Json.mkObj [("businessRevenue", Lean.toJson (40000000 : Int))]) }
        GqTax.ibn c 0 { selfEmployment := 1234567 }) == 600000
-- provenance: statute (art. 91(1) REAM at or below 30.000.000 without option): profit 29999999, no gqIbn -> 0 (not computed here)
#guard (let c : TaxKernel.HouseholdLine := { id := "p7", year := 2026, adults := [{ selfEmployment := 29999999 }], raw := GqPin2026.hh (Lean.Json.mkObj []) }
        GqTax.ibn c 0 { selfEmployment := 29999999 }) == 0
-- provenance: statute (art. 117(2) "10% para las plusvalias", art. 116 difference): (5432100 - 1234567) * 10/100 = 419753.3 -> 419753
#guard GqTax.propertyGainTax { id := "p8", year := 2026, raw := GqPin2026.hh (Lean.Json.mkObj []) [GqPin2026.disp "realEstate" 5432100 1234567] } == 419753
-- provenance: statute (art. 113 main home "cinco (5) años"): held 60 months -> exempt 0
#guard GqTax.propertyGainTax { id := "p9", year := 2026, raw := GqPin2026.hh (Lean.Json.mkObj []) [GqPin2026.disp "realEstate" 5432100 1234567 [("mainHome", Lean.Json.bool true), ("heldMonths", Lean.toJson (60 : Nat))]] } == 0
-- provenance: statute (art. 113, one month short of five years): held 59 months -> 419753
#guard GqTax.propertyGainTax { id := "p10", year := 2026, raw := GqPin2026.hh (Lean.Json.mkObj []) [GqPin2026.disp "realEstate" 5432100 1234567 [("mainHome", Lean.Json.bool true), ("heldMonths", Lean.toJson (59 : Nat))]] } == 419753
-- provenance: statute (art. 105(1)a 10 % on resident securities gain, art. 104(7)-(8)): (5432100 - 1234567) * 10/100 -> 419753
#guard GqTax.securitiesGainTax { id := "p11", year := 2026, raw := GqPin2026.hh (Lean.Json.mkObj []) [GqPin2026.disp "unlistedShares" 5432100 1234567] } == 419753
