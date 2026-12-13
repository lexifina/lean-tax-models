import CoTax.Basic
import CoGlobal.Y2026.Pit.Basic
import TaxKernel.Global2.MultiYear
import CoGlobal.PaidPensionHealth
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! # Resident employee assessment, 2025 and 2026

Official copies, URLs, dates, hashes and conditions: owners/CO/SOURCES.json and FIXES.md.
Ley100/1993 art18: "En ningún caso el ingreso base de cotización podrá ser inferior
a un salario mínimo legal mensual vigente"; ceiling "veinticinco (25) salarios mínimos".
Art204: "a cargo del empleado del 4%". Decreto4982/2007 art1: "será del 16% del
ingreso base de cotización"; Ley100 art20: workers pay "el 25% restante".
Art20 solidarity: "igual o superior a cuatro (4)"; upper addition "superiores a 20
smlmv de 1%". The exact 20-SMMLV endpoint retains the 19-to-20 addition of 0.8%.
2025: Decreto1572/2024 art1, "un millón cuatrocientos veintitrés mil quinientos pesos
($1.423.500)". 2026: Decreto1469/2025 art1 and transitional Decreto0159/2026 art1,
"un millón setecientos cincuenta mil novecientos cinco pesos ($1.750.905)".

The existing w5Contrib profile represents ordinary remuneration over twelve full
contribution months, without a subsidy, integral salary or multiple concurrent
employers. Such other classifications and payment rounding are not determined here.
Pension income-tax treatment is carried through; the separately declared
pension profile assesses health and pensioner solidarity contributions.
Vendored and generated PIT modules remain inputs.

ET206(10): "El cálculo de esta renta exenta se efectuará una vez se detraiga del
valor total de los pagos laborales recibidos por el trabajado, los ingresos no
constitutivos de renta, las deducciones y las demás rentas exentas".
Decreto2231/2023 art3 expressly includes ET336(3), second paragraph, in "Deducciones".
DIAN Concept015492/2025 para10: "deben detraerse todos los factores de depuración";
Concept017895/2026 para4: "la norma no establece limitación o exclusión alguna".
Both rule years subtract the additional dependant deduction before computing
the labour exemption, while retaining its separate position outside the general
exemption/deduction ceiling. This order also applies to the existing alternate
contribution profiles, without changing their contribution assessment.
-/
namespace CoGlobal.EmployeeContributions
open TaxKernel TaxKernel.Global Lean

def minimumWage (y : Nat) : Int := if y == 2026 then 1750905 else 1423500

def contributions (y : Nat) (w : Int) : Int × Int :=
  if w <= 0 then (0, 0) else
  let s := minimumWage y
  let ibc := max s (min (pos w / 12) (25 * s))
  -- Compare the unrounded remuneration with each monthly-income threshold;
  -- integer division of the contribution base must not postpone a rate boundary.
  let solidarity := (if pos w >= 12 * 4 * s then 1000 else 0) +
    (if pos w > 12 * 20 * s then 1000 else if pos w >= 12 * 19 * s then 800
     else if pos w >= 12 * 18 * s then 600 else if pos w >= 12 * 17 * s then 400
     else if pos w >= 12 * 16 * s then 200 else 0)
  (12 * divR .halfUp (ibc * (4000 + solidarity)) 100000,
   12 * divR .halfUp (ibc * 400) BP)

/-- Law100/1993 art204 par5; MinSalud Resolution1271/2023 art1 item5:
"A partir del año 2024": "1 SMLMV 4%", ">1 SMLMV y hasta 3 SMLMV 10%",
">3 SMLMV 12%". Ordinary resident contributory pension, twelve equal monthly
mesadas, declared by coOrdinaryPensionTwelveMonths=true. Additional/variable mesadas and special/foreign-health regimes require
other facts. Below one SMMLV does not establish eligibility for the 4% tier.
Original official sources, year minimum wages and hashes: owners/CO/FIXES.md.
Existing annual whole-peso rounding retained; PILA payment rounding unresolved. -/
def pensionHealth (y : Nat) (annual : Int) : Int :=
  let amount := pos annual
  let minimum := 12 * minimumWage y
  let rate := if amount == minimum then 400
    else if amount > minimum && amount <= 3 * minimum then 1000 else 1200
  divR .halfUp (amount * rate) BP

/-- Law100/1993 art27(2)(d), Law797/2003 art8:
"mesada superior a diez (10) ... y hasta veinte (20) ... en un 1%";
"más de veinte (20) ... en un 2%". Both 2025/2026 under the declared
ordinary resident contributory pension, twelve equal mesadas profile.
Current official text, year applicability and hashes: owners/CO/FIXES.md.
Annual whole-peso rounding retained; income-tax classification and payment
rounding require separate facts and are not determined by this assessment. -/
def pensionSolidarity (y : Nat) (annual : Int) : Int :=
  let amount := pos annual
  let minimum := 12 * minimumWage y
  let rate := if amount > 20 * minimum then 200
    else if amount > 10 * minimum then 100 else 0
  divR .halfUp (amount * rate) BP

def originalPerson (y : Nat) (a : Adult) (i r d : Int) (deps : Nat) (pRate : Int) (w5 : Bool) : CoTax.Person :=
  if y == 2026 then
    let p := CoTax26.person pRate a.wages a.selfEmployment i r a.pension d deps w5 y
    { incr := p.incr, grossGeneral := p.grossGeneral, exempt25 := p.exempt25,
      depDed := p.depDed, limited := p.limited, depExtra := p.depExtra, general := p.general,
      pension := p.pension, dividends := p.dividends, tax := p.tax,
      divDiscount := p.divDiscount, social := p.social }
  else CoTax.person pRate a.wages a.selfEmployment i r a.pension d deps w5

/-- ET241: "Desde / hasta", " >1090 / 1700", " >4100 / 8670", " >18970 / 31000".
An exact upper endpoint belongs to the preceding row in both 2025 and 2026.
Official original table, annual UVT sources, dates and hashes: owners/CO/FIXES.md
candidate12A and SOURCES.json. Existing half-up COP convention retained before
declaration rounding. The already corrected 2026 function remains unchanged. -/
def tax2412025 (base : Int) : Int :=
  let rows := CoTax.art241Pesos.filter (fun r => r.lo == 0 || decide (r.lo < base))
  divR .halfUp (cumTicks rows base) BP

def normalizeTax (y : Nat) (p : CoTax.Person) : CoTax.Person :=
  if y != 2025 then p else
  let tax := tax2412025 (p.general + p.pension + p.dividends)
  if tax == p.tax + p.divDiscount then p else
  let discount := divR .halfUp
    (pos (p.dividends - CoTax.uvt * CoTax.divDiscountFromUVT) * CoTax.divDiscountRate) BP
  { p with tax := pos (tax - min discount tax), divDiscount := min discount tax }

/-- ET arts. 55, 56 and 336(2): this adult-level amount is actual mandatory
pension and health paid by the adult in the tax year and attributable to the
reported independent personal-service income. It excludes voluntary payments
or any amount already attributed to payroll, pension or another income source. -/
def serviceContributionsPaid (adult : Adult) (record : Json) : Int :=
  let amount := (PaidPensionHealth.integerField record "coServiceMandatoryPensionAndHealthPaid").getD 0
  if amount <= adult.selfEmployment then amount else 0

/-- ET55/56 mandatory contributions are excluded before ET206(10), 336(3), 241. -/
-- ET art. 126-1 (Ley 1819/2016 art. 15) & ET art. 336 num. 3 (Ley 2277/2022 art. 7):
-- worker voluntary pension contributions exempt up to min(30% gross income, 3,800 UVT),
-- counted inside the ET art. 336(3) joint cap of min(40% net income, 1,340 UVT) (2026 UVT 52,374 COP).
def revise (y : Nat) (a : Adult) (p : CoTax.Person) (w5 : Bool) (servicePaid interestPaid homeInterest : Int) (employeePensionCeased : Bool := false) (voluntaryPension : Int := 0) : CoTax.Person :=
  let (pc, hc) := contributions y a.wages
  let payrollIncr := if w5 then (if employeePensionCeased then 0 else pc) + hc else p.incr -- Ley 100 arts. 17, 20, 27, 204: wage health remains due.
  if payrollIncr == p.incr && servicePaid == 0 && interestPaid == 0 && homeInterest == 0 && voluntaryPension == 0 && p.depExtra == 0 then p else
  let labourIncr := payrollIncr + servicePaid
  let incr := labourIncr + interestPaid -- ET art. 336(2): «imputables a cada ingreso».
  let uvt := if y == 2026 then CoTax26.uvtFor y else CoTax.uvt
  let afterIncr := pos (p.grossGeneral - incr)
  let volCap := min (divR .down (p.grossGeneral * 3000) BP) (uvt * 3800) -- ET art. 126-1: 30% / 3,800 UVT.
  let volEx := min (pos voluntaryPension) volCap
  let labourNet := pos (pos a.wages + pos a.selfEmployment - labourIncr - p.depDed - p.depExtra - homeInterest - volEx)
  let exempt25 := min (divR .down (labourNet * CoTax.exempt25Rate) BP)
    (uvt * CoTax.exempt25CapUVT)
  let limit := min (divR .down (afterIncr * CoTax.limitRate) BP) (uvt * CoTax.limitCapUVT)
  let limited := min (exempt25 + p.depDed + homeInterest + volEx) limit -- ET 126-1, 206(10), 336(3): «rentas exentas y las deducciones especiales».
  let general := pos (afterIncr - limited - p.depExtra)
  let base := general + p.pension + p.dividends
  let tax := if y == 2026 then CoTax26.tax241Y y base else tax2412025 base
  let discount := divR .halfUp
    (pos (p.dividends - uvt * CoTax.divDiscountFromUVT) * CoTax.divDiscountRate) BP
  { p with
    incr, exempt25, limited, general, tax := pos (tax - min discount tax),
    divDiscount := min discount tax, social := p.social - p.incr + payrollIncr }

/-- ET387 par2(1-3), Law2411/2024 art2, effective8August2024:
"hasta 18 años"; "entre 18 y 25 años" requires parent-financed certified formal
or accredited technical education; over18 statutory physical/psychological
dependency requires the designated health certificate. Both flags declare full
qualification for the model's assigned claimant, including custody/support
certification under Law2411 art3. Neither age nor a general disability input
establishes these facts. Other relatives and claimant allocation remain outside
the current child profile. Original URLs/hashes/words: owners/CO/FIXES.md. -/
def qualifiedChildren (c : HouseholdLine) : Nat :=
  let raw := (c.raw.getObjValAs? (Array Json) "children").toOption.getD #[]
  (c.children.zipIdx.filter fun (child, i) =>
    let record := (raw[i]?).getD Json.null
    let education := (record.getObjValAs? Bool "coQualifiedEducationDependant").toOption.getD false
    let dependency := (record.getObjValAs? Bool "coCertifiedDependentDisability").toOption.getD false
    child.age <= 18 || (child.age <= 25 && education) || (child.age > 18 && dependency)).length

/-- ET arts. 38(a), 40-1 and 41: `coQualifiedBankInterestReceived` is the part
of household interest received from supervised Colombian financial intermediaries
by its sole adult, a resident individual not required to keep books. -/
def qualifiedBankInterest2025 (c : HouseholdLine) : Int :=
  if c.year != 2025 || c.adults.length != 1 then 0 else
  let amount := (PaidPensionHealth.integerField c.raw "coQualifiedBankInterestReceived").getD 0
  if amount <= c.interest then amount else 0

/-- ET 335(2), 336(3–4); DUR 1.2.1.20.6. A negative signed rent here is a
documented current rental deficit, not a carried loss. Gross rents are unknown:
only use the net figure when adding gross receipts could not increase the
limited exemptions. Taxable interest and rent must belong to the same adult. -/
def currentRentalOffset (c : HouseholdLine) (p : CoTax.Person) : Int :=
  if c.adults.length != 1 || !(c.bool? "coDocumentedCurrentRentalDeficit").getD false ||
      c.rentalIncome >= 0 || c.interest <= 0 then 0 else
  let uvt := if c.year == 2026 then CoTax26.uvtFor c.year else CoTax.uvt
  if p.limited < min (p.depDed + p.exempt25) (uvt * CoTax.limitCapUVT) then 0 else
  min (-c.rentalIncome) c.interest

def applyCurrentRentalOffset (year : Nat) (p : CoTax.Person) (offset : Int) : CoTax.Person :=
  if offset == 0 then p else
  let general := pos (p.general - offset)
  let base := general + p.pension + p.dividends
  let tariff := if year == 2026 then CoTax26.tax241Y year base else tax2412025 base
  let uvt := if year == 2026 then CoTax26.uvtFor year else CoTax.uvt
  let discount := min tariff (divR .halfUp (pos (p.dividends - uvt * CoTax.divDiscountFromUVT) * CoTax.divDiscountRate) BP)
  { p with general, tax := tariff - discount, divDiscount := discount }

def residentProfile (record : Json) : Bool :=
  match (record.getObjVal? TaxKernel.K.«resident».name).toOption with
  | none | some .null => true
  | some (.bool resident) => resident
  | _ => false

def noItems (record : Json) (key : String) : Bool :=
  match (record.getObjVal? key).toOption with
  | none | some .null => true
  | some (.arr items) => items.isEmpty
  | _ => false

private def interestPaidKey := "coBankInterestMandatoryContributionsPaid"

/-- ET art. 119: «intereses que se paguen ... para adquisición de vivienda del contribuyente».
The one-based adult number certifies the sole liable borrower who paid all the qualifying
interest. Wages and household order do not identify the payer. Joint borrowing and
allocation of pooled capital income between two adults are not determined here. -/
private def homeInterestPayer (c : HouseholdLine) : Option Nat := do
  let count := c.adults.length
  let adults := TaxKernel.K.«adults».arr c.raw
  guard (adults.size == count && adults.all (fun adult => adult.getObj?.isOk))
  guard (count == 1 || (count == 2 && c.interest == 0 && c.rentalIncome == 0 && c.dividends == 0 && c.capitalGains == 0))
  let key := "coHomeLoanInterestSoleBorrowerPayer"
  if (c.raw.getObjVal? key).isOk then
    let payer ← PaidPensionHealth.integerField c.raw key
    guard (payer >= 1 && payer <= (count : Int))
    return payer.toNat - 1
  else
    guard (count == 1)
    return 0

/-- ET arts. 55, 56, 336(2): actual current-year mandatory SGSSS/SGP payments by
the sole resident adult, documented, unreimbursed, attributable exclusively to
the taxable bank interest and not claimed elsewhere. No liability is inferred. -/
private def bankInterestPaid (original : HouseholdLine) (taxableInterest : Int) : Int :=
  let amount := (PaidPensionHealth.integerField original.raw interestPaidKey).getD 0
  if amount > 0 && amount <= taxableInterest && original.adults.length == 1 &&
      (TaxKernel.K.«adults».arr original.raw).size == 1 && (TaxKernel.K.«adults».arr original.raw).all residentProfile &&
      residentProfile original.raw && noItems original.raw "incomes" && noItems original.raw "disposals" &&
      PaidPensionHealth.integerField original.raw "interest" == some original.interest then amount else 0

def out (args : List String) (original : HouseholdLine) : Out :=
  let statedHome := (PaidPensionHealth.integerField original.raw "homeLoanInterest").getD 0
  let homePayer := homeInterestPayer original
  let eligibleHome := homePayer.isSome && residentProfile original.raw &&
    (TaxKernel.K.«adults».arr original.raw).all residentProfile && noItems original.raw "incomes" && noItems original.raw "disposals" &&
    original.rentalIncome >= 0
  let yearUvt := if original.year == 2026 then CoTax26.uvtFor original.year else CoTax.uvt
  let homeInterest := if eligibleHome then min statedHome (1200 * yearUvt) else 0 -- ET 119: «Hoy 1.200 Uvt».
  let qualifiedInterest := qualifiedBankInterest2025 original
  let netQualifiedInterest := pos (qualifiedInterest - homeInterest) -- ET 38 par. 1: «dichos costos y gastos serán deducidos previamente».
  let inflationExcluded := divR .down (netQualifiedInterest * 5543) BP -- Decreto 898/2026 art. 2: «año gravable 2025 ... (55,43%)».
  let c := { original with interest := original.interest - inflationExcluded }
  let ordinary := if c.year == 2026 then CoTax26.out args c else CoTax.out args c
  let old := if qualifiedInterest == 0 then ordinary else
    { ordinary with
      detail := ordinary.detail ++ [Out.d "bankInterestInflationExcluded" inflationExcluded],
      unsupported := ordinary.unsupported.filter (fun note => !note.startsWith "interest: componente inflacionario") ++
        (if qualifiedInterest == original.interest then [] else
          ["interest: ET arts. 38–41 applied to the stated qualifying bank income only; remaining interest included in full"]) }
  if !(c.year == 2025 || c.year == 2026) then old else
  let old := if statedHome > 0 && !eligibleHome then { old with unsupported := old.unsupported ++
    ["ET 119: home acquisition interest not determined without the individual payer and income attribution. For two adults without pooled capital income, coHomeLoanInterestSoleBorrowerPayer identifies the sole borrower and payer (1 or 2)."] } else old
  let oecd := args.contains "--oecd"
  let pensionProfile := (c.bool? "coOrdinaryPensionTwelveMonths").getD false
  let paidSelected := !oecd && PaidPensionHealth.selected c
  let minimumAnnual := 12 * minimumWage c.year
  let healthAssessment := sumInts (c.adults.map (fun a => pensionHealth c.year a.pension))
  let paidQualified := paidSelected && PaidPensionHealth.qualified c minimumAnnual healthAssessment
  let w5 := !oecd && (c.bool? "w5Contrib").getD true
  let pRate := if oecd then CoTax.oecdPensionTenthBp else CoTax.pensionRateEmployeeTenthBp
  let n := c.adults.length
  let sh := fun (x : Int) => if n == 2 then [half1 x, half2 x] else [x]
  let legacyDeps := c.childrenUnder (CoTax.depChildMaxAge + 1)
  let deps := qualifiedChildren c
  let claimant : Nat := match c.adults with
    | [a, b] => if b.wages > a.wages then 1 else 0
    | _ => 0
  let rows := (((c.adults.zip (sh c.interest)).zip (sh c.rentalIncome)).zip (sh c.dividends))
  let originalPs := (rows.zipIdx).map fun ((((a, i), r), d), k) =>
    originalPerson c.year a i r d (if k == claimant then deps else 0) pRate w5
  let rawAdults := (c.raw.getObjValAs? (Array Json) "adults").toOption.getD #[]
  let employeePensionCeased := fun (adult : Adult) (index : Nat) =>
    let record := (rawAdults[index]?).getD Json.null
    w5 && adult.wages > 0 && adult.pension > 0 && residentProfile c.raw && residentProfile record &&
      TaxKernel.K.«coEmployeeOldAgePensionCessationConfirmed».bool record
  let servicePaid := c.adults.zipIdx.map fun (adult, index) =>
    serviceContributionsPaid adult ((rawAdults[index]?).getD Json.null)
  let totalServicePaid := sumInts servicePaid
  let interestPaid := bankInterestPaid original c.interest
  let rentContext := { c with interest := c.interest - interestPaid }
  let volPenConfirmed := !oecd && c.adults.length == 1 && residentProfile c.raw &&
    TaxKernel.K.«coVoluntaryPensionConfirmed».bool c.raw && c.pensionContributions > 0
  let volPen := if volPenConfirmed then c.pensionContributions else 0
  let ps := ((c.adults.zip originalPs).zip servicePaid).zipIdx.map fun (((a, p), paid), index) =>
    let personalHome := if homePayer == some index then homeInterest else 0 -- ET art. 119: «para cada contribuyente».
    let beforeRent := normalizeTax c.year (revise c.year a p w5 paid interestPaid personalHome (employeePensionCeased a index) volPen)
    let assessed := applyCurrentRentalOffset c.year beforeRent (currentRentalOffset rentContext beforeRent)
    let revised := if !paidSelected then assessed else
      PaidPensionHealth.revise c minimumAnnual healthAssessment assessed
        (fun base => if c.year == 2026 then CoTax26.tax241Y c.year base else tax2412025 base)
    let pensionChange := if oecd || !pensionProfile then 0 else
      pensionHealth c.year a.pension + pensionSolidarity c.year a.pension -
        divR .halfUp (pos a.pension * CoTax.healthRatePensioner) BP
    { revised with social := revised.social + pensionChange }
  let rentalOffset := sumInts (ps.map (currentRentalOffset rentContext))
  if rentalOffset == 0 && !paidSelected && totalServicePaid == 0 && interestPaid == 0 && homeInterest == 0 && volPen == 0 && deps == legacyDeps && (ps.zip originalPs).all (fun (p, q) =>
    p.incr == q.incr && p.exempt25 == q.exempt25 && p.social == q.social && p.tax == q.tax && p.divDiscount == q.divDiscount) then old else
  let detail := (old.detail.map fun (k, v) =>
    let value : Option Int := match k with
      | "taxableIncome" => some (sumInts (ps.map fun p => p.general + p.pension + p.dividends))
      | "rentaLiquidaCedulaGeneral" => some (sumInts (ps.map (·.general)))
      | "incr" => some (sumInts (ps.map (·.incr)))
      | "exempt25" => some (sumInts (ps.map (·.exempt25)))
      | "limitedExemptAndDeductions" => some (sumInts (ps.map (·.limited)))
      | "dependantsDeduction" => some (sumInts (ps.map (·.depDed)))
      | "dependantsExtra72UVT" => some (sumInts (ps.map (·.depExtra)))
      | "dividendDiscount" => some (sumInts (ps.map (·.divDiscount)))
      | _ => none
    (k, value.map toJson |>.getD v)) ++
      (if rentalOffset > 0 then [Out.d "currentRentalDeficitAppliedToCapitalIncome" rentalOffset] else []) ++
      (if totalServicePaid > 0 then [Out.d "serviceMandatoryContributionsPaidINCR" totalServicePaid] else []) ++
      (if interestPaid > 0 then [Out.d "bankInterestMandatoryContributionsPaidINCR" interestPaid] else []) ++
      (match homePayer with
       | some payer => if homeInterest > 0 then
           [Out.d "homeLoanInterestBeforeGeneralLimit" homeInterest,
            Out.d "homeLoanInterestPayerAdult" (payer + 1)] -- ET art. 119: «intereses que se paguen ... para adquisición de vivienda del contribuyente».
         else []
       | none => []) ++
      (if !paidSelected then [] else if paidQualified then
        [Out.d "pensionHealthPaidINCR" ((PaidPensionHealth.paid c).getD 0),
         Out.d "rentaLiquidaCedulaPensiones" (sumInts (ps.map (·.pension)))]
       else [Out.dStr "pensionHealthPaidINCR" "uncomputed"])
  { old with
    incomeTax := sumInts (ps.map (·.tax)), employeeSocial := if oecd then old.employeeSocial else sumInts (ps.map (·.social)), detail,
    unsupported := ((if rentalOffset > 0 then old.unsupported.filter (fun s => !s.startsWith "rentalIncome: costs and expenses") else old.unsupported) |>.filter (fun s => !w5 || (
      !s.startsWith "contributions: the 1-SMMLV" && !s.startsWith "año gravable 2026:"))) ++ (if w5 then
      ["Employee contribution profile: ordinary remuneration in twelve full months, no subsidised contribution, integral salary or concurrent employers; 1-25 current-year SMMLV base. Payment rounding unresolved; other pension-income and allowance qualifications retain the existing profile."] else []) ++
      ["ET206(10): additional ET336(3) dependant deduction precedes the labour exemption; ET387/Law2411 child age19-25 requires declared qualified education, and over18 certified dependency requires its declared statutory facts. Existing highest-wage claimant retained; custody/support certification belongs to that claimant."] ++
      (if !oecd && pensionProfile && c.adults.any (fun a => a.pension > 0) then
        ["Pensioner contributions: declared ordinary resident contributory pension, twelve equal monthly mesadas; health under Law100 art204 par5 and MinSalud1271/2023 art1 item5, solidarity under Law100 art27(2)(d). Special/foreign regimes, additional or variable mesadas and below-minimum pension fractions require separate facts; existing annual rounding retained. Pension-income exclusion and payment proof require separate review."] else []) ++
      (if c.adults.zipIdx.any (fun (adult, index) => employeePensionCeased adult index) then
        ["Ley 100 arts. 17, 20, 27 and 204: coEmployeeOldAgePensionCessationConfirmed declares own ordinary old-age pension entitlement for all wage periods, regular private employment and no voluntary employee pension contribution. No wage pension contribution or surcharge on that pension base; wage health and separately applicable pensioner charges remain. Employer contributions require their own facts."] else []) ++
      (if !paidSelected then [] else PaidPensionHealth.notes c minimumAnnual healthAssessment) }

private def landKey := "coTaxableFixedLandGain"

private def fixedGainKey := "coTaxableFixedAssetGain"

def declaredYearMatches (record : Json) (year : Nat) : Bool :=
  match record.getObjVal? TaxKernel.K.«year».name with
  | .error _ => true
  | .ok declared => declared.getNat?.toOption == some year

/-- ET arts. 300 and 314: final taxable occasional gain on the resident's own fixed
asset, after fiscal cost, ordinary recapture, exemptions and loss offsets. The general
input requires completed holding months; the existing land input includes the term.
Neither input includes inventory or amounts also reported as itemized disposals. -/
private def confirmedFixedGain (c : HouseholdLine) : Int :=
  let amount := if (c.raw.getObjVal? fixedGainKey).isOk then
    if (c.raw.getObjVal? landKey).isOk || (PaidPensionHealth.integerField c.raw "coFixedAssetHeldMonths").getD 0 < 24 then 0 -- ET art. 300: «un término de dos años o más».
    else (PaidPensionHealth.integerField c.raw fixedGainKey).getD 0
  else (PaidPensionHealth.integerField c.raw landKey).getD 0
  if (c.year == 2025 || c.year == 2026) && c.adults.length == 1 && residentProfile c.raw &&
      (TaxKernel.K.«adults».arr c.raw).size == 1 && (TaxKernel.K.«adults».arr c.raw).all residentProfile &&
      noItems c.raw "disposals" && noItems c.raw "incomes" &&
      PaidPensionHealth.integerField c.raw "capitalGains" == some c.capitalGains && amount <= c.capitalGains then
    amount else 0

private def gainNote := "capitalGains: unclassified aggregate gains have no determined tax here. Report itemized disposals, or declare one final taxable amount under ET arts. 300 and 314: coTaxableFixedAssetGain with coFixedAssetHeldMonths, or coTaxableFixedLandGain under its land-specific conditions."

private def hasEmployerPlan (c : HouseholdLine) : Bool :=
  (TaxKernel.K.«adults».arr c.raw).any fun adult => TaxKernel.K.«employerPensionContribution».int adult > 0

private def planNote := "Employer pension allocation: PIT and employee contributions on the allocation are undetermined without its tax and salary facts. coVestedVoluntaryPensionConfirmed certifies one ordinary private employee, twelve full equal periods, additional vested current-year funding to a supervised voluntary individual account, no withdrawal, AFC, other exempt payments or deductions. coPrivatePensionPayTreatment separately classifies the payment as salary or agreed nonSalary remuneration. Unclassified funding is not an exemption."

/-- ET 126-1, 206(10), 336(3): the employer payment is included in labour income;
the plan exemption and the subsequent wage exemption share one annual ceiling. -/
private def planOut (args : List String) (c : HouseholdLine) (ordinary : Out) : Option Out := do
  guard ((c.year == 2025 || c.year == 2026) && !args.contains "--oecd" &&
    (c.bool? "w5Contrib").getD true && !TaxKernel.K.«coPlanOutsideResidentHousehold».bool c.raw &&
    residentProfile c.raw && c.adults.length == 1 &&
    noItems c.raw "incomes" && noItems c.raw "disposals")
  let adult ← c.adults.head?
  let records := TaxKernel.K.«adults».arr c.raw
  let record ← records[0]?
  let paid ← PaidPensionHealth.integerField record "employerPensionContribution"
  let treatment := (record.getObjValAs? String "coPrivatePensionPayTreatment").toOption
  guard (records.size == 1 && residentProfile record &&
    paid > 0 && adult.wages >= 0 && adult.pension == 0 &&
    !TaxKernel.K.«coEmployerOldAgePensionCessationConfirmed».bool record)
  let employment := adult.wages + paid
  let covered := match treatment with
    | some "salary" => some employment
    | some "nonSalary" => some (max adult.wages (employment * 60 / 100)) -- Ley 1393/2010 art. 30: «40% del total de la remuneración».
    | _ => none
  let qualified := TaxKernel.K.«coVestedVoluntaryPensionConfirmed».bool record && adult.selfEmployment >= 0 &&
      c.children.isEmpty && c.interest == 0 &&
      c.dividends == 0 && c.rentalIncome == 0 && c.capitalGains == 0 && c.charitable == 0 &&
      c.pensionContributions == 0 && TaxKernel.K.«homeLoanInterest».int c.raw == 0
  guard (qualified || covered.isSome)
  let payroll := match covered with
    | some base =>
      let (pension, health) := contributions c.year base
      { ordinary with employeeSocial := pension + health, detail := ordinary.detail ++
        [Out.d "employmentRemunerationBaseBeforeCap" base, Out.d "employeeContributionsOnRemuneration" (pension + health)] }
    | none => { ordinary with unsupported := ordinary.unsupported ++
        ["ET 126-1: PIT includes the vested plan. Payroll on the allocation is unclassified; employeeSocial and the PIT exclusion include no additional contribution on it. Supply coPrivatePensionPayTreatment for classified payroll."] }
  if !qualified then
    let detail := payroll.detail.map fun entry =>
      if entry.1 == "incr" then Out.dStr "incr" "uncomputed" else entry
    return { payroll with detail := detail, unsupported := payroll.unsupported ++
      ["Ley 1393 art. 30: classified employment remuneration determines employee pension and health separately from portfolio or independent-activity income. PIT and its base fields do not determine the additional employer funding's tax effect outside the confirmed isolated voluntary-plan profile."] }
  let uvt := if c.year == 2026 then CoTax26.uvtFor c.year else CoTax.uvt
  let gross := employment + adult.selfEmployment -- ET 126-1: «del ingreso laboral o ingreso tributario del año, según el caso»; independent personal services are not employer remuneration.
  let mandatory := payroll.employeeSocial + serviceContributionsPaid adult record -- ET 55, 56, 336(2): only actual attributable independent contributions.
  let net := pos (gross - mandatory)
  let fund := min paid (min (gross * 30 / 100) (3800 * uvt)) -- ET 126-1: «treinta por ciento (30%) ... tres mil ochocientas (3.800) UVT».
  let exempt := min (pos (net - fund) * CoTax.exempt25Rate / BP) (CoTax.exempt25CapUVT * uvt)
  let limited := min (fund + exempt) (min (net * CoTax.limitRate / BP) (CoTax.limitCapUVT * uvt)) -- ET 336(3): «cuarenta (40%) ... mil trescientas cuarenta (1.340) UVT».
  let taxable := pos (net - limited)
  let tax := if c.year == 2026 then CoTax26.tax241Y c.year taxable else tax2412025 taxable
  let details := [Out.d "incr" mandatory, Out.d "exempt25" exempt, Out.d "limitedExemptAndDeductions" limited,
    Out.d "taxableIncome" taxable, Out.d "rentaLiquidaCedulaGeneral" taxable,
    Out.d "grossLabourWithVestedPlan" gross, Out.d "voluntaryPlanExemptionBeforeJointLimit" fund]
  return { payroll with
    incomeTax := tax
    detail := payroll.detail.filter (fun entry => !(details.any fun item => item.1 == entry.1)) ++ details }

-- Ley 21 de 1982 arts. 1, 18, 20; Ley 789 de 2002 art. 3 & par. 1 num. 1:
-- subsidio familiar en dinero (cuota monetaria) for permanent workers earning <= 4 SMMLV
-- (>= 96 hrs/mo) whose combined household income <= 6 SMMLV, per dependant child <= 18
-- (2026 SMMLV 1,750,905 COP, Decreto 1469/2025 & Decreto 0159/2026; 2025 SMMLV 1,423,500 COP).
private def withSubsidioFamiliar (args : List String) (c : HouseholdLine) (o : Out) : Out :=
  let cuota := TaxKernel.K.«coSubsidioFamiliarMonthlyCuota».int c.raw
  if cuota <= 0 || args.contains "--oecd" || !(c.year == 2025 || c.year == 2026) || !residentProfile c.raw then o else
  let minAnnual := 12 * minimumWage c.year
  let totalIncome := sumInts (c.adults.map fun a => pos a.wages + pos a.selfEmployment + pos a.pension) +
    pos c.interest + pos c.rentalIncome + pos c.dividends
  let eligibleWorker := c.adults.any fun a => a.wages > 0 && a.wages <= 4 * minAnnual
  let eligibleDeps := c.childrenUnder 19
  let sub := if eligibleWorker && totalIncome <= 6 * minAnnual && eligibleDeps > 0 then 12 * cuota * (eligibleDeps : Int) else 0
  { o with
    benefits := o.benefits + sub
    unsupported := o.unsupported.filter (fun s => !s.startsWith "subsidio familiar")
    detail := o.detail ++ [Out.d "subsidioFamiliarMonthlyCuota" cuota, Out.d "subsidioFamiliarAnnual" sub] }

private def assessedOut (args : List String) (c : HouseholdLine) : Out :=
  let wages := out args c
  let ordinary := withSubsidioFamiliar args c (if !hasEmployerPlan c then wages else
    (planOut args c wages).getD { wages with unsupported := wages.unsupported ++ [planNote] })
  if c.capitalGains == 0 then ordinary else
  let gain := confirmedFixedGain c
  let retained := ordinary.unsupported.filter (fun note => !note.startsWith "capitalGains:")
  let notes := if gain > 0 && gain == c.capitalGains then retained else retained ++ [gainNote]
  if gain == 0 then { ordinary with unsupported := notes } else
  let tax := divR .down (gain * 1500) BP -- ET art. 314: «es quince por ciento (15%)».
  { ordinary with
    incomeTax := ordinary.incomeTax + tax
    unsupported := notes
    detail := ordinary.detail ++ (if (c.raw.getObjVal? fixedGainKey).isOk then
      [Out.d "taxableFixedAssetGain" gain, Out.d "fixedAssetOccasionalTax" tax]
      else [Out.d "taxableFixedLandGain" gain, Out.d "fixedLandOccasionalTax" tax]) }

private def landRoute (m : GlobalModel) (g : CanonGlobal) : HouseholdLine :=
  let routed := m.route g
  let routed := if hasEmployerPlan routed && (g.entity != .household || !residentProfile g.raw ||
      !noItems g.raw "incomes" || !noItems g.raw "disposals" || !g.incomes.isEmpty || !g.disposals.isEmpty ||
      !declaredYearMatches (g.raw.getObjValD TaxKernel.K.«household».name) g.year) then
    { routed with raw := routed.raw.setObjVal! TaxKernel.K.«coPlanOutsideResidentHousehold».name (toJson true) } else routed
  if ((routed.raw.getObjVal? landKey).isOk || (routed.raw.getObjVal? fixedGainKey).isOk || (routed.raw.getObjVal? interestPaidKey).isOk ||
      (routed.raw.getObjVal? TaxKernel.K.«homeLoanInterest».name).isOk) &&
      (g.entity != .household || !residentProfile g.raw ||
      !noItems g.raw "disposals" || !noItems g.raw "incomes" || !g.disposals.isEmpty || !g.incomes.isEmpty ||
      !declaredYearMatches (g.raw.getObjValD TaxKernel.K.«household».name) g.year) then
    { routed with raw := (((routed.raw.setObjVal! landKey Json.null).setObjVal! fixedGainKey Json.null).setObjVal! interestPaidKey Json.null).setObjVal! TaxKernel.K.«homeLoanInterest».name Json.null }
  else routed

def country : Country :=
  { CoTax.country with year := "2025,2026", compute := assessedOut [], computeWith := assessedOut }

def wrap (m : GlobalModel) : GlobalModel :=
  { m with
    route := landRoute m
    pit := fun args c =>
      if c.raw == Json.null then m.pit args c else
      (assessedOut args (if m.year == 2026 then { c with year := 2026 } else c)).toJson
    unsupported := fun args g => m.unsupported args g ++
      (if g.household.capitalGains > 0 && confirmedFixedGain (landRoute m g) < g.household.capitalGains then
        [gainNote] else []) }

end CoGlobal.EmployeeContributions

-- B4 unit-scaled statute tests: begin (expected values: arithmetic on the band starts / rates printed in the law and the unit value fixed by the DIAN resolution / decreto supremo, both quoted; not the model's output)
-- provenance: statute (law/et/estatuto_tributario_obj_20.transcription.txt: "ET art. 241 table (image estatuto_tributario_obj_20.gif): 0-1090 0%; >1090-1700 19%; >1700-4100 28% + 116 UVT; >4100-8670 33% + 788 UVT; >8670-18970 35% + 2296 UVT; >18970-31000 37% + 5901 UVT; >31000 39% + 10352 UVT", quoted; unit value law/dian_res_0193_2024.txt: "Fijar en cuarenta y nueve mil setecientos noventa y nueve pesos ($49.799) el valor de la Unidad de Valor Tributario (UVT) que regirá durante el año 2025", quoted): the law's row formula at each start x 49,799 pesos - 1 / = / + 1 (an exact upper endpoint stays in its row: "hasta") and 10 % above 31,000 UVT; the tax is within half a peso of the exact amount (ticks = 10,000 x pesos)
#guard (10000 * CoGlobal.EmployeeContributions.tax2412025 54280909 - 0).natAbs ≤ 5000
#guard (10000 * CoGlobal.EmployeeContributions.tax2412025 54280910 - 0).natAbs ≤ 5000
#guard (10000 * CoGlobal.EmployeeContributions.tax2412025 54280911 - 1900).natAbs ≤ 5000
#guard (10000 * CoGlobal.EmployeeContributions.tax2412025 84658299 - 57717039100).natAbs ≤ 5000
#guard (10000 * CoGlobal.EmployeeContributions.tax2412025 84658300 - 57717041000).natAbs ≤ 5000
#guard (10000 * CoGlobal.EmployeeContributions.tax2412025 84658301 - 57766842800).natAbs ≤ 5000
#guard (10000 * CoGlobal.EmployeeContributions.tax2412025 204175899 - 392416117200).natAbs ≤ 5000
#guard (10000 * CoGlobal.EmployeeContributions.tax2412025 204175900 - 392416120000).natAbs ≤ 5000
#guard (10000 * CoGlobal.EmployeeContributions.tax2412025 204175901 - 392416123300).natAbs ≤ 5000
#guard (10000 * CoGlobal.EmployeeContributions.tax2412025 431757329 - 1143434835700).natAbs ≤ 5000
#guard (10000 * CoGlobal.EmployeeContributions.tax2412025 431757330 - 1143434839000).natAbs ≤ 5000
#guard (10000 * CoGlobal.EmployeeContributions.tax2412025 431757331 - 1143385043500).natAbs ≤ 5000
#guard (10000 * CoGlobal.EmployeeContributions.tax2412025 944687029 - 2938638986500).natAbs ≤ 5000
#guard (10000 * CoGlobal.EmployeeContributions.tax2412025 944687030 - 2938638990000).natAbs ≤ 5000
#guard (10000 * CoGlobal.EmployeeContributions.tax2412025 944687031 - 2938638993700).natAbs ≤ 5000
#guard (10000 * CoGlobal.EmployeeContributions.tax2412025 1543768999 - 5155242275300).natAbs ≤ 5000
#guard (10000 * CoGlobal.EmployeeContributions.tax2412025 1543769000 - 5155242279000).natAbs ≤ 5000
#guard (10000 * CoGlobal.EmployeeContributions.tax2412025 1543769001 - 5155192483900).natAbs ≤ 5000
#guard (10000 * CoGlobal.EmployeeContributions.tax2412025 1698145900 - 5757262390000).natAbs ≤ 5000
-- B4 unit-scaled statute tests: end
