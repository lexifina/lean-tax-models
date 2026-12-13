import PhGlobal.Sub
import PhGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Philippines 2025: value-added tax (5111) and excise on motor fuels (5121)

Source: Republic Act No. 10963 (TRAIN Law, 2017), official signed copy (`world/B03-asia-east-se/ph/law/ra10963.pdf`,
OCR in `ph/law/train/p*.txt`, sha256 in `SHA256SUMS`), amending the NIRC of 1997:
* **NIRC Sec. 106 (A)** (as amended by RA 10963 s. 31): "a value-added tax equivalent to twelve percent (12%) of the gross
  selling price"; Sec. 108 the same on services.
* **Sec. 109 (1) (BB)**: exempt where "the gross annual sales and/or receipts do not exceed the amount of Three million
  pesos (P3,000,000)"; (AA) drugs for diabetes, high cholesterol and hypertension.
* **Sec. 148** (RA 10963 s. 43), "Effective January 1, 2020": (f) "Unleaded premium gasoline, per liter of volume capacity,
  Ten pesos (P10.00)"; (i) "Diesel fuel oil … per liter of volume capacity, Six pesos (P6.00)".
The other Sec. 109 (1) exemptions (agricultural food in its original state, hospital and education services, residential
lease up to P15,000 a month) are applied from the structure of the Code but their pages were not read (flagged).

**Motor Vehicle User's Charge (5200, session 9, grade A)**: Republic Act No. 8794 (2000): **s. 2** the MVUC, in lieu of the
registration fee and the private motor vehicle tax, "collected from and paid by the owner of the motor vehicle"; **s. 3 (b)**
base rates plus 100 % from the fourth year of the Act onwards (a private passenger car registered before the Act pays the
EO 43 tax plus 100 %, s. 3 (a): not modelled): private passenger cars by gross vehicle weight up to 1,600 kg P800, more
than 1,600 to 2,300 kg P1,800, more than 2,300 kg P4,000 (so P1,600, P3,600, P8,000 a year); motorcycles without sidecar
P120 (P240). The President may adjust the rates by the CPI at most once every five years: no adjustment order was located
(flag). Reading: the vehicle's `"massKg"` is taken as its GVW; cars first registered from 2001; SUVs (+15 % on utility
vehicles) and utility vehicles not modelled.
-/

namespace PhGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { name := "Value-added tax", standard := 1200, threshold := 3000000,
    classOf := fun gd => match gd with
      | .food | .health | .education | .rent | .financial | .insurance => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "NIRC Sec. 106 (A), 108 (12 %), Sec. 109 (1) (BB) (P3,000,000), as amended by RA 10963"

def excise : Excise :=
  { rates := [
      { good := .petrol, name := "Excise tax (unleaded premium gasoline)", perUnitNum := 10, statute := "NIRC Sec. 148 (f) as amended by RA 10963 (P10.00 per liter from 2020)" },
      { good := .diesel, name := "Excise tax (diesel fuel oil)", perUnitNum := 6, statute := "NIRC Sec. 148 (i) as amended by RA 10963 (P6.00 per liter from 2020)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem excise_valid : TaxKernel.Global.Excise.wf excise = true := by decide



def phMvucSt : String := "RA 8794 ss. 2, 3 (b) (base rate plus 100 % from the fourth year): "

def phMvuc : List VehicleTax :=
  [{ name := "Motor Vehicle User's Charge (private car, GVW up to 1,600 kg)", kinds := [.car], regFrom := 2001,
     when := [(.massKg, -1, 1600)], fixed := 1600, proRata := false, statute := phMvucSt ++ "P800 + 100 % = P1,600" },
   { name := "Motor Vehicle User's Charge (private car, GVW 1,601-2,300 kg)", kinds := [.car], regFrom := 2001,
     when := [(.massKg, 1600, 2300)], fixed := 3600, proRata := false, statute := phMvucSt ++ "P1,800 + 100 % = P3,600" },
   { name := "Motor Vehicle User's Charge (private car, GVW above 2,300 kg)", kinds := [.car], regFrom := 2001,
     when := [(.massKg, 2300, VehicleTax.noBound)], fixed := 8000, proRata := false, statute := phMvucSt ++ "P4,000 + 100 % = P8,000" },
   { name := "Motor Vehicle User's Charge (motorcycle without sidecar)", kinds := [.motorcycle],
     fixed := 240, proRata := false, statute := phMvucSt ++ "motorcycles without sidecar P120 + 100 % = P240" }]

/-- Held official Philippine amendments, all effective before2025: RA11976
NIRC106/10812% accrualgrosssales;109CC3000000;236separateactual/expected12month
registration and establishedstatus;1163%quarterlygrosssales(noncooperative
corporationonly). Inputcredit,export,specialstatus,thresholdcrossingallocation
and individual income elections need additional facts. Registered seller is
established for scoped consumer baskets. R/Q/H/AA exemptions require explicit
legal qualification; residential monthly perunit limit15000 is not basket total.
RA11534s12 UNESCOpublications and DOHlistedprescriptiondrugs;RA12023s5
accreditededucation;TRAIN109G hospitalservicesexcludingprofessionalfees.
Legacy coarse route remains when explicit PH facts are absent. -/
def phDate (date : String) : Bool :=
  match date.splitOn "-" with
  | [ys, ms, ds] =>
    let month := ms.toNat?.getD 0
    let day := ds.toNat?.getD 0
    let days : List Nat := [31,28,31,30,31,30,31,31,30,31,30,31]
    ys == "2025" && ms.length == 2 && ds.length == 2 && month >= 1 && month <= 12
    && day >= 1 && day <= (days[month-1]?).getD 0
  | _ => false

def phLineDate (raw : Lean.Json) (g : CanonGlobal) : String :=
  let date := TaxKernel.K.«date».str raw
  if date == "" then TaxKernel.K.«date».str g.raw else date

def phRate (good : Good) (sub : String) : Option Int :=
  match good, sub with
  | .other, "phOrdinaryDomestic" | .books, "phPublicationPrincipallyAdvertising"
  | .education, "phUnaccreditedCommercialTraining" | .medicines, "phOrdinaryNonExemptMedicine"
  | .health, "phProfessionalMedicalFee" | .rent, "phCommercialPremises" => some 1200
  | .books, "phUnescoBookNonAdvertising" | .newspapers, "phUnescoPeriodicalNonAdvertising"
  | .education, "phAccreditedInstitutionTeaching" | .medicines, "phDohListedPrescriptionMedicine"
  | .health, "phHospitalServiceNotProfessionalFee" | .rent, "phResidentialUnitMonthly15000OrLess" => some 0
  | _, _ => none

def phDue (good : Good) (raw : Lean.Json) (date : String) (value : Int) (inclusive : Bool) : Option Int :=
  if !phDate date || value < 0 then none else
  do
    let bp ← phRate good (TaxKernel.K.«sub».str raw)
    some (divR .down (value*bp) (if inclusive then BP+bp else BP))

def phScopedStatute : String := "NIRC106/108/109G,H,Q,R,AA,CC/116/128/236;RA11976ss16-18,24,29,34;RA11534s12;RA12023s5;RA10963s34;2025qualifieddomesticsupplies; https://elibrary.judiciary.gov.ph/thebookshelf/showdocs/2/96948 ; https://elibrary.judiciary.gov.ph/thebookshelf/showdocs/2/93191 ; https://elibrary.judiciary.gov.ph/thebookshelf/showdocs/2/97876"

def phBasketActive (g : CanonGlobal) : Bool :=
  (consumptionX g).any fun (_,x) => PhGlobal.PhScope.ofText x.sub == .scoped

def phBasketAmounts (g : CanonGlobal) : List (Option Int) :=
  let raw := TaxKernel.K.«consumption».arr g.raw
  g.consumption.zipIdx.map fun (s,i) =>
    let line := (raw[i]?).getD Lean.Json.null
    phDue s.good line (phLineDate line g) s.amount true

def phBasketReady (g : CanonGlobal) : Bool :=
  g.year == 2025 && phDate (TaxKernel.K.«date».str g.raw)
  && (consumptionX g).all (fun (s,x) => s.amount >= 0 && !x.imported)
  && (phBasketAmounts g).all (·.isSome)

def phBasket (g : CanonGlobal) : List Charge :=
  if g.consumption.isEmpty then [] else
  if !phBasketActive g then
    [vat.basketCharge g.consumption vatStatute]
  else if !phBasketReady g then [] else
    [charge .vat vat.name (isum (g.consumption.map (·.amount))) id
      (fun _ => isum ((phBasketAmounts g).map (·.getD 0)))
      (eventTag := some .basket) (bearer := .consumer) (statute := phScopedStatute)]

def phRegime (g : CanonGlobal) : String := TaxKernel.K.«vatRegime».str (g.raw.getObjValD TaxKernel.K.«company».name)
def phBusinessActive (g : CanonGlobal) : Bool := (phRegime g).startsWith "ph"

def phBusinessAmounts (g : CanonGlobal) : List (Option Int) :=
  let raw := TaxKernel.K.«sales».arr (g.raw.getObjValD TaxKernel.K.«company».name)
  g.company.sales.zipIdx.map fun (s,i) =>
    let line := (raw[i]?).getD Lean.Json.null
    phDue s.good line (phLineDate line g) s.net false

def phSmallReady (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  let net := isum (g.company.sales.map (·.net))
  phRegime g == "phUnregisteredSmall2025"
  && TaxKernel.K.«vatOrdinaryNonCooperativeCorporation».bool co false
  && TaxKernel.K.«vatNoPriorRegistrationLiability».bool co false
  && TaxKernel.K.«vatNoVatElection».bool co false
  && (["vatAnnualGrossSales", "vatPrevious12MonthTaxableSupplies", "vatExpected12MonthTaxableSupplies"].all
    (fun key => let total := intField co key (-1); total >= net && total >= 0 && total <= 3000000))
  && (TaxKernel.K.«sales».arr co).all (fun line => TaxKernel.K.«good».str line == "other" && TaxKernel.K.«sub».str line == "phOrdinaryDomestic")

def phBusinessReady (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  g.year == 2025 && phDate (TaxKernel.K.«date».str g.raw)
  && (phRegime g == "phRegistered2025" || phSmallReady g)
  && TaxKernel.K.«vatDomesticResident».bool co false
  && g.company.inputs.isEmpty && TaxKernel.K.«inputVat».int co 0 == 0
  && g.company.sales.all (fun s => s.net >= 0 && !s.exported)
  && (phBusinessAmounts g).all (·.isSome)

def phBusiness (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.sales.isEmpty then [] else
  if !phBusinessActive g then [vat.businessCharge g.company vatStatute] else
  if !phBusinessReady g then [] else
  [charge .vat vat.name (isum (g.company.sales.map (·.net))) id
    (fun _ => if phSmallReady g then 0 else isum ((phBusinessAmounts g).map (·.getD 0)))
    (eventTag := some .supplies) (bearer := .consumer) (statute := phScopedStatute)]


def phPercentage (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.sales.isEmpty || !phBusinessReady g || !phSmallReady g then [] else
  [charge .salesTax "Percentage tax (Section 116)" (isum (g.company.sales.map (·.net))) id
    (fun gross => divR .down (gross*3) 100)
    (event := "quarterly_supplies") (bearer := .entity) (statute := phScopedStatute)]

def familiesBase : List Family :=
  [{ name := "5111 VAT, 5121 excise on fuels", covers := [.vat, .salesTax, .excise, .useOfGoods],
     run := fun _ g _ =>
       phBasket g
       ++ phBusiness g ++ phPercentage g
       ++ excise.charges g.consumption
       ++ vehicleTaxCharges phMvuc g (firstOnly := true) }]

/-- NIRC Sec. 108 (A) as amended by RA 10963 s. 33: a value-added tax of twelve percent of gross receipts from the sale
of services, which include those of "non-life insurance companies (except their crop insurances), including surety,
fidelity, indemnity and bonding companies". A company sale of good insurance stated with `insuranceClass` "nonLife"
is taxed at the standard rate; other insurance sales stay outside the tax (life insurance bears the premium tax of
Sec. 123, not booked here). -/
def nonLifeInput (g : CanonGlobal) : CanonGlobal :=
  let raws := (TaxKernel.K.«sales».arr (g.raw.getObjValD TaxKernel.K.«company».name)).toList
  { g with company := { g.company with sales := g.company.sales.zipIdx.map fun (s, i) =>
      if s.good == .insurance && TaxKernel.K.«insuranceClass».str (raws.getD i Lean.Json.null) == "nonLife" then { s with good := .other } else s } }

def families : List Family :=
  familiesBase.map fun f => { f with run := fun a g p => f.run a (nonLifeInput g) p }

def absent : List Absent :=
  []

def notes : List String := ["PH 5111/5121: NIRC as amended by RA 10963 (TRAIN)", "PH 5200: Motor Vehicle User's Charge (RA 8794 s. 3 (b)) by gross vehicle weight via kernel VehicleTax"]

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if (phBasketActive g && !phBasketReady g) || (phBusinessActive g && g.entity == .company && !g.company.sales.isEmpty && !phBusinessReady g) then
    ["5111 grade C;5112 grade C: qualified2025resident supplies, establishedregistration or completeeligiblecorporate smallstatus required; inputcredits,exports,unknownqualifications and crossingperiods requireadditionalfacts"] else []) ++
  (if g.consumption.any (fun s => s.good == .cigarettes || s.good == .tobaccoOther || s.good == .beer || s.good == .wine || s.good == .spirits) then ["excise on tobacco (RA 11346, RA 11467) and alcohol (RA 11467) not read: not modelled"] else [])
  ++ (if g.consumption.any (fun s => s.good == .food || s.good == .health || s.good == .education || s.good == .rent) then ["Sec. 109 (1) exemptions other than (AA), (BB) taken from the Code's structure (pages not read)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .financial || s.good == .insurance) then ["banks and insurers pay percentage taxes (Secs. 121-123), not modelled"] else [])
  ++ vehicleTaxUnknown "MVUC" phMvuc g
  ++ vehicleTaxUnmatched "MVUC" phMvuc g
  ++ (if g.vehicles.isEmpty then [] else ["MVUC: the vehicle's massKg read as its gross vehicle weight; cars registered before 2001 (RA 8794 s. 3 (a): EO 43 tax + 100 %), utility vehicles, SUVs and vehicles for hire not modelled; no CPI adjustment order located"])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 1120 } == 120
#guard vat.net { turnover := 3000000, sales := [{ good := .other, net := 3000000 }] } == 0
#guard excise.duty { good := .petrol, amount := 6000, quantity := 100000 } == 1000
#guard excise.duty { good := .diesel, amount := 6000, quantity := 100000 } == 600
#guard phMvuc.length == 4
#guard (phMvuc.map (·.fixed)) == [1600, 3600, 8000, 240]

end PhGlobal.Consumption


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: Gregorian calendar, 2025 is not a leap year; month lengths 31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31; dates are YYYY-MM-DD as the input schema documents)
#guard (PhGlobal.Consumption.phDate "2025-01-31") && !(PhGlobal.Consumption.phDate "2025-01-32")
#guard (PhGlobal.Consumption.phDate "2025-02-28") && !(PhGlobal.Consumption.phDate "2025-02-29")
#guard (PhGlobal.Consumption.phDate "2025-03-31") && !(PhGlobal.Consumption.phDate "2025-03-32")
#guard (PhGlobal.Consumption.phDate "2025-04-30") && !(PhGlobal.Consumption.phDate "2025-04-31")
#guard (PhGlobal.Consumption.phDate "2025-05-31") && !(PhGlobal.Consumption.phDate "2025-05-32")
#guard (PhGlobal.Consumption.phDate "2025-06-30") && !(PhGlobal.Consumption.phDate "2025-06-31")
#guard (PhGlobal.Consumption.phDate "2025-07-31") && !(PhGlobal.Consumption.phDate "2025-07-32")
#guard (PhGlobal.Consumption.phDate "2025-08-31") && !(PhGlobal.Consumption.phDate "2025-08-32")
#guard (PhGlobal.Consumption.phDate "2025-09-30") && !(PhGlobal.Consumption.phDate "2025-09-31")
#guard (PhGlobal.Consumption.phDate "2025-10-31") && !(PhGlobal.Consumption.phDate "2025-10-32")
#guard (PhGlobal.Consumption.phDate "2025-11-30") && !(PhGlobal.Consumption.phDate "2025-11-31")
#guard (PhGlobal.Consumption.phDate "2025-12-31") && !(PhGlobal.Consumption.phDate "2025-12-32")
-- provenance: property (independent expected value: calendar, there is no month 13 and no day 0)
#guard !(PhGlobal.Consumption.phDate "2025-13-01") && !(PhGlobal.Consumption.phDate "2025-01-00")
-- B1 helper tests: end

-- B3 statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/train/p15.txt: "ere shall be levied, assessed and collected on every sale, barter or exchange of goods or properties, a value-added tax equivalent to twelve percent (12%) of the gross selling price or gross", quoted): standard rate 12 % on a round base; a supply not listed for another rate (`.other`) of net 1,000,000 bears 120,000, and a tax-inclusive price of 1,120,000 holds 120,000
#guard PhGlobal.Consumption.vat.outputTax [{ good := .other, net := 1000000 }] == 120000
#guard PhGlobal.Consumption.vat.embedded { good := .other, amount := 1120000 } == 120000
-- B3 statute tests: end

-- B4 excise statute tests: begin (expected values: the specific rate printed in the saved official text x a round quantity, arithmetic only; not the model's output)
-- provenance: statute (law/train/p29.txt: "Se 58 “@ Unleaded premium gasoline, per liter of volume capacity, Ten pesos (P10.00); “(g) Aviation turbo jet fuel, aviatio", quoted; 10.00 pesos per liter, unleaded premium gasoline): 1,000 litres x 10.00 = 10,000.00
#guard (PhGlobal.Consumption.excise.rates[0]!).specific { good := .petrol, amount := 0, quantity := 1000000 } == 10000
-- provenance: statute (law/train/p29.txt: "r thereof; -“@) Diesel. fuel oil, and on similar fuel oils , having more or less the same generating power, per liter of volume capacity, Six pesos (P6.00); “@) Liquefied petroleum gas, per kilo", quoted; 6.00 pesos per liter, diesel fuel oil): 1,000 litres x 6.00 = 6,000.00
#guard (PhGlobal.Consumption.excise.rates[1]!).specific { good := .diesel, amount := 0, quantity := 1000000 } == 6000
-- B4 excise statute tests: end
