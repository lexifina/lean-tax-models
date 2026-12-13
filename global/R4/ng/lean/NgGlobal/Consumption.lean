import R4Common
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Nigeria 2025: VAT (5111) and excises (5121) (generated from `R4/specs/ng.json` by `R4/tools/gen_country.py`)

Historical generated-path source note (qualified2025 path below uses subsequently read signed Acts). No usable 2025 text for these headings: only Finance Act OCR fragments (2019-2023) are held; the 2025 consolidations (CITA, VAT Act) and the Nigeria Tax Act 2025 are not. Pass 9 (CIT): Finance Act 2019 (official gazette, firs.gov.ng/wp-content/uploads/2021/02/finance-act-2019-official-gazette-1.pdf via an archived copy) and Finance Act 2021 (firs.gov.ng/wp-content/uploads/2022/04/Finance-Act-2021-Gazetted.pdf via an archived copy), OCR (tesseract eng) in `R4/fetch/ng9/` (SHA256SUMS); Finance Act 2020 and 2023 OCR already held (`world/B02-g20/ng/law/`); Finance Act 2023 Part III amends CITA s. 14, 32, 34, 37 and the Second Schedule only. Finance Act 2022 not held (flagged). The Nigeria Tax Act 2025 applies from 2026. Thirteenth pass: FIRS public notice on withholding tax (an archived copy of firs.gov.ng PUBLIC-NOTICE-ON-WHT-3.pdf, PDF dated 2015-06-10; `R4/fetch/p13/ng_wht_notice.pdf`) section 3 'Prevailing tax rates for WHT payments' (CITA Cap. C21 and the WHT regulations; final tax for non-residents). Fourteenth pass: Deduction of Tax at Source (Withholding) Regulations 2024, gazette copy (14 pages) saved as `R4/fetch/p14/ng_wht_regs2024.pdf`.

Finance Act 2020 (OCR) s. 42: "Substitute for section 4 of the Act, a new section '4': 'Rate of tax. 4. The tax shall be computed at the rate of 7.5% with effect from 1 February 2020, on the value of all goods and services, except that goods and services listed under Part III of the First Schedule to this Act shall be taxed at zero rate.'" Finance Act 2023 Part IX amends ss. 7, 14 and 16 only. The Nigeria Tax Act 2025 applies from 1 January 2026. Grade B: the FA 2021 (and FA 2022, if any) were not held.


-/

namespace NgGlobal
open TaxKernel TaxKernel.Global

def vatX : Vat :=
  { name := "Value Added Tax", standard := 750, reduced := 0, reduced2 := 0,
    threshold := 0,
    classOf := fun gd => match gd with
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vatX_valid : TaxKernel.Global.Vat.wf vatX = true := by decide

def vatLegacy : Family := R4.vatFamily vatX "Value Added Tax Act Cap. V1 LFN 2004 s. 4 as substituted by the Finance Act 2020 s. 42 (7,5 % from 1 February 2020); Finance Act 2023 Part IX (ss. 22-24) does not amend s. 4; Finance Act 2021 not held"

/-- VATAct4/15/46/FirstSchedule as amended by FinanceActs2019ss38/46/47,
2020ss42/44/45,2021s32,2023s25. Signed enrolled2020/2023 Acts read:
https://lirs.gov.ng/assets/docs/FINANCEACT.pdf
https://lirs.gov.ng/assets/docs/Finance-Act-2021-Gazetted.pdf
https://lirs.gov.ng/assets/docs/Finance_Act_2023.pdf
Basic-food definition read; exemption corroborated by the Presidency2019Act
guidance. Selected continuing2025 categories, no complete consolidation claim.
Tax-liable status is established at the eventdate, never inferred from annual
crossing totals. Small status requires complete actual/expected totals, no
prior/elected liability and no upstream petroleum activity. No inputcredits. -/
def ngDate (date : String) : Bool :=
  match date.splitOn "-" with
  | [ys, ms, ds] =>
    let month := ms.toNat?.getD 0
    let day := ds.toNat?.getD 0
    let days : List Nat := [31,28,31,30,31,30,31,31,30,31,30,31]
    ys == "2025" && ms.length == 2 && ds.length == 2 && month >= 1 && month <= 12
    && day >= 1 && day <= (days[month-1]?).getD 0
  | _ => false

def ngLineDate (line : Lean.Json) (g : CanonGlobal) : String :=
  let date := TaxKernel.K.«date».str line
  if date == "" then TaxKernel.K.«date».str g.raw else date

def ngRate (good : Good) (sub : String) : Option Int :=
  match good, sub with
  | .other, "ngOrdinaryDomestic" | .clothing, "ngOrdinaryDomestic" => some 750
  | .food, "ngBasicWhiteBrownBread" | .food, "ngBasicRiceGrain"
  | .food, "ngBasicFreshMilk" | .food, "ngBasicRawMeat"
  | .food, "ngBasicFreshFruit" | .food, "ngCulinarySalt" => some 0
  | .other, "ngLocalSanitaryPads" | .education, "ngSchoolTuition"
  | .financial, "ngMicrofinanceBankService" | .transport, "ngNigeriaRegisteredAirlineTicket"
  | .rent, "ngAgriculturalEquipmentHire" | .rent, "ngPermanentBuildingInterest"
  | .other, "ngCommercialAircraftSpare" => some 0
  | _, _ => none

def ngBasketActive (g : CanonGlobal) : Bool :=
  (TaxKernel.K.«consumption».arr g.raw).any (fun line => (TaxKernel.K.«sub».str line).startsWith "ng")

def ngBasketAmounts (g : CanonGlobal) : List (Option Int) :=
  let raw := TaxKernel.K.«consumption».arr g.raw
  g.consumption.zipIdx.map fun (s,i) => do
    let line := (raw[i]?).getD Lean.Json.null
    if s.amount < 0 || TaxKernel.K.«imported».bool line false || !ngDate (ngLineDate line g) then none else
    let bp ← ngRate s.good (TaxKernel.K.«sub».str line)
    some (divR .down (s.amount*bp) (BP+bp))

def ngBasketReady (g : CanonGlobal) : Bool :=
  g.year == 2025 && ngDate (TaxKernel.K.«date».str g.raw) && (ngBasketAmounts g).all (·.isSome)

def ngBusinessActive (g : CanonGlobal) : Bool :=
  (TaxKernel.K.«vatRegime».str (g.raw.getObjValD TaxKernel.K.«company».name)).startsWith "ng"

def ngSmall (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  let actual := TaxKernel.K.«vatActualAnnualTaxableSupplies».int co (-1)
  let expected := TaxKernel.K.«vatExpectedAnnualTaxableSupplies».int co (-1)
  -- VAT Act Cap. V1 s. 15(1)-(2) as substituted by Finance Act 2019 s. 38 and amended by FA 2021 s. 32:
  -- threshold is taxable supplies "either singularly or cumulatively in any calendar year, is N25,000,000 or more";
  -- prior/declared actual = 0 with a single supply < N25,000,000 remains below N25,000,000 (2025; repealed 1.1.2026 by NTA 2025 s. 195(j)).
  TaxKernel.K.«vatRegime».str co == "ngSmall2025"
  && actual >= 0 && expected >= actual && actual < 25000000 && expected < 25000000
  && isum (g.company.sales.map (·.net)) < 25000000
  && TaxKernel.K.«vatNoPriorRegistrationLiability».bool co false
  && TaxKernel.K.«vatNoVoluntaryRegistration».bool co false
  && !TaxKernel.K.«vatLiabilityEstablished».bool co false
  && !TaxKernel.K.«vatUpstreamPetroleum».bool co true

def ngBusinessAmounts (g : CanonGlobal) : List (Option Int) :=
  let raw := TaxKernel.K.«sales».arr (g.raw.getObjValD TaxKernel.K.«company».name)
  g.company.sales.zipIdx.map fun (s,i) => do
    let line := (raw[i]?).getD Lean.Json.null
    if s.net < 0 || s.exported || !ngDate (ngLineDate line g) then none else
    let bp ← ngRate s.good (TaxKernel.K.«sub».str line)
    some (if ngSmall g then 0 else divR .down (s.net*bp) BP)

def ngBusinessReady (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  g.year == 2025 && ngDate (TaxKernel.K.«date».str g.raw) && TaxKernel.K.«vatDomesticResident».bool co false
  && g.company.inputs.isEmpty && TaxKernel.K.«inputVat».int co 0 == 0
  && (ngSmall g || (TaxKernel.K.«vatRegime».str co == "ngLiable2025" && TaxKernel.K.«vatLiabilityEstablished».bool co false))
  && (ngBusinessAmounts g).all (·.isSome)

def ngStatute : String := "VATAct4/15/46/FirstSchedule asFA2019ss38/46/47,FA2020ss42/44/45,FA2021s32,FA2023s25;selected2025qualifiedfacts https://lirs.gov.ng/assets/docs/FINANCEACT.pdf ; https://lirs.gov.ng/assets/docs/Finance-Act-2021-Gazetted.pdf"

def vat : Family :=
  { name := vatLegacy.name, covers := [.vat], run := fun es g rs =>
    let old := vatLegacy.run es g rs
    (if ngBasketActive g then
      if !ngBasketReady g || g.consumption.isEmpty then [] else
      [charge .vat vatX.name (isum (g.consumption.map (·.amount))) id
        (fun _ => isum ((ngBasketAmounts g).map (·.getD 0)))
        (eventTag := some .basket) (bearer := .consumer) (statute := ngStatute)]
    else old.filter (fun c => !c.isEvent .supplies)) ++
    (if ngBusinessActive g && g.entity == .company then
      if !ngBusinessReady g || g.company.sales.isEmpty then [] else
      [charge .vat vatX.name (isum (g.company.sales.map (·.net))) id
        (fun _ => isum ((ngBusinessAmounts g).map (·.getD 0)))
        (eventTag := some .supplies) (bearer := .consumer) (statute := ngStatute)]
    else old.filter (fun c => c.isEvent .supplies)) }


-- the standard rate as printed: 7.5 % inside a tax-inclusive 10750
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vatX.embedded { good := .other, amount := 10750 } == 750

def consumptionNotes (g : CanonGlobal) : List String :=
  (if (ngBasketActive g && !ngBasketReady g) || (ngBusinessActive g && g.entity == .company && !g.company.sales.isEmpty && !ngBusinessReady g) then
    ["5111 grade C: explicit qualified2025 domestic facts, established liability or complete small-status facts required; dates/inputcredits/nonresidentcollection/other schedules unresolved"] else []) ++
  if g.consumption.isEmpty || (ngBasketActive g && ngBasketReady g) then [] else
  ["First Schedule Part I/II exemptions (basic food items, medical and pharmaceutical products, books, educational materials, ...) and Part III zero-rated items are not applied: the schedules were not read", "excises not modelled: only Finance Act OCR fragments (2019-2023) are held; the 2025 consolidations (CITA, VAT Act) and the Nigeria Tax Act 2025 are not"]


-- provenance: statute (Finance Act 2020 s. 42, VAT Act s. 4: "at the rate of 7.5%"; 750 bp, 2025)
#guard ngRate .other "ngOrdinaryDomestic" == some 750
-- provenance: statute (VAT Act s. 15(1) as substituted by FA 2019 s. 38: "N25,000,000 or more" makes the supplier liable; 2025 only)
def ngSmallT (a e s : Int) : CanonGlobal :=
  { id := "c", entity := .company, household := { id := "c" },
    raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("vatRegime", Lean.Json.str "ngSmall2025"), ("vatActualAnnualTaxableSupplies", Lean.toJson a), ("vatExpectedAnnualTaxableSupplies", Lean.toJson e), ("vatNoPriorRegistrationLiability", Lean.Json.bool true), ("vatNoVoluntaryRegistration", Lean.Json.bool true), ("vatLiabilityEstablished", Lean.Json.bool false), ("vatUpstreamPetroleum", Lean.Json.bool false)])],
    company := { sales := [{ good := .other, net := s }] } }
-- provenance: statute (VAT Act s. 15(1), FA 2019 s. 38: N24,999,999 is below N25,000,000; N25,000,000 is "N25,000,000 or more")
#guard ngSmall (ngSmallT 24999999 24999999 24999999) == true
#guard ngSmall (ngSmallT 25000000 25000000 24999999) == false
#guard ngSmall (ngSmallT 24999999 25000000 24999999) == false
#guard ngSmall (ngSmallT 24999999 24999999 25000000) == false

end NgGlobal


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: Gregorian calendar, 2025 is not a leap year; month lengths 31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31; dates are YYYY-MM-DD as the input schema documents)
#guard (NgGlobal.ngDate "2025-01-31") && !(NgGlobal.ngDate "2025-01-32")
#guard (NgGlobal.ngDate "2025-02-28") && !(NgGlobal.ngDate "2025-02-29")
#guard (NgGlobal.ngDate "2025-03-31") && !(NgGlobal.ngDate "2025-03-32")
#guard (NgGlobal.ngDate "2025-04-30") && !(NgGlobal.ngDate "2025-04-31")
#guard (NgGlobal.ngDate "2025-05-31") && !(NgGlobal.ngDate "2025-05-32")
#guard (NgGlobal.ngDate "2025-06-30") && !(NgGlobal.ngDate "2025-06-31")
#guard (NgGlobal.ngDate "2025-07-31") && !(NgGlobal.ngDate "2025-07-32")
#guard (NgGlobal.ngDate "2025-08-31") && !(NgGlobal.ngDate "2025-08-32")
#guard (NgGlobal.ngDate "2025-09-30") && !(NgGlobal.ngDate "2025-09-31")
#guard (NgGlobal.ngDate "2025-10-31") && !(NgGlobal.ngDate "2025-10-32")
#guard (NgGlobal.ngDate "2025-11-30") && !(NgGlobal.ngDate "2025-11-31")
#guard (NgGlobal.ngDate "2025-12-31") && !(NgGlobal.ngDate "2025-12-32")
-- provenance: property (independent expected value: calendar, there is no month 13 and no day 0)
#guard !(NgGlobal.ngDate "2025-13-01") && !(NgGlobal.ngDate "2025-01-00")
-- B1 helper tests: end
