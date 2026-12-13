import MyGlobal.Model
import MyGlobal.Y2026.Nis
import MyGlobal.Y2026.Vehicle
import MyGlobal.Y2026.Property
import TaxKernel.Keys
import TaxKernel.KeyRead
import MyGlobal.FamilyIds

/-!
# Malaysia: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/my.json` (Finance Act 2025, Act 874). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/my_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | unchanged (Act 874 leaves the rates and modelled reliefs) |
| 1200 corporate + withholding, 1100 dividend tax and RPGT | unchanged (Act 874 read) |
| 4400 property transfers | changed: item 32 (ab) foreign buyers 8 % | `Y2026.Property` |
| other families | unknown |
-/

namespace MyGlobal.Y2026
open TaxKernel TaxKernel.Global


open MyGlobal.Consumption

/-- Qualified manufacturer/import sales retain the represented2025 HS/rate,
status and value rules throughout2026: carried forward,2026unverified.
Both event/invoice dates must be valid2026 dates; prior-year invoices,
registration transitions, special areas and other HS lines remain unpriced. -/

def salesTaxDate26 (s : String) : Bool :=
  dateYear? s == some 2026 && (dayOfYear? 2026 s).isSome

def salesTaxBusinessReady26 (g : CanonGlobal) : Bool :=
  let co := salesTaxCompany g
  let dt := (g.str? "date").getD ""
  let inv := TaxKernel.K.«salesTaxInvoiceDate».str co
  g.year == 2026 && TaxKernel.K.«salesTaxArea».str co == "principal"
  && salesTaxDate26 dt && salesTaxDate26 inv && dateKey inv <= dateKey dt
  && (salesTaxSupplies g).all (fun j => (salesTaxRate j).isSome && nonnegField j "net" >= 0 && !TaxKernel.K.«export».bool j)
  && (salesTaxStatus g == "registeredManufacturer" ||
      -- Sales Tax Act 2018 (Act 806) ss. 8, 12(1)-(2), 13(1)-(3); P.U. (A) 209/2018 para. 2 (RM500,000; carried forward 2026 unverified):
      -- unregistered manufacturer is not liable to register while both rolling 12-month tests (and current supply) do not exceed RM500,000.
      (salesTaxStatus g == "unregisteredBelowThreshold"
       && nonnegField co "salesTaxPrevious12MonthsValue" >= 0
       && nonnegField co "salesTaxPrevious12MonthsValue" <= 500000
       && nonnegField co "salesTaxNext12MonthsValue" >= 0
       && nonnegField co "salesTaxNext12MonthsValue" <= 500000
       && isum ((salesTaxSupplies g).map (fun j => nonnegField j "net")) <= 500000))

def salesTaxBusinessCharges26 (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.sales.isEmpty || !salesTaxBusinessReady26 g then [] else
  let net := isum ((salesTaxSupplies g).map (fun j => nonnegField j "net"))
  let due := if salesTaxStatus g == "unregisteredBelowThreshold" then 0 else
    isum ((salesTaxSupplies g).map fun j => divR .down (nonnegField j "net" * (salesTaxRate j).getD 0) BP)
  [charge .salesTax "Sales tax (Act 806)" net id (fun _ => due)
    (eventTag := some .supplies) (bearer := .consumer) (statute := salesTaxSource ++ "; carried forward, 2026 unverified")]

def salesTaxImportReady26 (g : CanonGlobal) (j : Lean.Json) : Bool :=
  let dt := TaxKernel.K.«date».str j
  let inv := TaxKernel.K.«salesTaxInvoiceDate».str j
  g.year == 2026 && TaxKernel.K.«salesTaxEvent».str j == "commercialImport"
  && TaxKernel.K.«salesTaxArea».str j == "principal" && TaxKernel.K.«imported».bool j
  && salesTaxDate26 dt && salesTaxDate26 inv && dateKey inv <= dateKey dt
  && (salesTaxRate j).isSome && nonnegField j "amount" >= 0
  && nonnegField j "customsValue" >= 0 && nonnegField j "customsDutyPaid" >= 0
  && nonnegField j "exciseDutyPaid" >= 0

def salesTaxImportCharges26 (g : CanonGlobal) : List Charge :=
  (salesTaxImports g).filterMap fun j =>
    if !salesTaxImportReady26 g j then none else
    let base := nonnegField j "customsValue" + nonnegField j "customsDutyPaid" + nonnegField j "exciseDutyPaid"
    some (charge .salesTax "Sales tax (Act 806)" base id
      (fun b => divR .down (b * (salesTaxRate j).getD 0) BP)
      (event := "basket commercial import") (bearer := .consumer) (statute := salesTaxSource ++ "; carried forward, 2026 unverified"))

def salesTaxFamily26 : Family :=
  { name := "5112 Sales tax (Act 806)", covers := [.salesTax],
    run := fun _ g _ => salesTaxBusinessCharges26 g ++ salesTaxImportCharges26 g }

def salesTaxUnsupported26 (g : CanonGlobal) : List String :=
  (if g.entity == .company && !g.company.sales.isEmpty && !salesTaxBusinessReady26 g then
    ["5112 grade C: Act806 manufacturer sales need valid status, selected ten-digit HS classification, ordinary territory, s9value and 2026 event/invoice dates; unregistered status also needs both rolling12month values<=RM500000; registration transitions and person exemptions unpriced"] else []) ++
  (if (salesTaxImports g).any (fun j => !salesTaxImportReady26 g j) then
    ["5112 grade C: commercial import needs selected HS, ordinary territory, valid2026 event/invoice dates and s9(2)customs value plus actual customs/excise duties payable; special/low-value/traveller regimes unpriced"] else [])

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 corporate income tax and withholding" =>
    .same "Income Tax Act 1967 Sch. 1 Part I paras 2, 2A (24 %, SME bands), Sch. 1 Part XXI / s. 65E (CGT on unlisted MY shares), ss. 109, 109B, Sch. 6 para 12B, and RPGT Act 1976 Sch. 5 Parts II & III (company MY real property disposals: 30/20/15/10 % MY-incorporated, 30/10 % foreign-incorporated; HASiL updated 2026-06-23) unchanged for YA 2026"
  | "1100 dividend tax and RPGT" =>
    .replace [MyGlobal.Capital.capF26]
  | "4400 transfer duties on property" => .replace MyGlobal.Y2026.Property.families26
  | "5123 customs import duty (WTO IDB 2025)" =>
    .same "WTO IDB 2026 MFN applied rates equal to IDB 2025 on all 155 pack lines (research errata 2026-11-22, reviewer H2, B; the 2025 tariff rules reused for 2026 events)"
  | "3000 HRD levy" =>
    .same "PwC WTS Malaysia, last reviewed 16 June 2026. Grade B. Corporate other taxes: HRD levy 1 % of monthly wages for employers with ten or more employees (the 2025 model rate; the 0.5 % rate for small employers stays unmodelled). (Reviewer R14; builder B12, B)"
  | "5112 Sales tax (Act 806)" => .replace [salesTaxFamily26]
  | "5112 Sales tax (Act 806) basket" =>
    .same "Sales Tax (Rate of Sales Tax) Order 2025 P.U. (A) 170/2025 para. 2(1): 10 % general rate on taxable goods, subject to statutory exceptions and para. 2(3) scheduled rates; 2026: same rate (MySST 2026 announcements do not show a rate change for clothing or other goods; carried forward, 2026 unverified)"
  | "5126 Service tax (Act 807)" =>
    .replace ((MyGlobal.model.families.filter ((·.id == some MyGlobal.FamilyIds.fam5126ServiceTaxAct807))).map fun f =>
      { f with run := fun a g p => ((f.run a g p).map fun ch => { ch with statute := ch.statute ++ (if ch.tax.startsWith "Lesen kenderaan motor" then MyGlobal.Y2026.Vehicle.lkm26 else "; 2026: Reviewer R14: PwC WTS Malaysia, last reviewed 16 June 2026. Grade B. Corporate other taxes: service tax generally 8 %, 6 % for food and beverage, construction, telecommunication, private healthcare and education services; the same 8 % / 6 % split as the 2025 model (P.U. (A) 64/2024, P.U. (A) 173/2025). The First Schedule scope and thresholds remain unread (as in 2025). (research B; builder B16: kept; the entry 6 charges of this family: MyGlobal.Y2026.Vehicle)") }) ++ MyGlobal.Y2026.Vehicle.evCharges g })
  | "5121 Excise duty (Excise Act 1976) (reviewer X2)" => .replace [MyGlobal.X2Excise5.family26]
  | "4400 stamp duty on share contract notes" =>
    .same "Stamp Duty (Remission) (No. 3) Order 2023, P.U.(A) 208/2023 (Skrine 7.2023; RW2, B): the contract-note duty on listed shares is 0.10 % (statutory 0.15 %) with the RM 1,000 cap per note for notes executed 13.7.2023 to 12.7.2028, which holds all of 2025 and 2026; the 2026 Budget 0.1 % / RM 200 cap is for structured warrants only"
  | "2200 employer social contributions" =>
    .same "PwC Malaysia individual other taxes (16.6.2026) and RW2: SOCSO employer maximum RM 104.15 a month and EIS 0.2 % to RM 11.90, unchanged in 2026 (B); mandatory employer EPF (Act 452 s. 2, s. 43(1), Third Schedule Part A para. 1; P.U. (A) 218/2022 in force 01-07-2022, AGC online 2026 consolidation as at 01-10-2025) applies continuously in 2025 and 2026 on cash wages for under-60 employees; the Non-Employment Injury Scheme (Lindung 24 Jam) of 1.6.2026 (0.75 % of salary, wage ceiling RM 6,000) is borne by the employee, so it is not an employer charge here"
  | "2100 SOCSO Non-Employment Injury Scheme (employee) (reviewer K4)" => .replace [MyGlobal.K4Attr13.family26]
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => (MyTax.country26.computeWith args c).toJson)
      "Income Tax Act 1967 Sch. 1 Part I, s. 46 (1) (a)-(c), s. 48 and s. 6A untouched by Finance Act 2025 (Act 874); EPF Act 1991 (Act 452) Third Schedule Part A para. 1 (AGC online 2026 consolidation as at 1 October 2025, P.U. (A) 218/2022) exact monthly band upper bounds via ceilDiv across all bands through RM20,000/month and 11% rounded up to next ringgit above RM20,000/month; SOCSO/EIS tables carried forward",
    families := familyYear,
    extra := [],
    absent := [{ oecd := .estate, why := "PwC WTS Malaysia, last reviewed 16 June 2026. Grade B. Individual other taxes: \"There are no inheritance, estate, or gift taxes in Malaysia.\" (builder B13)" }, { oecd := .wealth, why := "PwC WTS Malaysia, last reviewed 16 June 2026. Grade B. Individual other taxes: \"There are no net wealth/worth taxes in Malaysia.\" (builder B13)" }],
    notes := ["Malaysia 2026: kernel 2.10.0 dated model; family statuses in MyGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"] ++ MyGlobal.Social.notes,
    keepUnsupported := false,
    unsupported := fun args g => MyGlobal.Social.employerEpfUnpriced g ++ salesTaxUnsupported26 g ++ (if (g.entity == .company && !g.company.sales.isEmpty) || !(salesTaxImports g).isEmpty then ["MY5112: represented2025 qualified sales-tax subset carried forward, 2026 unverified; other HS classifications and prior-year invoices unpriced"] else []) ++ MyGlobal.K4Attr13.notes26 g ++ MyGlobal.X2Excise5.notes26 g ++ [] ++ [] ++ (MyGlobal.Y2026.Vehicle.notes26 g) }

/-- The new2025 own-account contribution does not extend the2026 coverage list. -/
def modelBase26 : GlobalModel :=
  ({ MyGlobal.model with families := MyGlobal.model.families.map fun f =>
      if (f.id == some MyGlobal.FamilyIds.fam2200EmployerSocialContributions) then
        { f with covers := MyGlobal.Social.legacyFam0.covers }
      else f } : GlobalModel).forYear plan

/-- Assessment rates (cukai taksiran) on a home (2 Dec 2026). Local Government Act 1976 (Act 171; Laws of
Malaysia reprint as at 1 December 2012 on the Attorney General's Chambers site, lom.agc.gov.my, read 3 Dec 2026)
s. 127: «The local authority may, with the approval of the State Authority ... impose ... the annual rate or rates
within a local authority area»; s. 130 (1): assessed «upon the annual value of holdings or upon the improved value
of holdings as the State Authority may determine»; s. 130 (2) (a): on annual value the rates «shall not exceed
thirty-five per centum of the annual value»; ss. 133, 146: payable half-yearly by the owner; s. 136: «When the rate
in respect of any holding imposed is less than five ringgit in one year, no rate shall be payable» (not applied
here). The Act extends to Peninsular Malaysia only; amending Acts after 2012 were not checked. The rate is the local authority's: it is read from `localRates.propertyTax` (percent of the annual
value; on the line, in the household or on the asset). Without it the rate of Dewan Bandaraya Kuala Lumpur for a
residential building is used, as published by its valuation department (dbkl.gov.my, Jabatan Penilaian dan
Pengurusan Harta, read 2 Dec 2026): «Bangunan Kediaman 4 [%]», «Nilai Tahunan x Kadar peratusan cukai taksiran»,
«Anggaran sewa kasar setahun yang dijangka munasabah diperolehi daripada bangunan berkenaan». The base is the asset's
`annualValue`; without it nothing is booked and the line is listed. Not modelled: quit rent or parcel rent (cukai
tanah, a State rate per square metre under the National Land Code), the 2 % rate of low-cost flats and village
buildings, and commercial rates. -/
def assessmentTax : LocalTax :=
  { key := "propertyTax", name := "Cukai taksiran (assessment rates, residential)", base := .annualValue [.home],
    unit := .percent, maxNum := 35, maxDen := 1,
    default := some { municipality := "Kuala Lumpur", num := 4, den := 1, source := "Dewan Bandaraya Kuala Lumpur, Jabatan Penilaian dan Pengurusan Harta: Bangunan Kediaman 4 %", date := "2026-12-02" },
    statute := "Local Government Act 1976 (Act 171) ss. 127, 130 (1)-(2): the local authority's rate on the annual value, at most 35 %" }

def assessment26 : Family := assessmentTax.family

def model : GlobalModel :=
  { modelBase26 with
    families := modelBase26.families ++ [assessment26],
    unsupported := fun args g => modelBase26.unsupported args g ++ assessmentTax.unknown g }

-- Qualified Act806 subset retained with explicit2026unverified provenance.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (MyGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard MyGlobal.model.families.all fun f => (f.name == "5126 Service tax (Act 807)") == (f.id == some MyGlobal.FamilyIds.fam5126ServiceTaxAct807)
#guard model.families.all fun f => (f.name == "5126 Service tax (Act 807)") == (f.id == some MyGlobal.FamilyIds.fam5126ServiceTaxAct807)
#guard MyGlobal.model.families.all fun f => (f.name == "2200 employer social contributions") == (f.id == some MyGlobal.FamilyIds.fam2200EmployerSocialContributions)
#guard model.families.all fun f => (f.name == "2200 employer social contributions") == (f.id == some MyGlobal.FamilyIds.fam2200EmployerSocialContributions)
end MyGlobal.Y2026

namespace MyGlobal
open TaxKernel TaxKernel.Global

/-- Malaysia with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem dated_base : dated.base = model := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard modelledYears dated.forYear == [2025, 2026]

end MyGlobal
