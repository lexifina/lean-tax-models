import GdGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Grenada 2025: Value Added Tax (5111); excise grade C

Source: Value Added Tax Act, Cap. 333A (Act No. 23 of 2009 amended by Act No. 7 of 2011), laws.gov.gd download fetched
2026-11-21 (`gd/law/vat_cap333a.pdf`). S.R.O. 6, 7 and 12/2023 and 2–3/2024, 25–26/2025 were read for the relevant categories; see owner FIXES.md.
* **s. 8 (3)**: "(a) if the supply or import is zero-rated, zero per cent; (b) if the supply is a supply of hotel or
  holiday accommodation ... ten per cent; (c) ... dive package, ten per cent; ... (e) in any other case, fifteen per cent."
* **Third Schedule (zero rated)**: 1 food "to the extent provided in the Regulations"; 2 water by NAWASA subject to conditions partly illegible in the held revision; 3 "electricity by GRENLEC provided to residential premises for domestic" use; 5 "motor spirit
  (gasoline), diesel, LPG cooking gas, or Kerosene" (conditions).
* **Fourth Schedule (exempt)**: 1 financial services incl. (f) insurance contracts; 4-5 residential property and lets;
  9 education services; 10 medical services; 16 "transportation of passengers within Grenada by taxi, bus or ferry".
* Generic food, beverage, electricity, transport, fuel, accommodation, education, health and financial inputs lack the product, supplier, service, provider or use facts for a computed VAT class. Medicines: no item found: 15 %.
-/

namespace GdGlobal.Consumption
open TaxKernel TaxKernel.Global AmerCommon GdGlobal

def vat : Vat :=
  { name := "Value Added Tax", standard := 1500, reduced := 1000,
    classOf := fun gd => match gd with
      | .insurance => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "VAT Act Cap. 333A s. 8 (3) (e) 15 %, (b) 10 % (hotel accommodation); Third Sched. items 1, 2, 3, 5 (zero); Fourth Sched. items 1, 4, 5, 9, 10, 16 (exempt)"

def vatCoreF : Family := vatFamily "Value Added Tax" vat vatStatute .vat .central

/-- These generic goods lack the facts required to choose their statutory VAT class. -/
def unclassifiedGood (gd : Good) : Bool := gd == .water || gd == .food || gd == .electricity || gd == .nonAlcoholic || gd == .transport || gd == .petrol || gd == .diesel || gd == .gas || gd == .heatingOil || gd == .rent || gd == .hotels || gd == .education || gd == .health || gd == .financial

/-- A raw product name outside the declared input categories has no established VAT class. -/
def unknownGoodName (j : Lean.Json) : Bool :=
  !(Good.all.any (fun gd => gd.name == TaxKernel.K.«good».str j))

def rawUnknownBasket (g : CanonGlobal) : Bool :=
  (TaxKernel.K.«consumption».arr g.raw).toList.any unknownGoodName

def rawUnknownCompany (g : CanonGlobal) : Bool :=
  match g.raw.getObjVal? TaxKernel.K.«company».name with
  | .ok c => (TaxKernel.K.«sales».arr c).toList.any unknownGoodName ||
             (TaxKernel.K.«inputs».arr c).toList.any unknownGoodName
  | .error _ => false

/-- Keep the original positions while excluding raw names that parsed as `other`. -/
def withoutUnknownRaw : List Spend → List Lean.Json → List Spend
  | [], _ => []
  | xs, [] => xs
  | s :: ss, j :: js =>
      if unknownGoodName j then withoutUnknownRaw ss js else s :: withoutUnknownRaw ss js

def vatRun (args : List String) (g : CanonGlobal) (prior : List Charge) : List Charge :=
  let companyUnclassified := g.entity == .company &&
    ((g.company.sales.any (fun s => unclassifiedGood s.good)) || (g.company.inputs.any (fun s => unclassifiedGood s.good)) || rawUnknownCompany g)
  let basketUnclassified := g.entity != .company &&
    ((g.consumption.any (fun s => unclassifiedGood s.good)) || rawUnknownBasket g)
  if companyUnclassified then []
  else if basketUnclassified then
    let known := (withoutUnknownRaw g.consumption (TaxKernel.K.«consumption».arr g.raw).toList).filter (fun s => !(unclassifiedGood s.good))
    if known.isEmpty then [] else vatCoreF.run args { g with consumption := known } prior
  else vatCoreF.run args g prior

def vatF : Family := { vatCoreF with run := vatRun }

def families : List Family := [vatF]

def absent : List Absent :=
  []

def notes : List String := []

def unknownGoodUnsupported (g : CanonGlobal) : List String :=
  when (g.entity != .company && rawUnknownBasket g) "VAT for an unclassified product or service name left uncomputed: exact statutory schedule class and any conditions are not established; VAT on separately identified goods remains computed"
  ++ when (g.entity == .company && rawUnknownCompany g) "company VAT left uncomputed because an unclassified product or service sale or input lacks its statutory VAT class for output VAT and input-credit allocation"

def foodUnsupported (g : CanonGlobal) : List String :=
  when (g.consumption.any fun s => s.good == .food) "generic food item not classified by VAT Regulations Schedule III or exempt Schedule IV; its VAT is left uncomputed; VAT on other identified basket items remains computed"
  ++ when (g.entity == .company && (g.company.sales.any (fun s => s.good == .food) || g.company.inputs.any (fun s => s.good == .food))) "company VAT left uncomputed because a generic food sale or input lacks the statutory item classification needed for output VAT or input-credit allocation"

def electricityUnsupported (g : CanonGlobal) : List String :=
  when (g.consumption.any fun s => s.good == .electricity) "generic electricity VAT left uncomputed: Third Schedule item 3 needs GRENLEC residential domestic supply and first 99 kWh by tax period; S.R.O. 6/2023 reg. 4A otherwise sets 7.5%; supplier, use and period allocation unavailable"
  ++ when (g.entity == .company && (g.company.sales.any (fun s => s.good == .electricity) || g.company.inputs.any (fun s => s.good == .electricity))) "company VAT left uncomputed because generic electricity sale or input lacks the facts for the zero-rate limit and input-credit allocation"

def beverageUnsupported (g : CanonGlobal) : List String :=
  when (g.consumption.any fun s => s.good == .nonAlcoholic) "generic non-alcoholic beverage VAT left uncomputed: S.R.O. 12/2023 reg. 4B and Fifth Schedule classify listed beverages at 20%, 15% or 0%; tariff item, ingredients and infant-use facts unavailable"
  ++ when (g.entity == .company && (g.company.sales.any (fun s => s.good == .nonAlcoholic) || g.company.inputs.any (fun s => s.good == .nonAlcoholic))) "company VAT left uncomputed because a generic non-alcoholic beverage sale or input lacks statutory item classification for output VAT and input-credit allocation"

def transportUnsupported (g : CanonGlobal) : List String :=
  when (g.consumption.any fun s => s.good == .transport) "generic transport VAT left uncomputed: Cap. 333A Fourth Schedule item 16 exempts passenger transport within Grenada by taxi, bus or ferry, including specified charter tours; passenger, route and mode facts unavailable"
  ++ when (g.entity == .company && (g.company.sales.any (fun s => s.good == .transport) || g.company.inputs.any (fun s => s.good == .transport))) "company VAT left uncomputed because a generic transport sale or input lacks the passenger, route and mode facts for output VAT and input-credit allocation"

def fuelUnsupported (g : CanonGlobal) : List String :=
  when (g.consumption.any fun s => s.good == .petrol || s.good == .diesel) "generic petrol or diesel VAT left uncomputed: Cap. 333A Third Schedule item 5 requires the supply to be subject to Petrol Tax Act Cap. 238A; import for local consumption and Petrol Tax status unavailable"
  ++ when (g.entity == .company && (g.company.sales.any (fun s => s.good == .petrol || s.good == .diesel) || g.company.inputs.any (fun s => s.good == .petrol || s.good == .diesel))) "company VAT left uncomputed because a generic petrol or diesel sale or input lacks Petrol Tax status for output VAT and input-credit allocation"

def gasUnsupported (g : CanonGlobal) : List String :=
  when (g.consumption.any fun s => s.good == .gas || s.good == .heatingOil) "generic gas or heating oil VAT left uncomputed: Cap. 333A Third Schedule item 5 conditionally zero-rates LPG cooking gas or kerosene subject to Petrol Tax; exact product and Petrol Tax status unavailable"
  ++ when (g.entity == .company && (g.company.sales.any (fun s => s.good == .gas || s.good == .heatingOil) || g.company.inputs.any (fun s => s.good == .gas || s.good == .heatingOil))) "company VAT left uncomputed because a generic gas or heating oil sale or input lacks product and Petrol Tax status for output VAT and input-credit allocation"

def propertyUnsupported (g : CanonGlobal) : List String :=
  when (g.consumption.any fun s => s.good == .rent) "generic rent VAT left uncomputed: Cap. 333A Fourth Schedule item 5 exempts a right to occupy residential premises; premises and occupancy facts unavailable"
  ++ when (g.consumption.any fun s => s.good == .hotels) "generic hotel VAT left uncomputed: Cap. 333A s. 8(3)(b), Fourth Schedule item 6 and paragraph (2) require stay duration over 45 days, tenancy terms and supplier election to distinguish 10% from exemption"
  ++ when (g.entity == .company && (g.company.sales.any (fun s => s.good == .rent || s.good == .hotels) || g.company.inputs.any (fun s => s.good == .rent || s.good == .hotels))) "company VAT left uncomputed because a generic rent or hotel sale or input lacks premises, stay and election facts for output VAT and input-credit allocation"

def serviceUnsupported (g : CanonGlobal) : List String :=
  when (g.consumption.any fun s => s.good == .education) "generic education VAT left uncomputed: Cap. 333A Fourth Schedule item 9 requires tuition or instruction by a listed institution duly registered by the Minister of Education; service and registration facts unavailable"
  ++ when (g.consumption.any fun s => s.good == .health) "generic health VAT left uncomputed: Cap. 333A Fourth Schedule item 10 requires a listed health service by a regulated institution or a registered or recognised qualified provider; service and provider facts unavailable"
  ++ when (g.entity == .company && (g.company.sales.any (fun s => s.good == .education || s.good == .health) || g.company.inputs.any (fun s => s.good == .education || s.good == .health))) "company VAT left uncomputed because a generic education or health sale or input lacks service and provider qualification facts for output VAT and input-credit allocation"

def financialUnsupported (g : CanonGlobal) : List String :=
  when (g.consumption.any fun s => s.good == .financial) "generic financial VAT left uncomputed: Cap. 333A Fourth Schedule item 1 lists exempt financial services but excludes debt collection, factoring and custody services; service classification unavailable"
  ++ when (g.entity == .company && (g.company.sales.any (fun s => s.good == .financial) || g.company.inputs.any (fun s => s.good == .financial))) "company VAT left uncomputed because a generic financial sale or input lacks the service classification for output VAT and input-credit allocation"

def exciseUnsupported (g : CanonGlobal) : List String :=
  when (g.consumption.any fun s => s.good == .cigarettes || s.good == .tobaccoOther || s.good == .beer || s.good == .wine || s.good == .spirits) "excise charge not computed from retail basket: Excise Tax Act Cap. 94 s. 3 charges importer or manufacturer at entry for home use; entry and exemption facts unavailable"
  ++ when (g.entity == .company && (g.company.sales.any (fun s => s.good == .cigarettes || s.good == .tobaccoOther || s.good == .beer || s.good == .wine || s.good == .spirits) || g.company.inputs.any (fun s => s.good == .cigarettes || s.good == .tobaccoOther || s.good == .beer || s.good == .wine || s.good == .spirits))) "company excise entry for home use not identified; imported or manufactured status and exemptions unavailable under Excise Tax Act Cap. 94 s. 3"

def waterUnsupported (g : CanonGlobal) : List String :=
  when (g.consumption.any fun s => s.good == .water) "generic water VAT left uncomputed: Cap. 333A Third Schedule item 2 requires supply by NAWASA and further use conditions; supplier and use facts unavailable and the held text of those conditions is partly illegible"
  ++ when (g.entity == .company && (g.company.sales.any (fun s => s.good == .water) || g.company.inputs.any (fun s => s.good == .water))) "company VAT left uncomputed because generic water sale or input lacks the supplier and use facts required by Cap. 333A Third Schedule item 2 and for input-credit allocation"

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  unknownGoodUnsupported g ++ foodUnsupported g ++ electricityUnsupported g ++ beverageUnsupported g ++ transportUnsupported g ++ fuelUnsupported g ++ gasUnsupported g ++ propertyUnsupported g ++ serviceUnsupported g ++ financialUnsupported g ++ exciseUnsupported g
  ++ waterUnsupported g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 1150 } == 150

end GdGlobal.Consumption

-- B3 statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/vat_cap333a.txt: "each of which gives rise to a different “tax fraction”. • For a supply that is taxed at the rate specified in clause 8(3)(d), the rate of VAT (R) is 15%, which means that the tax fraction i", quoted): standard rate 15 % on a round base; a supply not listed for another rate (`.other`) of net 1,000,000 bears 150,000, and a tax-inclusive price of 1,150,000 holds 150,000
#guard GdGlobal.Consumption.vat.outputTax [{ good := .other, net := 1000000 }] == 150000
#guard GdGlobal.Consumption.vat.embedded { good := .other, amount := 1150000 } == 150000
-- B3 statute tests: end
