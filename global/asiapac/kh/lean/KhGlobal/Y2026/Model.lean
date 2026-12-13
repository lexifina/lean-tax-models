import KhGlobal.Sub
import KhGlobal.Model
import KhGlobal.Y2026.Capital
import KhGlobal.Y2026.Customs
import TaxKernel.Global2.Basket
import TaxKernel.Keys
import TaxKernel.KeyRead
import KhGlobal.FamilyIds

/-!
# Cambodia: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/kh.json` entry 5 (Prakas 1130 of 31.12.2025, OCR; a reviewer base rules). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/kh_cfg.json`.

| 2025 family | 2026 |
|---|---|
| 1100 capital gains tax (new from 1.1.2026) | 20 % of the gain, Prakas 1130 (B) | `Y2026.Capital` |
| every 2025 family, PIT | unknown |
-/

namespace KhGlobal.Y2026
open TaxKernel TaxKernel.Global


/-- Prakas715 articles3/4/6: signed20October2026, temporary suspension through31December.
An undated chargingservice retains ordinary VAT, with its timing explicitly unverified. -/
def chargingDate26 (d : String) : Bool :=
  d >= "2026-10-20" && d <= "2026-12-31"

def chargingSupplies26 (xs : List Supply) (js : List Lean.Json) (date : String)
    (inputs producer : Bool) : List Supply :=
  xs.zipIdx.map fun (s, i) =>
    let j := js.getD i Lean.Json.null
    let sub := TaxKernel.K.«sub».str j
    let suspended := chargingDate26 (TaxKernel.K.«date».str j date)
    if sub == "evCharging" then
      { s with good := if suspended then .electricity else .transport }
    else if inputs && producer && suspended && sub == "chargingStationConstruction" then
      { s with good := .electricity }
    else s

def chargingVat26 (g : CanonGlobal) : List Charge :=
  let date := (g.str? "date").getD ""
  let basket := (consumptionX g).map fun (s, x) =>
    if KhGlobal.KhSub.ofText x.sub == KhGlobal.KhSub.«evCharging» then
      { s with good := if chargingDate26 x.date.text then .electricity else .transport }
    else s
  let rawCompany := match g.raw.getObjVal? TaxKernel.K.«company».name with
    | .ok j => j
    | _ => Lean.Json.null
  let producer := g.company.flags.contains "evChargingService"
  let salesRaw := (TaxKernel.K.«sales».arr rawCompany).toList
  let inputsRaw := (TaxKernel.K.«inputs».arr rawCompany).toList
  let company : Company :=
    { g.company with
      sales := chargingSupplies26 g.company.sales salesRaw date false producer
      inputs := chargingSupplies26 g.company.inputs inputsRaw date true producer }
  let explicit := (consumptionX g).any (fun (_, x) => KhGlobal.KhSub.ofText x.sub == KhGlobal.KhSub.«evCharging») ||
    salesRaw.any (fun j => TaxKernel.K.«sub».str j == "evCharging") ||
    inputsRaw.any (fun j => TaxKernel.K.«sub».str j == "evCharging") || producer
  let evidence := KhGlobal.Consumption.vatStatute ++
    (if explicit then "; Read actualofficialPrakas715(20October2026) articles3/4/6: EVchargingservices temporaryVATsuspension through31December2026; do notcollectoutputVAT anddo notcreditproducer electricity/chargingstationconstructioninputVAT. Explicitrow.sub=evCharging andcompany.flags=evChargingService identifytheservice; inputs.sub=chargingStationConstruction identifiesdeniedconstructioncredits. Ordinaryelectricitysupplyremainsart63exempt. Earlier/undatedserviceordinaryVATretained; undatedtiming carried forward, 2026 unverified; mixedbusinessinputallocationnotcomputed." else "")
  (if basket.isEmpty then [] else [KhGlobal.Consumption.vat.basketCharge basket evidence]) ++
    (if g.entity == .company && !company.sales.isEmpty then
      [KhGlobal.Consumption.vat.businessCharge company evidence] else [])

def chargingFamily26 : Family :=
  { name := "5111 Value added tax"
    covers := [.vat]
    run := fun _ g _ => chargingVat26 g }

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5123 customs import duty (WTO IDB 2025)" => .replace [KhGlobal.Y2026.customs26]
  | "1200 corporate income tax and withholding" =>
    .same "GDT official lists (research/src/kh/r5: law.html, prakas.html, subdecree.html, read 23.11.2026): the Law on Taxation (NS/RKM/0523/004, 16.5.2023) is the only taxation law liste ...; GDT official lists (research/src/kh/r5: law.html, prakas.html, subdecree.html, read 23.11.2026): the Law on Taxation (NS/RKM/0523/004, 16.5.2023) is the only taxation law liste ... (Reviewer R7; builder B8, B)"
  | "2200 employer social contributions" =>
    .same "PwC Worldwide Tax Summaries cambodia, last reviewed 2 April 2026 (research/src/kh/r14/pwc_*.html), corporate other taxes: NSSF employer occupational risks 0.8 %, healthcare 2.6 % (Sub-Decree 140, employer only), pension 2 % in the first five years of the scheme (to September 2027): the 2025 mode ... (Reviewer R14; builder B13, B)"
  | "4100 recurrent taxes on immovable property" =>
    .same "PwC Worldwide Tax Summaries cambodia, last reviewed 2 April 2026 (research/src/kh/r14/pwc_*.html), corporate other taxes: tax on immovable property 0.1 % a year of the value set by the Immovable Property Assessment Committee less KHR 100 million (exempt below; agricultural land, SEZ property and ... (Reviewer R14; builder B13, B)"
  | "4400 transfer duties on property" =>
    .same "PwC Worldwide Tax Summaries cambodia, last reviewed 2 April 2026 (research/src/kh/r14/pwc_*.html), corporate other taxes: stamp tax 4 % on transfers of land, buildings, vehicles and company shares, base the higher of the MEF Prakas 962 value or the contract value. (Reviewer R14; builder B13, B)"
  | "5111 Value added tax" => .replace [chargingFamily26]
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "Reviewer R5 kh pit (B): GDT official lists (23.11.2026): the salary-tax instruments in force are the Law on Taxation 2023, the Sub-Decree of 11.3.2024 (monthly taxable salary, annual table) and Prakas 575 (19.9.2024); no salary sub-decree or Prakas of 2025-26; bands, annual table, child and spouse reliefs as the 1.x model (no year branch); the Laws on Financial Management 2025-26 not read (builder B5)",
    families := familyYear,
    extra := KhGlobal.Y2026.cgtFamilies26,
    absent := [{ oecd := .wealth, why := "List screen (reviewer R18, on R5 fetches research/src/kh/r5: law.html, subdecree.html, prakas.html, GDT official lists read 23.11.2026): the Law on Taxation (NS/RKM/0523/004, 16.5.2023) is the only t ... (builder B15)" }, { oecd := .estate, why := "List screen (reviewer R18, on R5 fetches research/src/kh/r5: law.html, subdecree.html, prakas.html, GDT official lists read 23.11.2026): the Law on Taxation (NS/RKM/0523/004, 16.5.2023) is the only t ... (builder B15)" }, { oecd := .payroll, why := "PwC Worldwide Tax Summaries cambodia, last reviewed 2 April 2026 (research/src/kh/r14/pwc_*.html), corporate other taxes: besides the tax on salary and tax on fringe benefits (withheld on employee ... (builder B13)" }],
    notes := ["Cambodia 2026: kernel 2.10.0 dated model; family statuses in KhGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => KhGlobal.Y2026.cgtUnsupported26 g ++ KhGlobal.Y2026.customsUnsupported26 g ++ (if g.company.flags.contains "evChargingService" || (consumptionX g).any (fun (_, x) => KhGlobal.KhSub.ofText x.sub == KhGlobal.KhSub.«evCharging») then ["Read Prakas715articles3/4/6: EVchargingVATsuspension20Oct-31Dec2026; nooutputtax/noproducerelectricity+constructioninputcredit. Explicitsub/producerflagsrequired; undatedserviceVAT/timing carried forward, 2026 unverified. Mixed-businessinputallocationnotcomputed."] else []) }

/-- Prakas on capital gains tax of the Ministry of Economy and Finance (31 December 2025; scanned official text of the
General Department of Taxation, read by character recognition, the figures given in digits and in words and checked
on the worked examples of its annex). Art. 5: "អត្រាពន្ធលើចំណេញមូលធន ត្រូវបានកំណត់តាមអត្រា ២០ (ម្ភៃ) ភាគរយនៃចំណេញមូលធន"
(20 % of the capital gain). Art. 3 (4): six classes of capital asset (immovable property, leases, investment assets,
goodwill, intellectual property, foreign currency). Art. 18 (1): leases, investment assets, goodwill, intellectual
property and foreign currency from 1 January 2026; art. 18 (2) and the notice of January 2026: immovable property
from 1 January 2027, so a disposal of land or a building is not charged on this key. Art. 8 (2)-(3): for assets other
than immovable property only actual expenses are deducted, and a loss is neither refunded nor set against the gain on
another asset. The household's `capitalGains` is taken as a net gain on investment assets; a `disposals[]` record of
shares or bonds reaches this charge through the same amount, one event for each disposal. The exemptions of art. 6 concern immovable property and are not needed here. -/
def khCapitalGainsTax (gain : Int) : Int := divR .down (2000 * pos gain) BP

def capitalGainsFamily26 : Family :=
  { name := "1100 Capital gains tax", covers := [.pit],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      (if g.household.capitalGains > 0 then
        [charge .pit "Capital gains tax (20 %)" g.household.capitalGains pos khCapitalGainsTax (event := "household gains")
          (level := .central) (statute := "Prakas on capital gains tax (MEF, 31 December 2025) art. 5 (20 % of the capital gain), art. 3 (4)-(5) (investment assets: shares, bonds, securities; gain = proceeds less allowed expenses), art. 8 (2)-(3) (actual expenses only; a loss is not set against other gains), art. 18 (1) (gains arising from 1 January 2026; immovable property from 1 January 2027)")]
       else []) }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard khCapitalGainsTax 5000000 == 1000000

def model : GlobalModel :=
  { KhGlobal.model.forYear plan with
    families := (KhGlobal.model.forYear plan).families ++ [capitalGainsFamily26] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (KhGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard KhGlobal.model.families.all fun f => (f.name == "1200 corporate income tax and withholding") == (f.id == some KhGlobal.FamilyIds.fam1200CorporateIncomeTaxAndWithholding)
#guard model.families.all fun f => (f.name == "1200 corporate income tax and withholding") == (f.id == some KhGlobal.FamilyIds.fam1200CorporateIncomeTaxAndWithholding)
#guard KhGlobal.model.families.all fun f => (f.name == "2200 employer social contributions") == (f.id == some KhGlobal.FamilyIds.fam2200EmployerSocialContributions)
#guard model.families.all fun f => (f.name == "2200 employer social contributions") == (f.id == some KhGlobal.FamilyIds.fam2200EmployerSocialContributions)
end KhGlobal.Y2026

namespace KhGlobal
open TaxKernel TaxKernel.Global

/-- Cambodia with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end KhGlobal
