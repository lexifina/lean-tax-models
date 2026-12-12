import RsGlobal.Pit
import TaxKernel.Global2.TransferX
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# RS 2025: Wealth family not reached (grade C)

* 4300 Inheritance and gift tax (Zakon o porezima na imovinu (porez na nasleđe i poklon)): tried not read in the P6 pass; would unlock: the act's 2025 classes, allowances and tariff (or a provision showing the tax is not levied)
* 4200 Net wealth tax (none recorded): tried not read in the P6 pass; would unlock: the act's 2025 rates and allowances (or a provision showing no wealth tax is levied)


## 4300 Porez na nasleđe i poklon (pass 6)
Source: Zakon o porezima na imovinu (Sl. glasnik RS 26/2001 ... 94/2024), consolidated text, paragraf.rs, fetched 2026-11-21 (`rs/law/zpi.txt`).
* čl. 19: second order of succession "po stopi od 1,5%"; third and further order or not related "po stopi od 2,5%"
* čl. 21: not paid by "1) naslednik prvog naslednog reda, supružnik i roditelj ostavioca, odnosno poklonoprimac prvog naslednog reda i supružnik poklonodavca"; 5)-5a) foundations and endowments for public-benefit purposes
-/

namespace RsGlobal.Wealth
open TaxKernel TaxKernel.Global

/-- Zakon o porezima na imovinu čl. 19 (second order of succession 1,5 %; third and further, unrelated 2,5 %), čl. 21 tač. 1) and 5)-5a) (first order, spouse, parent and public-benefit foundations exempt) -/
def p6naslClass : Relation → Nat
  | .sibling => 0
  | .nieceNephew => 0
  | .otherRelative => 1
  | .unrelated => 1
  | _ => 1
def p6nasl : InheritanceTax :=
  { name := "Porez na nasleđe i poklon", classOf := p6naslClass,   classes := [{ allowance := 0, sched := Schedule.flat 150 },   { allowance := 0, sched := Schedule.flat 250 }],   exemptRelations := [.spouse, .child, .grandchild, .parent, .charity], lookbackYears := 0 }

-- provenance: property (well-formedness of the parameter record)
theorem p6nasl_valid : TaxKernel.Global.InheritanceTax.wf p6nasl = true := by decide

/-- OfficialFinancepublished PropertyTaxAct consolidation94/2024, effective2025-01-01.
https://www.mfin.gov.rs/upload/media/bxqPJF_675ab24783517.docx
Arts14(6)-(7),15-19,21(1)-(3): companyshares excluded; monetary100000RSD deduction;
explicit successionorder; qualified farmer/sharedhousehold and single-flat initial exemptions.
Later occupation-change reporting and recovery remain outside this initial assessment. -/
def acquisitionOrder25 (g : CanonGlobal) : Int :=
  (g.raw.getObjValAs? Int "statutorySuccessionOrder").toOption.getD 0

/-- The raw company-interest label is paired with an explicit legal-description fact.
The shared AssetKind parser has listedShares/unlistedShares, so it is not changed here. -/
def acquisitionShares25 (g : CanonGlobal) : Bool :=
  (TaxKernel.K.«transfers».arr g.raw).toList.all (fun j => TaxKernel.K.«assetKind».str j == "shares") &&
  boolField ((g.raw.getObjVal? TaxKernel.K.«facts».name).toOption.getD Lean.Json.null) "sharesRepresentCompanyInterestOrSecurity"

def acquisitionScope25 (g : CanonGlobal) : Bool :=
  let order := acquisitionOrder25 g
  (g.year == 2025 || g.year == 2026) && g.transfers.length == 1 && TaxKernel.K.«resident».bool g.raw &&
  TaxKernel.K.«singleTransferFromSamePersonInCalendarYear».bool g.raw && TaxKernel.K.«netAcquisitionEqualsDeclaredValue».bool g.raw &&
  (order == 1 || order == 2 || order == 3) &&
  (transfersX g).all (fun tx => tx.1.prior.isEmpty &&
    (tx.2.assetKind == some .deposits || tx.2.assetKind == some .home ||
     tx.2.assetKind == some .land || tx.2.assetKind == some .listedShares ||
     tx.2.assetKind == some .unlistedShares || acquisitionShares25 g))

def acquisitionCharges25 (g : CanonGlobal) : List Charge :=
  let order := acquisitionOrder25 g
  (transfersX g).map fun (t, x) =>
    let value := pos t.statutoryValue
    let householdRelief := order == 2 && TaxKernel.K.«sharedHouseholdAtLeastOneYear».bool g.raw &&
      ((x.assetKind == some .home && TaxKernel.K.«singleFlatAcquisition».bool g.raw) ||
       (x.assetKind == some .land && TaxKernel.K.«qualifyingFarmerAtAcquisition».bool g.raw &&
        TaxKernel.K.«propertyUsedInAgriculturalActivity».bool g.raw))
    let exempt := order == 1 || (t.kind == .inheritance && t.relation == .parent) ||
      x.assetKind == some .listedShares || x.assetKind == some .unlistedShares || acquisitionShares25 g || householdRelief
    let allowance := if x.assetKind == some .deposits then 100000 else 0
    let due := if exempt then 0 else pos (value - allowance) * (if order == 2 then 15 else 25) / 1000
    let event := if t.kind == .gift then "gift 1" else "inheritance 1"
    charge .estate "Porez na nasleđe i poklon" value id (fun _ => due)
      (event := event)
      (statute := "PropertyTaxActArts14(6)-(7),15-19,21(1)-(3),94/2024effective2025-2026(unchanged):100000RSDmonetarydeduction,sharesexcluded,explicitorder1.5%/2.5%,parentinheritance/qualifiedfarm/one-flat exemptions")

/-- General canonical branch for 4300 Porez na nasleđe i poklon (2025 & 2026; ZPI SG RS 26/2001–94/2024, mfin.gov.rs DOCX):
* čl. 14 st. 6 t. 1: company shares and securities excluded (0).
* čl. 14 st. 6 t. 3 & st. 7: cash (one declared receipt without prior receipts), deposits and taxable used motor vehicles excluded up to 100.000 RSD per calendar
  year from the same person, separately for gifts and inheritances: "новца, права, односно ствари из ст. 2. и 3.";
  "од опорезивања се изузима 100.000 динара". Official Finance Ministry consolidation 94/2024,
  https://www.mfin.gov.rs/upload/media/bxqPJF_675ab24783517.docx (unchanged 2025–2026).
  The transfer's assessed value supplies the art. 16 used-vehicle valuation; aggregation is outside this branch.
* čl. 21 st. 1 t. 1, 5, 5a: spouse, first-order heir (child/grandchild), public-benefit foundation/charity exempt on both;
  parent of the deceased (`kind == .inheritance && relation == .parent`) exempt on inheritance ONLY (a parent receiving a
  gift is in the second succession order -> 1,5 % per čl. 19 st. 1).
* čl. 19 st. 1-2: second order (sibling, niece/nephew, parent receiving gift) 1,5 %; third/further order & unrelated 2,5 %. -/
def generalCharges (g : CanonGlobal) : List Charge :=
  (transfersX g).zipIdx.map fun ((t, x), i) =>
    let val := pos t.statutoryValue
    let isShareOrSec :=
      x.assetKind == some .listedShares || x.assetKind == some .unlistedShares || x.assetKind == some .bonds
    let isExemptRel :=
      [.spouse, .child, .grandchild, .charity].contains t.relation ||
      (t.kind == .inheritance && t.relation == .parent)
    let exempt := isShareOrSec || isExemptRel
    -- ZPI чл. 14 ст. 2 т. 1: "готов новац"; ст. 6 т. 3/ст. 7: "од опорезивања се изузима 100.000 динара".
    -- Cash relief covers one declared receipt with no prior receipts; annual donor aggregation is not represented.
    let singleCash := g.transfers.length == 1 && t.prior.isEmpty &&
      strField ((TaxKernel.K.«transfers».arr g.raw).getD i Lean.Json.null) "assetKind" == "cash"
    let allow : Int := if singleCash || x.assetKind == some .deposits || x.assetKind == some .vehicle then 100000 else 0
    let taxable : Int := if exempt then 0 else pos (val - allow)
    let rateBp : Int :=
      if t.relation == .sibling || t.relation == .nieceNephew || (t.kind == .gift && t.relation == .parent) then 150
      else 250
    let due : Int := if exempt then 0 else divR .down (taxable * rateBp) BP
    let ev := (if t.kind == .gift then "gift " else "inheritance ") ++ toString (i + 1)
    charge .estate "Porez na nasleđe i poklon" val (fun _ => taxable) (fun _ => due)
      (event := ev)
      (statute := "Zakon o porezima na imovinu čl. 14 st. 6 t. 1 & 3 (shares/securities excluded; 100 000 RSD exclusion for single cash receipt without prior receipts, deposits and taxable used motor vehicles), čl. 19 (2nd order 1,5 %, 3rd/unrelated 2,5 %), čl. 21 st. 1 t. 1, 5-5a (1st order, spouse, charity exempt; parent exempt on inheritance only)")

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "4300 Porez na nasleđe i poklon", covers := [.estate],
     run := fun args g prev =>
       if acquisitionScope25 g then acquisitionCharges25 g else generalCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["RS 4300 Porez na nasleđe i poklon: Zakon o porezima na imovinu (SG RS 26/2001–94/2024, mfin.gov.rs DOCX, unchanged 2025–2026) (grade A)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  []
  ++ (if !g.transfers.isEmpty && !acquisitionScope25 g then ["4300 čl. 21 tač. 2)-3) (second-order heir: farm assets or one flat after a year in the same household) and same-year multi-transfer aggregation not applied without explicit facts; cash monetary relief covers one declared receipt without prior receipts; the base is market value less debts (čl. 14: input value stands in); where assetKind is omitted, čl. 14(6) shares/100 000 RSD monetary exclusions cannot be determined"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard p6nasl.tax { kind := .inheritance, value := 100000, relation := .spouse } == 0
#guard p6nasl.tax { kind := .inheritance, value := 1000000, relation := .spouse } == 0
#guard p6nasl.tax { kind := .inheritance, value := 100000, relation := .child } == 0
#guard p6nasl.tax { kind := .inheritance, value := 1000000, relation := .child } == 0
#guard p6nasl.tax { kind := .inheritance, value := 100000, relation := .sibling } == 1500
#guard p6nasl.tax { kind := .inheritance, value := 1000000, relation := .sibling } == 15000
#guard p6nasl.tax { kind := .inheritance, value := 100000, relation := .unrelated } == 2500
#guard p6nasl.tax { kind := .inheritance, value := 1000000, relation := .unrelated } == 25000
-- General canonical branch guards (ZPI arts. 14(6), 19, 21(1)(1))
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (generalCharges { id := "w1", household := { id := "w1" }, transfers := [{ kind := .inheritance, value := 1000000, relation := .parent }] }).map (·.due) == [0]
#guard (generalCharges { id := "w2", household := { id := "w2" }, transfers := [{ kind := .gift, value := 1000000, relation := .parent }] }).map (·.due) == [15000]
#guard (generalCharges { id := "w3", household := { id := "w3" }, transfers := [{ kind := .gift, value := 1000000, relation := .unrelated }], raw := Lean.Json.mkObj [("transfers", Lean.Json.arr #[Lean.Json.mkObj [("kind", "gift"), ("value", 1000000), ("relation", "unrelated"), ("assetKind", "listedShares")]])] }).map (·.due) == [0]
#guard (generalCharges { id := "w4", household := { id := "w4" }, transfers := [{ kind := .gift, value := 500000, relation := .unrelated }], raw := Lean.Json.mkObj [("transfers", Lean.Json.arr #[Lean.Json.mkObj [("kind", "gift"), ("value", 500000), ("relation", "unrelated"), ("assetKind", "deposits")]])] }).map (·.due) == [10000]

end RsGlobal.Wealth
