import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
Costa Rica,national personal capital income,2025/2026. Ley7092art31ter:
"La tarifa aplicable ... a la de las ganancias de capital será del quince
por ciento (15%)"; "los bienes y los derechos adquiridos con anterioridad
a la vigencia del presente capítulo, el contribuyente en la primer venta
podrá optar ... aplicando al precio de enajenación ... dos coma veinticinco
por ciento (2,25%)". Official SINALEVI versions79–82 covering2025 actually
retrieved/read; first2operativeparagraphs identical to already read current83.
No indexed amount or acquisition-year proxy. Full URL/version/hash/year/
conditions: cover/SG1/CR_share_election_20261127/evidence.json.
Only verified resident individual, actual domestic non-business otherwise
 taxable direct-share capital income, final fiscal gain supplied, separately
resolved pre-chapter/first-sale/election facts. Price option only when all
three true; years/holding/lower arithmetic amount do not establish them.
Final fiscal basis verified under30/30bis, not computed as historicalcost.
One positive unlisted/person0 sale, oneadult, no additional records or
loss/credit/exemption claims. Existing lossnetting/royalty/services/business/
foreign-MNE/other family routes preserved. Only actual disposal charge
changes; income/resources/othercharges preserved.
-/
namespace CrGlobal.ShareElection
open TaxKernel TaxKernel.Global Lean

def facts : List String :=
  ["crShareResidentIndividualVerified", "crShareDomesticSourceVerified",
   "crShareNonBusinessCapitalVerified", "crShareNoApplicableExemptionVerified",
   "crShareFinalFiscalGainVerified", "crShareNoLossCreditClaimVerified",
   "crShareCompleteCapitalAccountsVerified"]

def nonnegativeWhole (j : Json) (key : String) (missing : Option Int := some 0) : Option Int :=
  match j.getObjVal? key with
  | .error _ => missing
  | .ok Json.null => missing
  | .ok (.num n) =>
    let denominator : Int := (10 : Int) ^ n.exponent
    if n.mantissa >= 0 && n.mantissa % denominator == 0
    then some (n.mantissa / denominator) else none
  | _ => none

def resolved (j : Json) (key : String) : Option Bool :=
  match j.getObjVal? key with
  | .ok (.bool b) => some b
  | _ => none

def noAdditionalIncomeRecords (g : CanonGlobal) : Bool :=
  match g.raw.getObjVal? TaxKernel.K.«incomes».name with
  | .error _ => true
  | .ok Json.null => true
  | .ok (.arr xs) => xs.isEmpty
  | _ => false

def gain (g : CanonGlobal) : Int :=
  let amount := (nonnegativeWhole g.raw "crShareFinalFiscalGain" none).getD (-1)
  if ![2025, 2026].contains g.year || g.entity == .company ||
      g.household.adults.length != 1 || amount <= 0 ||
      !facts.all (fun k => boolField g.raw k false) ||
      !["crShareBeforeCapitalChapter", "crShareFirstCapitalSale", "crShareTurnoverElection"].all
        (fun k => (resolved g.raw k).isSome) ||
      !g.incomes.isEmpty || !noAdditionalIncomeRecords g ||
      nonnegativeWhole g.raw "exemptShareBp" != some 0 then 0 else
  match g.disposals with
  | [d] =>
    let raw := ((TaxKernel.K.«disposals».arr g.raw)[0]?).getD Json.null
    if d.kind == .unlistedShares && !d.listed && d.person == 0 &&
        ["proceeds", "cost", "costs", "person", "indexBp"].all
          (fun k => (nonnegativeWhole raw k).isSome) &&
        d.proceeds > 0 && d.cost >= 0 && d.costs == 0 && d.indexBp == 10000 &&
        d.gain == amount then amount else 0
  | _ => 0

def priceOption (g : CanonGlobal) : Bool :=
  ["crShareBeforeCapitalChapter", "crShareFirstCapitalSale", "crShareTurnoverElection"].all
    (fun k => resolved g.raw k == some true)
def price (g : CanonGlobal) : Int := ((g.disposals.head?).map (·.proceeds)).getD 0
def taxBase (g : CanonGlobal) : Int := if priceOption g then price g else gain g
def due (g : CanonGlobal) : Int :=
  divR .down ((if priceOption g then 225 else 1500) * taxBase g) BP

def disposalCharge (c : Charge) : Bool :=
  c.oecd == .pit && c.level == .central && c.event == "disposal 1"
def qualified (m : GlobalModel) (args : List String) (g : CanonGlobal) : Bool :=
  if gain g <= 0 then false else
  match (m.computeGlobal args g).charges.filter disposalCharge with
  | [c] => c.base == price g && c.relieved == gain g && c.credit == 0
  | _ => false

def wrapFamily (m : GlobalModel) (f : Family) : Family :=
  { f with run := fun args g previous =>
      let original := f.run args g previous
      if !qualified m args g then original else
      original.map (fun c => if disposalCharge c then
        { c with
          tax := (if priceOption g then "Impuesto sobre ganancias de capital (opcion 2,25 % sobre precio)" else c.tax)
          relieved := taxBase g
          gross := due g
          due := due g
          statute := "Ley7092 art31ter: quince por ciento (15%) sobre ganancia; precio de enajenacion al dos coma veinticinco por ciento (2,25%) solo con bienes/derechos anteriores al capitulo, primer venta y opcion del contribuyente; hechos separados verificados, ganancia fiscal final suministrada; SINALEVI79-83,2025/2026" }
        else c) }

def diagnostics (m : GlobalModel) (args : List String) (g : CanonGlobal) : List String :=
  if ![2025, 2026].contains g.year || !facts.any (fun k => boolField g.raw k false) then [] else
  if qualified m args g then
    ["Verified individual share capital income: Ley7092art31ter applies15% to final fiscal gain, or elected2.25% price option only with separately verified pre-chapter and first-sale facts. Acquisitionyear and lower arithmetic amount do not determine election. Only actual compatible disposal charge changes; othercharges/resources remain."]
  else
    ["1100 uncomputed: share capital election requires verified resident-individual/domestic-source/non-business/no-exemption/final-fiscal-gain/no-loss-credit facts, separately resolved pre-chapter/first-sale/election booleans and one matching positive unlisted sale/person0/oneadult. Loss, mixed, indexed, valuation-adjusted, business and other-owner cases need separate treatment."]
def wrap (m : GlobalModel) : GlobalModel :=
  if !(m.year == "2025" || m.year == "2026") then m else
  { m with
    families := m.families.map (fun f => if f.covers.contains .pit then wrapFamily m f else f)
    unsupported := fun args g => m.unsupported args g ++ diagnostics m args g }
def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }
end CrGlobal.ShareElection
