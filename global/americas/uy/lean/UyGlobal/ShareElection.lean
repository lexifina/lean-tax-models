import TaxKernel.Global2.MultiYear
import UyGlobal.Capital
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
Uruguay, national IRPF, foreign direct-share capital income, 2026.
Ley20.446 arts651/653 (effective1January2026), T.O.2023 T7 arts6/32/37;
original Decree95/2026 arts18/20 and current Decree237/2026 arts6/7.
"El contribuyente podrá optar ... al precio de venta el 20 % (veinte
por ciento). La referida opción será de carácter anual"; "Restantes
Rentas. 12%". Fiscal basis and receipt, ordinary resident status outside
all exemptions/special regimes, annual election and DGI communication,
complete capital accounts/no loss or credit claims are verified inputs.
No historical-cost or acquisition-year proxy. Final fiscal gain supplied;
FX, weighted average and applicable2025quotation-reset basis verified
externally. Only one positive unlisted sale/person0/oneadult, no other
capital records/scalars. Elected20%price basis must be integral in the
existing currency units; ordinary gain must be a positive whole amount.
2025 dispatch remains unchanged: the new foreign capital-gain source and
annual foreign election are2026provisions; no complete2025source claim.
URLs, original words, hashes, versions and conditions:
cover/SG1/UY_share_election_20261127/evidence.json.
-/
namespace UyGlobal.ShareElection
open TaxKernel TaxKernel.Global Lean

def facts : List String :=
  ["uyShareResidentIndividualVerified", "uyShareForeignCapitalScopeVerified",
   "uyShareNonBusinessCapitalVerified", "uyShareNoApplicableExemptionVerified",
   "uySharePaymentReceivedVerified", "uyShareFiscalGainVerified",
   "uyShareAnnualElectionVerified", "uyShareNoLossCreditClaimVerified",
   "uyShareCompleteCapitalAccountsVerified"]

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

def noRecords (j : Json) : Bool :=
  match j.getObjVal? TaxKernel.K.«incomes».name with
  | .error _ => true
  | .ok Json.null => true
  | .ok (.arr xs) => xs.isEmpty
  | _ => false

def noCapitalScalars (g : CanonGlobal) : Bool :=
  let keys := ["capitalGains", "interest", "dividends", "rentalIncome"]
  let clean := fun j => keys.all (fun k => nonnegativeWhole j k == some 0)
  clean g.raw && clean g.household.raw &&
    (TaxKernel.K.«adults».arr g.household.raw).all clean

def priceOption (g : CanonGlobal) : Bool :=
  resolved g.raw "uySharePriceElection" == some true

def gain (g : CanonGlobal) : Int :=
  let amount := (nonnegativeWhole g.raw "uyShareFinalFiscalGain" none).getD (-1)
  if g.year != 2026 || g.entity == .company ||
      g.household.adults.length != 1 || amount <= 0 ||
      !facts.all (fun k => resolved g.raw k == some true) ||
      !(resolved g.raw "uySharePriceElection").isSome ||
      !g.incomes.isEmpty || !noRecords g.raw || !noRecords g.household.raw ||
      !noCapitalScalars g || nonnegativeWhole g.raw "exemptShareBp" != some 0 then 0 else
  match g.disposals with
  | [d] =>
    let raw := ((TaxKernel.K.«disposals».arr g.raw)[0]?).getD Json.null
    if d.kind == .unlistedShares && !d.listed && d.person == 0 &&
        ["proceeds", "cost", "costs", "person", "indexBp"].all
          (fun k => (nonnegativeWhole raw k).isSome) &&
        d.proceeds > 0 && d.cost >= 0 && d.costs == 0 && d.indexBp == 10000 &&
        (!priceOption g || d.proceeds % 5 == 0) && d.gain == amount
    then amount else 0
  | _ => 0

def price (g : CanonGlobal) : Int := ((g.disposals.head?).map (·.proceeds)).getD 0
def taxBase (g : CanonGlobal) : Int :=
  if priceOption g then divR .down (2000 * price g) BP else gain g
def due (g : CanonGlobal) : Int := divR .down (1200 * taxBase g) BP

def disposalCharge (c : Charge) : Bool :=
  c.oecd == .pit && c.level == .central && c.disposal == some 0 &&
    c.isId UyGlobal.ChargeIds.IrpfIncrementosPatrimoniales12
def qualified (m : GlobalModel) (args : List String) (g : CanonGlobal) : Bool :=
  if gain g <= 0 then false else
  match g.disposals, (m.computeGlobal args g).charges.filter disposalCharge with
  | [d], [c] => c.base == price g && c.relieved == UyGlobal.Capital.gainOf d && c.credit == 0
  | _, _ => false

def wrapFamily (m : GlobalModel) (f : Family) : Family :=
  { f with run := fun args g previous =>
      let original := f.run args g previous
      if !qualified m args g then original else
      original.map (fun c => if disposalCharge c then
        { c with
          tax := (if priceOption g then "IRPF Categoría I: opción anual 20 % del precio (12 %)" else c.tax)
          relieved := taxBase g
          gross := due g
          due := due g
          statute := "T.O.2023 T7 arts6/32/37; Ley20.446 arts651/653,2026; Decree95/2026 arts18/20: opcion anual20%precio o ganancia fiscal final verificada, Restantes Rentas12%; Decree237/2026 arts6/7: base fiscal y perdidas extranjeras; este caso sin compensacion ni credito, residencia/scope/recepcion/eleccion anual verificados" }
        else c) }

def diagnostics (m : GlobalModel) (args : List String) (g : CanonGlobal) : List String :=
  if g.year != 2026 || !facts.any (fun k => resolved g.raw k == some true) then [] else
  if qualified m args g then
    ["Verified foreign share capital income: ordinary IRPF12% on final fiscal gain, or20%price fiscal basis with the verified annual election. Other income, charges and resources preserved."]
  else
    ["1100 foreign share election adjustment uncomputed: requires verified ordinary resident status, foreign non-business scope, receipt, fiscal basis, annual choice and complete accounts without loss/credit claims; one positive unlisted sale, with integral price-option basis. Existing treatment retained."]
def wrap (m : GlobalModel) : GlobalModel :=
  if m.year != 2026 then m else
  { m with
    families := m.families.map (fun f => if f.covers.contains .pit then wrapFamily m f else f)
    unsupported := fun args g => m.unsupported args g ++ diagnostics m args g }
def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }
-- O6C pins (13 Dec 2026). T.O. 2023 Título 7 art. 37 lit. B «Restantes Rentas 12%»; Decreto 95/2026 art. 18: annual
-- option of a fiscal base of 20 % of the price.
-- provenance: statute (price 1 234 565: 20 % = 246 913; 12 % = 29 629.56 -> 29 629)
#guard due { id := "s", household := { id := "s", year := 2026 }, raw := Json.mkObj [("uySharePriceElection", Json.bool true)], disposals := [{ kind := .unlistedShares, proceeds := 1234565, cost := 0 }] } == 29629

end UyGlobal.ShareElection
