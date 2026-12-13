import TaxKernel.Global2.MultiYear
import SiGlobal.Capital
import TaxKernel.Keys
import TaxKernel.KeyRead
import SiGlobal.FamilyIds

/-!
Slovenia, national ordinary individual share gains, 2025 and 2026.
ZDoh-2 97(1): "seštevka 1% od nabavne vrednosti kapitala in 1% od
vrednosti kapitala ob odsvojitvi" capped by "pozitivne razlike";
97(2)/(4): annual eligible losses limited to positive base and allocated
"upoštevaje sorazmerne deleže" across the positive holding-period bases.
132: "po 25 % stopnji"; completed five years "20%", ten years "15%";
96(1): "po 15 letih imetništva"; 96(3) exempt losses do not reduce base.
97(5): "30 dni pred ali po" equivalent replacement and family/controlled
buyer ("najmanj 25%") loss exclusions are verified eligibility inputs.
Original 2011 UPB7 art97, 2019 ZDoh-2V art13 (2020 onwards), 2022
ZDoh-2Z arts12/25/30 and selected official NPB35/36 for2025/2026.
Original AB/AA, ZZZRO-1 and ZPZR clauses read; 2026 INR income excluded.
Source URLs, hashes, dates, original words and every condition:
cover/SG1/SI_share_accounts_20261127/evidence.json.
Only complete one-owner share accounts, statutory purchase/sale values
before standard costs, no other fiscal costs/credits/loss carryforward.
Legal holding dates, residence/scope, loss eligibility and no special
classification verified externally. Price/cost multiples of100 keep
1% costs integral in existing currency units: precision, not law limit.
Proportional allocation uses exact integer numerator before final model
currency rounding; administrative rounding precision not certified.
-/
namespace SiGlobal.ShareAccounts
open TaxKernel TaxKernel.Global Lean

def facts : List String :=
  ["siShareResidentIndividualVerified", "siShareStatutoryValuesVerified",
   "siShareLegalHoldingPeriodsVerified", "siShareNoSpecialClassificationVerified",
   "siShareLossEligibilityVerified", "siShareCompleteAnnualAccountsVerified",
   "siShareNoCreditOrCarryforwardVerified"]

def verified (j : Json) (key : String) : Bool :=
  match j.getObjVal? key with
  | .ok (.bool true) => true
  | _ => false

def nonnegativeWhole (j : Json) (key : String) (missing : Option Int := some 0) : Option Int :=
  match j.getObjVal? key with
  | .error _ => missing
  | .ok Json.null => missing
  | .ok (.num n) =>
    let denominator : Int := (10 : Int) ^ n.exponent
    if n.mantissa >= 0 && n.mantissa % denominator == 0
    then some (n.mantissa / denominator) else none
  | _ => none

def noRecords (j : Json) : Bool :=
  match j.getObjVal? TaxKernel.K.«incomes».name with
  | .error _ => true
  | .ok Json.null => true
  | .ok (.arr xs) => xs.isEmpty
  | _ => false

def noCapital (g : CanonGlobal) : Bool :=
  let keys := ["capitalGains", "interest", "dividends", "rentalIncome"]
  let clean := fun j => keys.all (fun k => nonnegativeWhole j k == some 0) && noRecords j
  clean g.raw && clean g.household.raw &&
    (TaxKernel.K.«adults».arr g.household.raw).all clean

def disposalOk (d : Disposal) (j : Json) : Bool :=
  d.kind.isShares && d.person == 0 && d.proceeds >= 0 && d.cost >= 0 &&
    d.costs == 0 && d.indexBp == 10000 &&
    ["proceeds", "cost", "heldMonths"].all (fun k => (nonnegativeWhole j k none).isSome) &&
    ["costs", "person", "indexBp"].all (fun k => (nonnegativeWhole j k).isSome) &&
    d.proceeds % 100 == 0 && d.cost % 100 == 0 &&
    d.gain == d.proceeds - d.cost

def profile (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) && g.entity != .company &&
    g.household.adults.length == 1 && !g.disposals.isEmpty &&
    facts.all (verified g.raw) && g.incomes.isEmpty && noCapital g &&
    nonnegativeWhole g.raw "exemptShareBp" == some 0 &&
    (TaxKernel.K.«disposals».arr g.raw).size == g.disposals.length &&
    (g.disposals.zip (TaxKernel.K.«disposals».arr g.raw).toList).all
      (fun (d, j) => disposalOk d j)

def active (d : Disposal) : Bool := d.heldMonths < 180

def positiveBase (d : Disposal) : Int :=
  if active d && d.gain > 0 then
    d.gain - min d.gain ((d.cost + d.proceeds) / 100)
  else 0

def positiveTotal (g : CanonGlobal) : Int := isum (g.disposals.map positiveBase)
def eligibleLosses (g : CanonGlobal) : Int :=
  isum ((g.disposals.filter active).map (fun d => pos (-d.gain)))
def annualBase (g : CanonGlobal) : Int := pos (positiveTotal g - eligibleLosses g)
def weightedBase (g : CanonGlobal) : Int :=
  isum (g.disposals.map (fun d => positiveBase d * SiGlobal.Capital.p6cgSecRate d.heldMonths))
def annualDue (g : CanonGlobal) : Int :=
  if positiveTotal g <= 0 then 0 else
    divR .down (annualBase g * weightedBase g) (positiveTotal g * BP)

def shareCharge (c : Charge) : Bool :=
  c.oecd == .pit && c.level == .central &&
    c.isId SiGlobal.Capital.secGainsId  -- L057 (reviewer D11): by the id its making rule sets (was: its tax and event texts)

def qualified (m : GlobalModel) (args : List String) (g : CanonGlobal) : Bool :=
  if !profile g then false else
  match (m.computeGlobal args g).charges.filter shareCharge with
  | [c] => c.base == isum ((g.disposals.filter SiGlobal.Capital.p6cgSecSel).map (·.gain)) &&
      c.relieved == SiGlobal.Capital.p6cgSecBase g.disposals &&
      c.due == SiGlobal.Capital.p6cgSecTaxD g.disposals && c.credit == 0
  | _ => false

def wrapFamily (m : GlobalModel) (f : Family) : Family :=
  { f with run := fun args g previous =>
      let original := f.run args g previous
      if !qualified m args g then original else
      original.map (fun c => if shareCharge c then
        { c with
          relieved := annualBase g
          gross := annualDue g
          due := annualDue g
          statute := "ZDoh-2 97(1)-(5),96(1)/(3),132(1)/(2); 2025 NPB35,2026 NPB36; original UPB7 art97, ZDoh-2V art13 and ZDoh-2Z arts12/25: capped1%purchase+1%sale standard costs; verified eligible annual losses allocated proportionally among positive25/20/15%holding bases, no exempt losses/credits/carryforward; complete verified ordinary share accounts" }
        else c) }

def diagnostics (m : GlobalModel) (args : List String) (g : CanonGlobal) : List String :=
  if !(g.year == 2025 || g.year == 2026) || !facts.any (verified g.raw) then [] else
  if qualified m args g then
    ["Verified ordinary share accounts: capped statutory standard costs and annual eligible losses allocated proportionally across positive holding-period bases. Other income and charges preserved."]
  else
    ["1100 ordinary share annual adjustment uncomputed: requires complete verified resident accounts, raw statutory values/holding dates/classification and eligible losses without credit/carryforward; one owner, shares only, integral standard costs. Existing treatment retained."]

def wrap (m : GlobalModel) : GlobalModel :=
  if m.year != 2025 && m.year != 2026 then m else
  { m with
    families := m.families.map (fun f =>
      if f.id == some SiGlobal.FamilyIds.fam1100DohodninaOdDobickaIzKapitala then wrapFamily m f else f)
    unsupported := fun args g => m.unsupported args g ++ diagnostics m args g }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }
end SiGlobal.ShareAccounts
