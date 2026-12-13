import AdGlobal.PropertyGains
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! Resident equity and regulated collective-investment units, national Andorra 2025/2026.
IRPF 4, 5(k), 9, 24-26, 32, 37 and 43. The substantial-holding exemption
starts at exactly ten years. A current stake above 25% establishes that the
small-stake exemption is unavailable; a smaller current stake alone does not
establish the required twelve-month aggregate ownership history.
The government 2025 IRPF guide p60 states these ownership conditions for regulated
collective-investment participation/redemption too; current article 5(k) is unchanged
for 2026. Property-related entities/rights take precedence in the declared class.
Basis and eligible incidental costs are supplied for the legally selected lot.
Original nominal resources remain intact. Sources and full input contract:
owners/AD/SECURITIES_REVIEW.md and SHARE_LOSSES_REVIEW.md. -/
namespace AdGlobal.SecuritiesGains
open Lean TaxKernel TaxKernel.Global

def supportedClass (j : Json) : Bool :=
  match j.getObjVal? TaxKernel.K.«adShareGainClass».name with
  | .error _ => true
  | .ok (.str s) => s == "ordinaryEquity" || s == "regulatedFund"
  | _ => false

def historyPresent (j : Json) : Bool :=
  match j.getObjVal? TaxKernel.K.«adShareMaxRelatedStakeBp».name with
  | .error _ => false
  | _ => true

def ownershipValid (x : Disposal) (j : Json) : Bool :=
  PropertyGains.optionalWhole j "stakeBp" && 0 <= x.stakeBp && x.stakeBp <= 10000 &&
  (!historyPresent j ||
    (AdTax.relativeWhole j "adShareMaxRelatedStakeBp" true &&
     x.stakeBp <= TaxKernel.K.«adShareMaxRelatedStakeBp».int j &&
     TaxKernel.K.«adShareMaxRelatedStakeBp».int j <= 10000))

def longHolding (g : CanonGlobal) (j : Json) : Bool :=
  let a := (PropertyGains.dateOf (TaxKernel.K.«acquired».str j)).getD default
  let d := (PropertyGains.saleDate g j).getD default
  !PropertyGains.beforeYears a d 10

def exempt (g : CanonGlobal) (j : Json) : Bool :=
  longHolding g j || (historyPresent j && TaxKernel.K.«adShareMaxRelatedStakeBp».int j <= 2500)

/-- Article 26(3): the ordinary declared price is the market-value input unless
a different actual market value is stated; the statutory floor cannot lower it. -/
def gain (x : Disposal) (j : Json) : Int :=
  max x.proceeds (TaxKernel.K.«marketValue».int j x.proceeds) - x.cost - x.costs

def basisKnown (g : CanonGlobal) (c : HouseholdLine) (x : Disposal) (j : Json) : Bool :=
  x.kind.isShares && supportedClass j && PropertyGains.nativeFactsKnown j &&
  PropertyGains.datesKnown g j && FamilyReceipts.personKnown c j &&
  SavingsRecords.resident c j &&
  SavingsRecords.optionalBool ((TaxKernel.K.«adults».arr c.raw).getD x.person Json.null) "taxResident" &&
  ["foreign", "mainHome"].all (SavingsRecords.optionalBool j) && !x.mainHome &&
  AdTax.relativeWhole j "proceeds" true && AdTax.relativeWhole j "cost" true &&
  ["costs", "marketValue", "indexBp"].all (PropertyGains.optionalWhole j) &&
  x.indexBp == 10000 && ownershipValid x j

/-- IRPF24(4)(e)-(g): a declared qualifying reacquisition defers the loss.
The ordinary disposal contract has no such transaction in the completed applicable
window; unresolved history must be stated. This field is an exception, not a
positive confirmation required for the general32(1) current-loss rule.
Later release and inter-period balances are not computed here. -/
def currentLoss (j : Json) (amount : Int) : Option Int :=
  match j.getObjVal? TaxKernel.K.«adShareLossTiming».name with
  | .error _ => some amount
  | .ok (.str s) =>
    if s == "ordinary" then some amount else if s == "deferred" then some 0 else none
  | _ => none

/-- None means unresolved scope, not a legally determined exemption. Article5(k)
exempt losses never offset other savings. Nonexempt current losses stay with their
actual owner, subject to article24(4) and the ordinary documented-sale contract. -/
def taxable (g : CanonGlobal) (c : HouseholdLine) (x : Disposal) (j : Json) : Option Int :=
  if !basisKnown g c x j then none else
  if exempt g j then some 0 else
  let amount := gain x j
  if amount == 0 then some 0 else
  if x.stakeBp > 2500 || (historyPresent j && TaxKernel.K.«adShareMaxRelatedStakeBp».int j > 2500)
  then (if amount < 0 then currentLoss j amount else some amount) else none

/-- Debt securities (3 Dec 2026). Llei 5/2014 de l'impost sobre la renda de les persones físiques art. 22 (2)
(consolidated text of the Portal Jurídic d'Andorra): income from capital includes «les rendes que deriven de la
transmissió, el reemborsament, l'amortització, el bescanvi o la conversió de qualsevol classe d'actius
representatius de la captació i la utilització de capitals aliens»; art. 32 (1): it enters the savings base with
the other income from movable capital and the gains; art. 37: that base is reduced by 3.000 euros; art. 43: 10 per
cent. A `bonds` disposal therefore adds its result (proceeds less cost and costs) to its owner's savings base;
no holding threshold applies to it. -/
def debtIncome (x : Disposal) : Int := x.proceeds - x.cost - x.costs

def route (m : GlobalModel) (g : CanonGlobal) : HouseholdLine :=
  let c := m.route g
  if !SavingsRecords.current g || g.entity == .company || !(g.disposals.any (fun x => x.kind.isShares || x.kind == .bonds))
  then c else
  let projected := c.adults.zipIdx.map fun (_,i) =>
    let before := intField ((TaxKernel.K.«_adSavingsByAdult».arr c.raw).getD i Json.null) "amount"
    let extra := isum ((PropertyGains.items g).map fun (x,j) =>
      if x.person == i then (if x.kind == .bonds then debtIncome x else (taxable g c x j).getD 0) else 0)
    Json.mkObj [("amount", toJson (before + extra))]
  { c with raw := c.raw.setObjVal! TaxKernel.K.«_adSavingsByAdult».name (Json.arr projected.toArray) }

def replaces (g : CanonGlobal) (s : String) : Bool :=
  g.disposals.zipIdx.any fun (x,i) => (x.kind.isShares || x.kind == .bonds) &&
    s == s!"1100 IRPF disposal {i+1}: this asset class is not computed"

def notes (m : GlobalModel) (g : CanonGlobal) : List String :=
  let c := m.route g
  (PropertyGains.items g).zipIdx.flatMap fun ((x,j),i) =>
    if !x.kind.isShares then [] else
    match taxable g c x j with
    | none => [s!"1100 IRPF equity disposal {i+1}: class, ownership history, lot basis/valuation, recipient/residence, dates or loss timing unresolved; not computed. Unresolved regulated-fund facts, AD property-related entities/rights, business and special transfers need separate treatment"]
    | some _ =>
      let kind := if TaxKernel.K.«adShareGainClass».str j == "regulatedFund" then "regulated collective-investment" else "ordinary equity"
      [if exempt g j then s!"IRPF equity disposal {i+1}: article 5(k) exempts the {kind} gain/loss; original nominal resources retained"
       else s!"IRPF equity disposal {i+1}: articles 25-26 use declared statutory lot basis and eligible incidental costs; original nominal resources retained"] ++
      (if gain x j < 0 && !exempt g j then
        [if TaxKernel.K.«adShareLossTiming».str j == "deferred" then
          s!"IRPF equity disposal {i+1}: article24(4) qualifying reacquisition defers this loss; no current offset; later recognition is not computed"
         else s!"IRPF equity disposal {i+1}: article32(1) current loss offsets only this owner's savings income; ordinary documented-sale facts include no article24(4) exception; inter-period balances are not computed"]
       else []) ++
      [s!"IRPF equity disposal {i+1}: foreign-tax credits and payment settlement are not computed"]

def model (m : GlobalModel) : GlobalModel :=
  { m with route := route m, unsupported := fun args g =>
      if !SavingsRecords.current g || g.entity == .company then m.unsupported args g else
      ((m.unsupported args g).filter fun s => !replaces g s) ++ notes m g }

def dated (d : DatedModel) : DatedModel :=
  { base := model d.base, years := d.years.map model }
/-! O6C exact-value checks (national Andorra IRPF art. 5(k), 2026; Llei 5/2014 text per owners/AD/SECURITIES_REVIEW.md).
Gain = 53719 - 21347 = 32372 (art. 25-26). `some 0` = exempt, `none` = facts unresolved (not computed). -/
def o6cJ (s : String) : Json := (Json.parse s).toOption.getD Json.null
def o6cG (s : String) : CanonGlobal := match (parseGlobal (o6cJ s)).toOption with | some g => g | none => default
def o6cT (d : String) : List (Option Int) :=
  let g := o6cG ("{\"schema\":\"global/2.0\",\"year\":2026,\"id\":\"p\",\"household\":{\"adults\":[{\"wages\":40000}]},\"disposals\":[" ++ d ++ "]}")
  let c := AdGlobal.Y2026.model.route g
  (PropertyGains.items g).map fun (x,j) => taxable g c x j
-- provenance: statute (IRPF 5(k) «com a mínim, durant els deu anys anteriors a la transmissió»: 2016-03-15 to 2026-03-15 is ten years, exempt; one day less is not, and with no stake history the case is unresolved)
#guard o6cT "{\"kind\":\"listedShares\",\"proceeds\":53719,\"cost\":21347,\"acquired\":\"2016-03-15\",\"date\":\"2026-03-15\"}" == [some 0]
#guard o6cT "{\"kind\":\"listedShares\",\"proceeds\":53719,\"cost\":21347,\"acquired\":\"2016-03-15\",\"date\":\"2026-03-14\"}" == [none]
-- provenance: statute (IRPF 5(k) «no hagi tingut una participació superior al 25 %»: max related stake 2500 bp exempt; 2501 bp taxable 32372, also when the current stake is 2400 bp; a current stake 2501 bp alone proves the exemption unavailable)
#guard o6cT "{\"kind\":\"listedShares\",\"proceeds\":53719,\"cost\":21347,\"stakeBp\":2500,\"acquired\":\"2020-03-15\",\"date\":\"2026-03-14\",\"adShareMaxRelatedStakeBp\":2500}" == [some 0]
#guard o6cT "{\"kind\":\"listedShares\",\"proceeds\":53719,\"cost\":21347,\"stakeBp\":2501,\"acquired\":\"2020-03-15\",\"date\":\"2026-03-14\",\"adShareMaxRelatedStakeBp\":2501}" == [some 32372]
#guard o6cT "{\"kind\":\"listedShares\",\"proceeds\":53719,\"cost\":21347,\"stakeBp\":2400,\"acquired\":\"2020-03-15\",\"date\":\"2026-03-14\",\"adShareMaxRelatedStakeBp\":2501}" == [some 32372]
#guard o6cT "{\"kind\":\"listedShares\",\"proceeds\":53719,\"cost\":21347,\"stakeBp\":2501,\"acquired\":\"2020-03-15\",\"date\":\"2026-03-14\"}" == [some 32372]
-- provenance: property (a stake is at most 100 % = 10000 bp: 10000 computed 32372, 10001 rejected; same for the related-stake maximum)
#guard o6cT "{\"kind\":\"listedShares\",\"proceeds\":53719,\"cost\":21347,\"stakeBp\":10000,\"acquired\":\"2020-03-15\",\"date\":\"2026-03-14\"}" == [some 32372]
#guard o6cT "{\"kind\":\"listedShares\",\"proceeds\":53719,\"cost\":21347,\"stakeBp\":10001,\"acquired\":\"2020-03-15\",\"date\":\"2026-03-14\"}" == [none]
#guard o6cT "{\"kind\":\"listedShares\",\"proceeds\":53719,\"cost\":21347,\"stakeBp\":10000,\"acquired\":\"2020-03-15\",\"date\":\"2026-03-14\",\"adShareMaxRelatedStakeBp\":10000}" == [some 32372]
#guard o6cT "{\"kind\":\"listedShares\",\"proceeds\":53719,\"cost\":21347,\"stakeBp\":10000,\"acquired\":\"2020-03-15\",\"date\":\"2026-03-14\",\"adShareMaxRelatedStakeBp\":10001}" == [none]
-- provenance: property (the equity path takes only indexBp 10000 (= coefficient 1.0): computed 32372; any other index is left not computed)
#guard o6cT "{\"kind\":\"listedShares\",\"proceeds\":53719,\"cost\":21347,\"stakeBp\":3000,\"indexBp\":10000,\"acquired\":\"2020-03-15\",\"date\":\"2026-03-14\"}" == [some 32372]
#guard o6cT "{\"kind\":\"listedShares\",\"proceeds\":53719,\"cost\":21347,\"stakeBp\":3000,\"indexBp\":10001,\"acquired\":\"2020-03-15\",\"date\":\"2026-03-14\"}" == [none]
end AdGlobal.SecuritiesGains
