import ZaGlobal.ChargeIds
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
/-!
# Resident recipients of dividends (both 2025 and 2026 keys)
ITA58of1962 ss.10B(2)-(6A),64D,64E,64EA,64F. Official SARS IN93 Issue3
(17May2021), Appendix: 10B(3)(b)(ii)(aa) "the ratio of the number25 to the
number45"; Comprehensive Guide to Dividends Tax Issue5 (2025) confirms this
ratio and reproduces ss.64D-64F. URLs, version dates and hashes in XK1/sources.
64E(1): "a tax, to be known as the dividends tax ... at the rate of20per cent";
64EA(a): liability "the beneficial owner of a dividend" (cash distributions).
64D: foreign-company dividends enter dividends tax only for listed cash shares
in the Republic. Unlisted foreign dividends instead enter normal tax on the
non-exempt 20/45 part (10B(3)), not on a 20% final-tax basis.
Resident trusts are not generally exempt under64F; dividendsTaxExempt certifies
a statutory exemption (including approved s.30 public-benefit status).
foreignDividends is the foreign portion already included in household.dividends.
Detailed foreign incomes require explicit stakeBp/votingRightsBp/equityShare for
the participation exemption (10B(2)(a)); missing facts do not establish it. They carry
listedInSouthAfrica/inSpecie (10B(2)(d)), foreignDividendFullyExempt (other10B(2)
conditions), deductibleAtSource (proviso), foreignDividendParticipationExcluded
(10B(4): the participation exemption fails, but partial10B(3) may remain), and foreignDividendOrdinaryIncome
(10B(5),(6),(6A), no partial exemption). These are input facts, not assumptions
about a paying company. The ordinary-income amount is routed to selfEmployment
only as the 1.x model's normal-income base; it does not create salary charges.
-/
namespace ZaGlobal.DividendRecipients
open TaxKernel TaxKernel.Global Lean

def rawIncome (g : CanonGlobal) (i : Nat) : Json := (TaxKernel.K.«incomes».arr g.raw).getD i Json.null
def partialTaxable (amount : Int) : Int := divR .halfUp (pos amount * 20) 45

def foreignTaxable (x : Income) (r : Json) : Int :=
  let equity := TaxKernel.K.«equityShare».bool r
  let participation := TaxKernel.K.«stakeBp».int r ≥ 1000 && TaxKernel.K.«votingRightsBp».int r ≥ 1000
  let listedCash := TaxKernel.K.«listedInSouthAfrica».bool r && !TaxKernel.K.«inSpecie».bool r
  let fullExempt := TaxKernel.K.«foreignDividendFullyExempt».bool r || TaxKernel.K.«exempt».bool r
    || (equity && participation && !TaxKernel.K.«deductibleAtSource».bool r
      && !TaxKernel.K.«foreignDividendParticipationExcluded».bool r) || listedCash
  if TaxKernel.K.«foreignDividendOrdinaryIncome».bool r then pos x.amount else if fullExempt then 0 else partialTaxable x.amount

def resident (g : CanonGlobal) : Bool :=
  !(g.household.raw.getObjValD TaxKernel.K.«taxResident».name == Json.bool false)
    && !(g.household.raw.getObjValD TaxKernel.K.«resident».name == Json.bool false)

def route (m : GlobalModel) (g : CanonGlobal) : HouseholdLine :=
  let c := m.route g
  if g.companyOnly || !resident g then c else
  let aggregate := min (pos c.dividends) (pos (TaxKernel.K.«foreignDividends».int c.raw))
  let additions := (g.incomes.zipIdx.filter fun (x, _) => x.kind == .dividend && x.foreign).map
    fun (x, i) => (x.person, foreignTaxable x (rawIncome g i))
  if aggregate == 0 && additions.isEmpty then c else
  let additions := if aggregate > 0 then (0, partialTaxable aggregate) :: additions else additions
  let adults := c.adults.zipIdx.map fun (a, i) =>
    { a with selfEmployment := a.selfEmployment + (additions.filter (fun x => x.1 == i)).foldl (fun s x => s + x.2) 0 }
  let ra := TaxKernel.K.«adults».arr c.raw
  let rawAdults := ra.mapIdx fun i a =>
    a.setObjVal! TaxKernel.K.«selfEmployment».name (toJson (((adults[i]?).map (·.selfEmployment)).getD 0))
  { c with adults, dividends := c.dividends - aggregate,
           raw := (c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr rawAdults)).setObjVal! TaxKernel.K.«dividends».name (toJson (c.dividends - aggregate)) }

def trustTax : Family :=
  { name := "1100 Dividends tax on resident trusts", covers := [],
    run := fun _ g _ =>
      let j := g.raw.getObjValD TaxKernel.K.«company».name
      let trust := TaxKernel.K.«entityKind».str g.raw == "trust"
      let exempt := TaxKernel.K.«dividendsTaxExempt».bool j
      let dom := pos (g.company.dividendsReceived - pos (TaxKernel.K.«foreignDividendsReceived».int j))
      if !trust || exempt || dom == 0 || j.getObjValD TaxKernel.K.«resident».name == Json.bool false
        || j.getObjValD TaxKernel.K.«taxResident».name == Json.bool false then [] else
      [flatCharge .pit "Dividends tax (resident trust beneficial owner)" (divR .down (dom * 20) 100)
        (base := dom) (statute := "Income Tax Act58of1962 ss.64D,64E(1),64EA(a),64F (20%; cash dividend; no statutory exemption)") (chargeId := some ZaGlobal.ChargeIds.DivTrust)] }

def listedForeignTax : Family :=
  { name := "1100 Dividends tax on foreign listed cash distributions", covers := [],
    run := fun _ g _ => if g.companyOnly then [] else
      (g.incomes.zipIdx.filter fun (x, i) => x.kind == .dividend && x.foreign
        && TaxKernel.K.«listedInSouthAfrica».bool (rawIncome g i) && !TaxKernel.K.«inSpecie».bool (rawIncome g i)
        && !TaxKernel.K.«dividendsTaxExempt».bool (rawIncome g i)).map
        fun (x, i) => flatCharge .pit "Dividends tax (foreign listed cash distribution)"
          (divR .down (pos x.amount * 20) 100) (base := pos x.amount) (event := s!"income {i + 1}")
          (statute := "Income Tax Act58of1962 ss.64D,64E(1),64EA(a) (foreign company share listed in the Republic; cash dividend)") (chargeId := some ZaGlobal.ChargeIds.DivForeignListed) }

def wrap (m : GlobalModel) : GlobalModel := { m with route := route m, families := m.families ++ [trustTax, listedForeignTax] }
def dated (d : DatedModel) : DatedModel := { d with base := wrap d.base, years := d.years.map wrap }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard partialTaxable 200000 == 88889
end ZaGlobal.DividendRecipients
