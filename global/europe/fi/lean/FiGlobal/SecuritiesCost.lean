import FiGlobal.Y2026.Model
import TaxKernel.Keys
import TaxKernel.KeyRead
import FiGlobal.FamilyIds
import FiGlobal.ChargeIds

/-! National Finland, 2025 and 2026: TVL 1535/1992 46 § 1 mom.
Official current and held2025 paragraph: owners/FI/SECURITIES_COST_SOURCE.json.
“Luovutushinnasta vähennettävä määrä on kuitenkin aina vähintään 20 prosenttia ja,
jos luovutettu omaisuus on ollut luovuttajalla vähintään 10 vuoden ajan, vähintään
40 prosenttia luovutushinnasta.” Applies to other taxpayers than communities and
general/limited partnerships. Here: ordinary household securities only.
Ten years =120months. Preserve the exact proportional gain until the existing
wholeEUR securities-base conversion. Actual expenses and the minimum deduction
are alternatives. Company, real-estate and legacy-household fields are unchanged.
-/
namespace FiGlobal.SecuritiesCost
open TaxKernel TaxKernel.Global

def selected (d : Disposal) : Bool := d.kind.isShares || d.kind == .bonds
def minimumGainNumerator (d : Disposal) : Int :=
  if d.proceeds <= 0 then 10000 * d.gain else
    min (10000 * d.gain) ((if d.heldMonths >= 120 then 6000 else 8000) * d.proceeds)
/-- TVL48(6), unchanged2025/2026: “Luonnollisen henkilön tai kuolinpesän saama
omaisuuden luovutusvoitto ei ole veronalaista tuloa, jos verovuonna luovutetun
omaisuuden yhteenlasketut luovutushinnat ovat enintään 1 000 euroa.”
Only a person's positive ordinary-securities-only annual list is priced here.
Other-law exempt property/personalgoods and50§loss cases are not inferred.
The household's aggregatecapitalGains supplies no other sales' proceeds. -/
def smallTotal (g : CanonGlobal) (person : Nat) : Bool :=
  let annual := (TaxKernel.K.«disposals».arr g.raw).toList.filter (fun j => TaxKernel.K.«person».nat j == person)
  let exponent : Nat := annual.foldl (fun e j => match j.getObjVal? TaxKernel.K.«proceeds».name with
    | .ok (.num n) => max e n.exponent
    | _ => e) 0
  let scale : Int := (10 : Int)^exponent
  let amount := annual.foldl (fun a j => match j.getObjVal? TaxKernel.K.«proceeds».name with
    | .ok (.num n) => a + n.mantissa * (10 : Int)^(exponent-n.exponent)
    | _ => a + 1001*scale) 0
  !annual.isEmpty && decide (amount <= 1000*scale) && annual.all (fun j =>
    match j.getObjVal? TaxKernel.K.«proceeds».name with
    | .ok (.num n) => decide (n.mantissa >= 0)
    | _ => false)
def smallExempt (g : CanonGlobal) (d : Disposal) : Bool :=
  let annual := g.disposals.filter (fun x => x.person == d.person)
  g.entity == .household && decide (d.person < g.household.adults.length) &&
    g.household.capitalGains == 0 &&
    annual.all (fun x => selected x && decide (x.proceeds >= 0) && decide (x.gain >= 0)) &&
    smallTotal g d.person
def gainNumerator (g : CanonGlobal) (d : Disposal) : Int :=
  if smallExempt g d then 0 else minimumGainNumerator d
def base (g : CanonGlobal) : Int :=
  divR .down (pos (isum ((g.disposals.filter selected).map (gainNumerator g)))) BP
def changed (g : CanonGlobal) : Bool :=
  g.entity == .household && g.disposals.any (fun d => selected d && gainNumerator g d < 10000*d.gain)
def wrapFamily (f : Family) : Family :=
  if f.id != some FiGlobal.FamilyIds.fam1100LuovutusvoittoveroPaaomatulo then f else
  { f with run := fun args g previous =>
      let original := f.run args g previous
      if !changed g then original else
      original.map fun c =>
        if c.oecd == .pit && c.isId FiGlobal.ChargeIds.LuovutusvoittoveroPaaomatuloSecurities then
          let b := base g
          let tax := FiGlobal.Capital.p6cgSecTax b
          { c with relieved := b, gross := tax, due := tax - c.credit, statute := if g.disposals.any (smallExempt g) then "Tuloverolaki 46 § 1 mom.,48 § 6 mom.,124 § 2 mom.; minimum acquisition-cost deduction 20 % / 40 % after ten years (2025/2026)" else "Tuloverolaki 46 § 1 mom., 124 § 2 mom.; minimum acquisition-cost deduction 20 % / 40 % after ten years (2025/2026)" }
        else c }
def warning (g : CanonGlobal) (s : String) : String :=
  if g.entity == .household && g.disposals.any selected && s.startsWith "1100 the 30 000 band" then
    "1100 shared capital-income band and per-person allocation remain separate; EUR1 000 small-sale exemption applies perperson only to positive ordinary-securities-only annualsales with no aggregatecapitalGains; otherasset/loss combinations remain uncomputed; TVL46(1) minimum acquisition cost applies to securities only; real-estate minimum deduction is not applied; predecessor holding periods and special share/account regimes are not inferred"
  else s
def wrap (m : GlobalModel) : GlobalModel :=
  { m with families := m.families.map wrapFamily, unsupported := fun args g => (m.unsupported args g).map (warning g) ++
      (if g.entity == .household && g.disposals.any (fun d => selected d && d.heldMonths == 0) then
        ["1100 securities holding duration absent or zero: only the universal20%minimum deduction is used;40%requires at least120months"] else []) }
def dated (d : DatedModel) : DatedModel :=
  { base := wrap d.base, years := d.years.map wrap }
end FiGlobal.SecuritiesCost
