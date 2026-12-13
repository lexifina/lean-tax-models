import FiGlobal.CapitalBands
import TaxKernel.Keys
import TaxKernel.KeyRead
import FiGlobal.FamilyIds
import FiGlobal.ChargeIds

/-! National Finland,2025/2026, TVL50(1)-(2),124(2).
"Omaisuuden luovutuksesta syntynyt tappio vähennetään omaisuuden luovutuksesta
saadusta voitosta verovuonna"; "vähennetään puhtaasta pääomatulosta ennen muita
pääomatuloista tehtäviä vähennyksiä"; "ei oteta huomioon pääomatulojen alijäämää
vahvistettaessa". Complete original words/versions/hashes/conditions are in
owners/FI/SMALL_LOSS_SOURCE.json and CAPITAL_LOSSES_SOURCE.json. Ordinary annual
securities only; annual proceeds/costs determine small-loss eligibility; uncertain acquisition-cost
classification remains uncomputed. No carried loss or capital-deficit credit is inferred. This
module adjusts current capital tax only; PIT/Yle/medical remain separate.
-/
namespace FiGlobal.CapitalLosses
open TaxKernel TaxKernel.Global

def hasLoss (g : CanonGlobal) : Bool :=
  g.disposals.any (fun d => SecuritiesCost.selected d && decide (d.gain < 0))
def rawAnnual (g : CanonGlobal) (person : Nat) : List Lean.Json :=
  (TaxKernel.K.«disposals».arr g.raw).toList.filter (fun j => TaxKernel.K.«person».nat j == person)
def acquisitionOver (g : CanonGlobal) (person : Nat) : Bool :=
  let annual := rawAnnual g person
  let exponent : Nat := annual.foldl (fun e j => match j.getObjVal? TaxKernel.K.«cost».name with
    | .ok (.num n) => max e n.exponent
    | _ => e) 0
  let scale : Int := (10 : Int)^exponent
  let total := annual.foldl (fun a j => match j.getObjVal? TaxKernel.K.«cost».name with
    | .ok (.num n) => a+n.mantissa*(10 : Int)^(exponent-n.exponent)
    | _ => a) 0
  decide (total > 1000*scale)
def smallCostsKnown (g : CanonGlobal) (person : Nat) : Bool :=
  let annual := rawAnnual g person
  !annual.isEmpty && annual.all (fun j => match j.getObjVal? TaxKernel.K.«cost».name with
    | .ok (.num n) => decide (n.mantissa >= 0)
    | _ => false) &&
    (acquisitionOver g person || annual.all (fun j => match j.getObjVal? TaxKernel.K.«costs».name with
      | .ok (.num n) => decide (n.mantissa == 0)
      | .error _ => true
      | _ => false))
def gainNumerator (g : CanonGlobal) (d : Disposal) : Int :=
  if SecuritiesCost.smallTotal g d.person then
    if d.gain < 0 && acquisitionOver g d.person then 10000*d.gain else 0
  else SecuritiesCost.minimumGainNumerator d
def netCents (g : CanonGlobal) (person : Nat) : Int :=
  divR .down (isum ((g.disposals.filter (fun d => d.person == person)).map (gainNumerator g))) 100
def scope (m : GlobalModel) (g : CanonGlobal) : Bool :=
  let c := m.route g
  g.entity == .household && hasLoss g &&
    (c.adults.length == 1 || c.adults.length == 2) &&
    FiTax.topCents c "fiUnlistedDividends" 0 == 0 && FiTax.topCents c "capitalGains" c.capitalGains == 0 &&
    decide (FiTax.topCents c "interest" c.interest >= 0) &&
    decide (FiTax.topCents c "dividends" c.dividends >= 0) &&
    decide (FiTax.topCents c "rentalIncome" c.rentalIncome >= 0) &&
    (CapitalBands.otherCapital m g).all (fun x => decide (x >= 0)) &&
    g.disposals.all (fun d => SecuritiesCost.selected d && decide (d.person < c.adults.length) &&
      decide (d.proceeds >= 0) && decide (d.cost >= 0) && decide (d.costs >= 0) &&
      (decide (d.gain >= 0) || !SecuritiesCost.smallTotal g d.person || smallCostsKnown g d.person))
def increment (m : GlobalModel) (g : CanonGlobal) : Int :=
  isum ((CapitalBands.otherCapital m g).zipIdx.map (fun (b,i) =>
    CapitalBands.taxNumerator (b+netCents g i)-CapitalBands.taxNumerator b))
def wholeIncrement (n : Int) : Int :=
  if n < 0 then -(divR .down (-n) 1000000) else divR .down n 1000000
def wrapFamily (m : GlobalModel) (f : Family) : Family :=
  if f.id != some FiGlobal.FamilyIds.fam1100LuovutusvoittoveroPaaomatulo then f else
  { f with run := fun args g previous =>
      let original := f.run args g previous
      if !scope m g then original else
      let tax := wholeIncrement (increment m g)
      original.map fun c =>
        if c.oecd == .pit && c.isId FiGlobal.ChargeIds.LuovutusvoittoveroPaaomatuloSecurities then
          let net := divR .down (isum ((CapitalBands.otherCapital m g).zipIdx.map (fun (_,i) => netCents g i))) 100
          { c with relieved := net, gross := pos tax, credit := c.credit+pos (-tax), due := tax-c.credit, statute := "Tuloverolaki30,32,45,46,48(6),50(1)-(2),124(2); current-year securities losses;48(6)small gains exempt,50(2)smallloss costs tested; same-person gains then positivecapital; no deficitcredit;2025/2026" }
        else c }
def warning (m : GlobalModel) (g : CanonGlobal) (s : String) : String :=
  if scope m g && (s.startsWith "1100 shared capital" || s.startsWith "1100 the 30 000 band") then
    "1100 current-year ordinarysecurities losses offset same-person gains then positive existingcapitalincome; no capital-deficit credit created; unused/current/priorloss carryvintages, uncertain smalllosscosts, specialaccounts, othercapitaldeduction ordering and ancillaryYle/medical effects remain uncomputed; legacyPIT and backgroundownership split retained"
  else s
def wrap (m : GlobalModel) : GlobalModel :=
  { m with families := m.families.map (wrapFamily m), unsupported := fun args g =>
      (m.unsupported args g).map (warning m g) ++
      (if g.entity == .household && hasLoss g && !scope m g then
        ["1100 current-year securities loss relief not computed for this combination: ordinaryannualsecurities, validowners, nonnegativecapitalcomponents and known smallloss acquisitioncosts or loss-owner proceeds above1000 required; prior charges retained"] else []) }
def dated (d : DatedModel) : DatedModel :=
  { base := wrap d.base, years := d.years.map wrap }
end FiGlobal.CapitalLosses
