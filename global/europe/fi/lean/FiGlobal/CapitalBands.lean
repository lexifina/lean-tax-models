import FiGlobal.SecuritiesCost
import TaxKernel.Keys
import TaxKernel.KeyRead
import FiGlobal.FamilyIds
import FiGlobal.ChargeIds

/-! National Finland, 2025 and 2026, TVL30,32,45,124(2).
“Pääomatulosta suoritetaan tuloveroa 30 prosenttia ... Siltä osin kuin
verovelvollisen verotettavan pääomatulon määrä ylittää 30 000 euroa,
pääomatulosta suoritetaan veroa 34 prosenttia.” Full continuing source and
conditions: owners/FI/CAPITAL_BANDS_SOURCE.json. One band per person shared
by supported disposals and that person's positive existing taxablecapital base.
3000000 is30000EURin cents;3000/3400 are30%/34% inbasispoints.
1000000 converts cents-times-basispoints to wholeEUR once. Securities-first
display allocation is not a statutory priority. LegacyPIT is not rerun/changed.
-/
namespace FiGlobal.CapitalBands
open TaxKernel TaxKernel.Global

def propertySelected (d : Disposal) : Bool := d.kind.isRealEstate && !d.mainHome
def supported (d : Disposal) : Bool := FiGlobal.SecuritiesCost.selected d || propertySelected d
def otherCapital (m : GlobalModel) (g : CanonGlobal) : List Int :=
  if m.year == 2026 then (FiTax26.persons (m.route g)).map (·.capital)
  else (FiTax.persons (m.route g)).map (·.capital)
/-- TVL 46 § 1 mom. (Finlex consolidated text, read 3 Dec 2026): the amount deducted from the sale price of any property
of an individual is "aina vähintään 20 prosenttia ja, jos luovutettu omaisuus on ollut luovuttajalla vähintään 10 vuoden
ajan, vähintään 40 prosenttia luovutushinnasta": property gains now take the deemed cost like securities, so a
property whose actual cost is below it is priced here instead of being left at the full gain. -/
def propertyBasisKnown (_ : Disposal) : Bool := true
def scope (m : GlobalModel) (g : CanonGlobal) : Bool :=
  let c := m.route g
  g.entity == .household && !g.disposals.isEmpty &&
    (c.adults.length == 1 || c.adults.length == 2) &&
    TaxKernel.K.«fiUnlistedDividends».int c.raw == 0 && (otherCapital m g).all (fun x => decide (x >= 0)) &&
    g.disposals.all (fun d => supported d && decide (d.person < c.adults.length) &&
      decide (d.proceeds >= 0) && decide (d.gain >= 0) && propertyBasisKnown d &&
      (!propertySelected d || !FiGlobal.SecuritiesCost.smallTotal g d.person))
def secCents (g : CanonGlobal) (person : Nat) : Int :=
  divR .down (isum ((g.disposals.filter (fun d => d.person == person && FiGlobal.SecuritiesCost.selected d)).map (FiGlobal.SecuritiesCost.gainNumerator g))) 100
def propertyCents (g : CanonGlobal) (person : Nat) : Int :=
  divR .down (isum ((g.disposals.filter (fun d => d.person == person && propertySelected d)).map FiGlobal.SecuritiesCost.minimumGainNumerator)) 100
def taxNumerator (capitalCents : Int) : Int :=
  3000*min (pos capitalCents) 3000000 + 3400*pos (capitalCents-3000000)
def increments (m : GlobalModel) (g : CanonGlobal) : Int × Int :=
  ((otherCapital m g).zipIdx).foldl (fun (sec,total) (b,i) =>
    let s := secCents g i
    let r := propertyCents g i
    (sec + taxNumerator (b+s)-taxNumerator b,
     total + taxNumerator (b+s+r)-taxNumerator b)) (0,0)
def wrapFamily (m : GlobalModel) (f : Family) : Family :=
  if f.id != some FiGlobal.FamilyIds.fam1100LuovutusvoittoveroPaaomatulo then f else
  { f with run := fun args g previous =>
      let original := f.run args g previous
      if !scope m g then original else
      let (sec,total) := increments m g
      let secDue := divR .down sec 1000000
      let propDue := divR .down total 1000000-secDue
      original.map fun c =>
        if c.oecd == .pit && c.isId FiGlobal.ChargeIds.LuovutusvoittoveroPaaomatuloSecurities then
          let b := divR .down (isum ((otherCapital m g).zipIdx.map (fun (_,i) => secCents g i))) 100
          { c with relieved := b, gross := secDue, due := secDue-c.credit, statute := "Tuloverolaki30,32,45,46(1),48(6),124(2); per-person sharedcapital-income band2025/2026" }
        else if c.oecd == .pit && c.isId FiGlobal.ChargeIds.LuovutusvoittoveroPaaomatuloRealEstate then
          { c with gross := propDue, due := propDue-c.credit, statute := "Tuloverolaki30,32,45,46(1),124(2); minimum acquisition-cost deduction 20 % / 40 %; per-person sharedcapital-income band2025/2026; securities-first reportallocation" }
        else c }
def warning (m : GlobalModel) (g : CanonGlobal) (s : String) : String :=
  if scope m g && (s.startsWith "1100 shared capital-income band" || s.startsWith "1100 the 30 000 band") then
    "1100 supported positive securities/property gains share each person's capital-income band with the existing PIT capitalbase; legacyaggregate ownership split retained; specialaccounts, priorlosses/deficitcredits and ancillaryYle/health effects are not added; propertyminimumcost and smallmixedproperty combinations outside this scope remain uncomputed"
  else s
def wrap (m : GlobalModel) : GlobalModel :=
  { m with families := m.families.map (wrapFamily m), unsupported := fun args g =>
      (m.unsupported args g).map (warning m g) ++
      (if g.entity == .household && !g.disposals.isEmpty && !scope m g then
        ["1100 shared capitalband not computed for this disposal/base combination: supported positive ordinarygains, validowners, nonnegativePITcapitalbase and knownpropertybasis required; existing charges retained"] else []) }
def dated (d : DatedModel) : DatedModel :=
  { base := wrap d.base, years := d.years.map wrap }
end FiGlobal.CapitalBands

-- B7 statute tests: begin (euros, 2026; expected values by arithmetic from the anchored TVL 124 § 2 bands (FiGlobal/Anchors.lean); not the model's output)
section B7Bands
private def b7g (s : String) : TaxKernel.Global.CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match TaxKernel.Global.parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
private def b7m : TaxKernel.Global.GlobalModel := { code := "FI", currency := "EUR", year := 2026, pit := fun _ _ => Lean.Json.null }
/- Tuloverolaki 124 § 2 mom.: capital income tax 30 %, 34 % on the part of a person's taxable capital income above
   30 000 euros. A listed-share gain of 80 000 euros (proceeds 100 000, cost 20 000, held 2 years: the 20 % deemed cost of
   46 § does not exceed the cost): alone 9 000 + 17 000 = 26 000; on top of 20 000 of rent (capital income): 3 000 +
   23 800 = 26 800. Numerators are cents x basis points (1 000 000 to the euro). -/
-- provenance: statute (Tuloverolaki 124 § 2, via anchor anchor_FiGlobal_CapitalBands_taxNumerator)
#guard (FiGlobal.CapitalBands.increments b7m (b7g "{\"id\":\"f\",\"year\":2026,\"household\":{\"adults\":[{\"age\":40}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":100000,\"cost\":20000,\"heldMonths\":24}]}")).1 / 1000000 == 26000
#guard (FiGlobal.CapitalBands.increments b7m (b7g "{\"id\":\"f\",\"year\":2026,\"household\":{\"adults\":[{\"age\":40}],\"rentalIncome\":20000},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":100000,\"cost\":20000,\"heldMonths\":24}]}")).1 / 1000000 == 26800
end B7Bands
-- B7 statute tests: end
