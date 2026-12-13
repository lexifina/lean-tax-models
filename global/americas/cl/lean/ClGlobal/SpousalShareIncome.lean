import ClGlobal.SharedWiring
import TaxKernel.Keys
import TaxKernel.KeyRead
import ClGlobal.FamilyIds

/-!
Chile, national: LIR (DL824 Article1), art.17 No8(a) and its concluding
related-transfer paragraphs. Official LeyChile selected2025-07-01 JSON
(valid14February–10July2025), and XML version17October2026, article node
8656042 last version4February2022. Source URLs, original-byte hashes,
operative quotations, annual selection and conditions are recorded in
cover/SG1/CL_spousal_20261127/evidence.json.

"al cónyuge, conviviente civil"; "el mayor valor obtenido se gravará con
impuestos finales en base devengada"; "no tendrá lugar el ingreso no
constitutivo de renta de 10 unidades tributarias anuales". Options under
letter(l) are expressly excepted. This verified branch uses the existing
ordinary IGC computation on the full fiscal gain, in both2025 and2026.
No new rate or indexed amount is introduced.

Scope: one resident natural person, one ordinary unlisted corporate-share
transfer to a spouse/civil partner, not assets of an individual enterprise,
not a letter(l) option, verified fiscal gain accrued this year, complete
annual facts, ordinary IGC liability and gain not already in the PIT base.
Other relationships, multiple transfers/adults, other investment-income
heads, losses, nonresident liability and incomplete facts retain their
arithmetic. Global actual receipts are preserved.
-/
namespace ClGlobal.SpousalShareIncome
open TaxKernel TaxKernel.Global Lean

def facts : List String :=
  ["clSpousalShareNaturalPerson17Verified", "clSpousalShareOrdinaryUnlisted17aVerified",
   "clSpousalShareSpouseOrCivilPartner17Verified", "clSpousalShareNotIndividualBusiness17Verified",
   "clSpousalShareFiscalGain17Verified", "clSpousalShareAccruedThisYear17Verified",
   "clSpousalShareNotOption17lVerified", "clSpousalShareOrdinaryIGC17Verified",
   "clSpousalShareAnnualComplete17Verified", "clSpousalShareNotAlreadyTaxed17Verified"]

def taxableGain (g : CanonGlobal) : Int :=
  let c := g.household
  let declared := TaxKernel.K.«clSpousalShareAnnualAmount».int c.raw (-1)
  if ![2025, 2026].contains g.year || g.entity != .household ||
      c.adults.length != 1 || !facts.all (fun k => boolField c.raw k false) ||
      declared <= 0 || c.capitalGains != 0 || c.dividends != 0 ||
      c.interest != 0 || c.rentalIncome != 0 || !g.incomes.isEmpty then 0 else
  match g.disposals with
  | [d] =>
    if d.kind == .unlistedShares && !d.listed && d.person == 0 &&
        d.proceeds >= 0 && d.cost >= 0 && d.costs >= 0 && d.indexBp > 0 &&
        declared == ClGlobal.Capital.gainOf d then declared else 0
  | _ => 0

def taxIncrement (m : GlobalModel) (args : List String) (g : CanonGlobal) (gain : Int) : Int :=
  let c := m.route g
  let c' : HouseholdLine :=
    { c with
      rentalIncome := c.rentalIncome + gain,
      raw := c.raw.setObjVal! TaxKernel.K.«rentalIncome».name (toJson (c.rentalIncome + gain)) }
  jsonIncomeTax (m.pit args c') - jsonIncomeTax (m.pit args c)

def wrapFamily (m : GlobalModel) (f : Family) : Family :=
  if f.id != some ClGlobal.FamilyIds.fam1100MayorValor then f else
  { f with run := fun args g previous =>
      let cs := f.run args g previous
      let gain := taxableGain g
      -- L057 (reviewer D11): the IGC "mayor valor" charge by its typed id (was: its tax and event texts)
      if gain == 0 || (cs.filter (fun c => c.isId ClGlobal.Capital.gcOtherGainsId)).length != 1 then cs else
      cs.map fun c =>
        if c.isId ClGlobal.Capital.gcOtherGainsId then
          (charge .pit c.tax gain id (fun _ => taxIncrement m args g gain)
            (event := c.event)
            (statute := "LIR art.17 No8(a), concluding related-transfer paragraphs: verified spouse/civil-partner transfer, full fiscal gain accrued this year; no10UTA exclusion; ordinary IGC,2025/2026")).withIdOpt c.chargeId
        else c }

def diagnostics (g : CanonGlobal) : List String :=
  if !facts.any (fun k => boolField g.household.raw k false) then [] else
  ["LIR art.17 No8: the spouse/civil-partner share-transfer branch requires complete verified natural-person, ordinary-share, non-business, fiscal-gain, accrual, non-option and ordinary-IGC facts for one adult and one transfer. Other relationships, mixed income, losses and incomplete facts require separate treatment."]

def wrap (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families.map (wrapFamily m),
    unsupported := fun args g => m.unsupported args g ++ diagnostics g }
def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }
end ClGlobal.SpousalShareIncome
