import TaxKernel.Global
import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead
import NlGlobal.FamilyIds

/-! # Declared statutory acquisition value

WBR art.9(1), both 2025 and 2026: "De belasting wordt berekend over de
waarde ... De waarde is ten minste gelijk aan die van de tegenprestatie."
https://wetten.overheid.nl/BWBR0002740/2025-07-01
https://wetten.overheid.nl/BWBR0002740/2026-01-01
The existing assessed input is the statutory value, after any applicable
special valuation rules; it is not necessarily the municipal WOZ value.
For a supplied value above consideration, use that value in the transfer
duty family, including its existing art.15(1)(p) whole-home value ceiling:
2025 "niet uitkomt boven € 525.000"; 2026 "niet uitkomt boven € 555.000".
Individual dwelling reliefs do not apply to an ordinary company acquisition.
-/
namespace NlGlobal.PurchaseValue
open TaxKernel TaxKernel.Global Lean

def increases (p : Purchase) : Bool :=
  [.home, .realEstate, .land].contains p.kind && decide (0 ≤ p.assessed && p.price < p.assessed)
def adjust (p : Purchase) : Purchase :=
  if increases p then { p with price := p.assessed } else p
def rawPurchases : List Purchase → List Json → List Json
  | p :: ps, j :: js =>
      (if increases p then j.setObjVal! TaxKernel.K.«price».name (toJson p.assessed) else j) :: rawPurchases ps js
  | _, js => js
def adjusted (g : CanonGlobal) : CanonGlobal :=
  { g with purchases := g.purchases.map adjust,
           raw := g.raw.setObjVal! TaxKernel.K.«purchases».name
             (Json.arr (rawPurchases g.purchases (TaxKernel.K.«purchases».arr g.raw).toList).toArray) }
/-- WBR14(1)2025: "10,4 percent";14(2)2026: "8 percent ... een woning".
The2% main-residence rate (14(2)2025 /14(3)2026) requires "een natuurlijk persoon".
Art15(1)p1 likewise requires "een meerderjarig natuurlijk persoon jonger dan
vijfendertig jaar". A company does not gain these individual reliefs from firstHome.
Ordinary direct dwelling acquisition; special cooperative/regulated-value cases
require additional facts and are separately stated as not computed.
Sources and full conditions: owners/NL/COMPANY_PURCHASE_REVIEW.md;
https://wetten.overheid.nl/BWBR0002740/2025-07-01
https://wetten.overheid.nl/BWBR0002740/2026-01-01 -/
def companyHome (g : CanonGlobal) : Bool :=
  g.entity == .company && g.purchases.any (fun p => p.kind == .home)
def companyDuty (year : Nat) : TransferDuty :=
  { name := "Overdrachtsbelasting (woning)",
    kinds := [.home], sched := Schedule.flat (if year == 2026 then 800 else 1040) }
def companyStatute (year : Nat) : String :=
  (if year == 2026 then "WBR14(2):8% ordinary company dwelling acquisition;14(3) individual main-residence rate"
   else "WBR14(1):10.4% ordinary company dwelling acquisition;14(2) individual main-residence rate") ++
  ";15(1)p:individual first-home exemption does not apply to a company;9(1):statutory value at least consideration; " ++
  (if year == 2026 then "https://wetten.overheid.nl/BWBR0002740/2026-01-01"
   else "https://wetten.overheid.nl/BWBR0002740/2025-07-01")
/-- WBR15(1)p3 in both years: "anders dan tijdelijk als hoofdverblijf gaat
gebruiken". The existing NL additionalHome profile declares non-main-residence
use (NlGlobal.Property.unsupported); firstHome alone cannot satisfy that condition.
WBR14(1)2025: "10,4 percent";14(2)2026: "8 percent ... een woning".
Sources/conditions: owners/NL/NONPRIMARY_REVIEW.md. -/
def nonPrimaryFirstHome (g : CanonGlobal) (p : Purchase) : Bool :=
  g.entity != .company && p.kind == .home && p.firstHome && p.additionalHome
def nonPrimaryStatute (year : Nat) : String :=
  (if year == 2026 then "WBR14(2):8% non-main-residence dwelling acquisition"
   else "WBR14(1):10.4% non-main-residence dwelling acquisition") ++
  ";15(1)p3:first-home exemption requires non-temporary main-residence use;9(1):statutory value at least consideration; " ++
  (if year == 2026 then "https://wetten.overheid.nl/BWBR0002740/2026-01-01"
   else "https://wetten.overheid.nl/BWBR0002740/2025-07-01")
def wrapFamily (f : Family) : Family :=
  { f with run := fun args g previous =>
      if (g.year == 2025 || g.year == 2026) && (f.id == some NlGlobal.FamilyIds.fam4400TransferDuties) &&
          (g.purchases.any increases || companyHome g || g.purchases.any (nonPrimaryFirstHome g)) then
        let valueG := adjusted g
        let events := (g.purchases.zipIdx.filter fun (p, _) => increases p).map
          fun (_, i) => i
        let companyCharges := if companyHome g then
          (companyDuty g.year).charges valueG.purchases (companyStatute g.year) else []
        let nonPrimaryEvents := (g.purchases.zipIdx.filter fun (p, _) => nonPrimaryFirstHome g p).map
          fun (_, i) => i
        let nonPrimaryCharges := ((companyDuty g.year).charges valueG.purchases (nonPrimaryStatute g.year)).filter
          fun c => c.purchase.any nonPrimaryEvents.contains
        (f.run args valueG previous).map fun c =>
          if c.oecd == .transactions then
            match (companyCharges ++ nonPrimaryCharges).find? (fun replacement => replacement.purchase.isSome && replacement.purchase == c.purchase) with
            | some replacement => replacement
            | none => if c.purchase.any events.contains then
                { c with statute := c.statute ++ "; WBR art.9(1): declared statutory value, at least consideration" }
              else c
          else c
      else f.run args g previous }
def wrap (m : GlobalModel) : GlobalModel :=
  { m with families := m.families.map wrapFamily,
           unsupported := fun args g =>
             if (g.year == 2025 || g.year == 2026) && companyHome g then
               ((m.unsupported args g).filter fun s => !s.startsWith "startersvrijstelling assumes") ++
               ["4400 company dwellings: ordinary rate; special qualifying housing-cooperative and regulated-value acquisition conditions are not represented. Individual first-home/main-residence reliefs do not apply to the company."]
             else if (g.year == 2025 || g.year == 2026) && g.purchases.any (nonPrimaryFirstHome g) &&
                 !(g.purchases.any fun p => p.kind == .home && p.firstHome && !p.additionalHome) then
               (m.unsupported args g).filter fun s => !s.startsWith "startersvrijstelling assumes"
             else m.unsupported args g }
def dated (d : DatedModel) : DatedModel := { base := wrap d.base, years := d.years.map wrap }
end NlGlobal.PurchaseValue

-- B6 statute tests: begin (euros, 2026; expected values by arithmetic from the anchored rate (NlGlobal/Anchors.lean) and WBR art. 14; not the model's output)
/- Wet op belastingen van rechtsverkeer art. 14 lid 2 (version 2026-01-01): 8 % on a dwelling (not a main residence).
   Dwelling 500 000: 40 000; 250 000: 20 000. -/
-- provenance: statute (WBR art. 14 lid 2 (2026), via anchor anchor_NlGlobal_PurchaseValue_companyDuty)
#guard ((NlGlobal.PurchaseValue.companyDuty 2026).charges [{ kind := .home, price := 500000 }] "WBR 14 (2)").map (·.due) == [40000]
#guard ((NlGlobal.PurchaseValue.companyDuty 2026).charges [{ kind := .home, price := 250000 }] "WBR 14 (2)").map (·.due) == [20000]
-- B6 statute tests: end
