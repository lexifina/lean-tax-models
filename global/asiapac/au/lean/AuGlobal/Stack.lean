import AuGlobal.Pit
import AuGlobal.ChargeIds
import TaxKernel.Global2
import TaxKernel.Keys

/-!
# Australia 2024-25: capital gains of individuals stacked on the 1.x income tax (1100, kernel 2.5.0 `StackRule`)

Income Tax Assessment Act 1997, compilation in force on 1 July 2025 (legislation.gov.au C2004A05138, epub volume 3,
`au/law/fedleg/itaa1997_20250701_vol3.html`):
* **s. 102-5 (1)**: assessable income includes the net capital gain: capital gains less capital losses (step 1), less
  earlier net capital losses (step 2), then the discount percentage on discount capital gains (step 3).
* **s. 115-25 (1)**: a discount capital gain needs a CGT asset acquired at least 12 months before the CGT event;
  **s. 115-100 (a) (i)**: 50 % for an individual (not a foreign or temporary resident, ss. 115-105, 115-110).
* **s. 118-5 (a)**: a gain on a car, motor cycle or similar vehicle is disregarded (vehicles are left out of the rule);
  **s. 118-110 (1)**: a dwelling that was the individual's main residence throughout the ownership period: disregarded.
The included amount enters the owner's taxable income through the 1.x field `selfEmployment` (AuTax.Person: added in
full to taxable income, like the net capital gain), so the Income Tax Rates Act 1986 scale, the Medicare levy and the
offsets of the 1.x model apply. The 1.x model's own `capitalGains` input (always halved) is not used by this rule.
Not modelled: carried-forward net capital losses (step 2), the order of losses against discount gains (losses here
reduce each kind's gains before the discount is applied per disposal), small business concessions (Div 152), foreign
and temporary residents.
-/

namespace AuGlobal.Stack
open TaxKernel TaxKernel.Global Lean

def cgt : StackRule :=
  { name := "Capital gains tax (net capital gain in assessable income)",
    statute := "ITAA 1997 s. 102-5 (1), s. 115-25 (1), s. 115-100 (a) (i) (50 % discount), s. 118-5 (a), s. 118-110 (1); rates: Income Tax Rates Act 1986 (1.x model)",
    gainKinds := [.home, .realEstate, .land, .listedShares, .unlistedShares, .bonds, .business, .other],
    gainRule := { longAfterMonths := 12, inclusionShortBp := 10000, inclusionLongBp := 5000, mainHomeExempt := true },
    chargeId := some AuGlobal.ChargeIds.CapitalGainsTax,
    into := .selfEmployment }

def rules : List StackRule := [cgt]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cgt.gainRule.inclusionLongBp == 5000
#guard !(cgt.gainKinds.contains .vehicle)

/-- ITAA 1997 s. 328-365: net small business income excludes net capital gains.
Before stacking disposal gains into `selfEmployment`, freeze each adult's
`netSmallBusinessIncome` (if not already explicitly supplied) from their
pre-stacking `selfEmployment` (ITAA 1997 s. 328-357: < $5,000,000). -/
def freezeSbitoAdult (a : Json) : Json :=
  match a with
  | .obj _ =>
    match a.getObjVal? TaxKernel.K.«netSmallBusinessIncome».name with
    | .ok (.num _) => a
    | _ =>
      let se : Int :=
        match a.getObjVal? TaxKernel.K.«selfEmployment».name with
        | .ok (.num n) =>
          let d : Int := (10 : Int) ^ n.exponent
          (2 * n.mantissa + d) / (2 * d)
        | _ => 0
      let frozen : Int := if se > 0 && se < 5000000 then se else 0
      a.setObjVal! TaxKernel.K.«netSmallBusinessIncome».name (toJson frozen)
  | _ => a

def freezeSbitoRaw (j : Json) : Json :=
  match j with
  | .obj _ =>
    match j.getObjVal? TaxKernel.K.«adults».name with
    | .ok (.arr ads) => j.setObjVal! TaxKernel.K.«adults».name (Json.arr (ads.map freezeSbitoAdult))
    | _ => j
  | _ => j

def freezeSbitoCanon (c : HouseholdLine) : HouseholdLine :=
  { c with raw := freezeSbitoRaw c.raw }

def withStackFrozen (m : GlobalModel) (rules : List StackRule)
    (name : String := "1100 income stacked on the 1.x income tax") : GlobalModel :=
  let route' : CanonGlobal → HouseholdLine := fun g => freezeSbitoCanon (m.route g)
  { m with families := m.families ++ [stackRuleFamily m.pit route' rules name],
           unsupported := fun args g => m.unsupported args g ++ stackUnknown m.pit route' rules args g }
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem withStackFrozen_pit (m : GlobalModel) (rules : List StackRule) (name : String)
    (args : List String) (g : CanonGlobal) :
    ((withStackFrozen m rules name).computeGlobal args g).pit = (m.computeGlobal args g).pit := rfl

end AuGlobal.Stack
