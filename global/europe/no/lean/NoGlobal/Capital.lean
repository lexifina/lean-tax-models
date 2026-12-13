import NoGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# NO 2025: Capital family not reached (grade C)

* 1100 Gains of individuals on shares and property (disposals) (Skatteloven § 5-1, 9-2 (22 %, oppjustert aksjeinntekt)): tried the gains provisions were not read in the P3 pass (the 1.x model may tax the household's own `capitalGains`; the extra disposals are not routed); would unlock: the act's gains articles as in force 2025 (holding periods, main-home exemption, rate or routing into the 1.x model)


## 1100 Gevinst på aksjer (oppjustert 1,72 x 22 %) (pass 6)
Source: PwC Worldwide Tax Summaries, Norway, Individual - Income determination, accessed 2025-08-03 (an archived copy; `law/pwc_indincome_wb2025.txt`).
* shares: gain x 1,72 x 22 % = 37,84 % effective; ordinary capital income 22 %
-/

namespace NoGlobal.Capital
open TaxKernel TaxKernel.Global
open Lean

/-- Skatteloven § 10-31 (oppjusteringsfaktor 1,72) and § 15-1 (22 %): 37,84 % on gains on shares -/
def p6cgSecSel (d : Disposal) : Bool := d.kind.isShares
def p6cgSecBase (ds : List Disposal) : Int := divR .down (10000 * pos (isum ((ds.filter p6cgSecSel).map (·.gain)))) BP
def p6cgSecTax (b : Int) : Int := (Schedule.flat 3784).tax {} b
def p6cgCharges (g : CanonGlobal) : List Charge :=
  if g.disposals.all (·.kind == .bonds) then [] else
  [charge .pit "Gevinst på aksjer (oppjustert 1,72 x 22 %) (securities)" (isum ((g.disposals.filter p6cgSecSel).map (·.gain))) (fun _ => p6cgSecBase g.disposals) (fun _ => p6cgSecTax (p6cgSecBase g.disposals)) (event := "disposals 2025") (onDisposal := true) (statute := "Skatteloven § 10-31 (oppjusteringsfaktor 1,72) and § 15-1 (22 %): 37,84 % on gains on shares")]

private def verifiedBond (g : CanonGlobal) (disposal : Disposal) (raw : Json) : Bool :=
  disposal.kind == .bonds && g.entity == .household && g.household.adults.length == 1 &&
  (g.year == 2025 || g.year == 2026) && disposal.person == 0 &&
  1990 <= disposal.acquiredYear && disposal.acquiredYear <= g.year &&
  0 <= disposal.proceeds && 0 <= disposal.cost && 0 <= disposal.costs &&
  TaxKernel.K.«noVerifiedTaxableMassIssuedBondNotInHouseholdIncome».bool raw

private def rawDisposals (g : CanonGlobal) : List (Disposal × Json) :=
  g.disposals.zip (TaxKernel.K.«disposals».arr g.raw).toList

/-- model review, 2 Dec 2026. Skatteloven § 5-1 (2): "Som skattepliktig inntekt anses gevinst ved realisasjon av
formuesobjekt utenfor virksomhet"; virtual currency is a capital asset and not household effects (§ 9-3 (1) a exempts
only "innbo eller annet løsøre som har vært brukt i eierens eller dennes husstands bopel"); the gain is ordinary income,
§ 15-1 and the annual Storting tax resolution: 22 %. A disposal whose input kind is `crypto` (or `cryptocurrency`) is
charged 22 % of the net positive gain of the year (before: not computed). A net loss (deductible from ordinary income,
§ 6-2) is not carried into the wage line here. -/
private def isCrypto (raw : Json) : Bool :=
  let k := TaxKernel.K.«kind».str raw; let a := TaxKernel.K.«assetKind».str raw
  k == "crypto" || k == "cryptocurrency" || a == "crypto" || a == "cryptocurrency"

def cryptoCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  let gain := isum ((rawDisposals g).filterMap fun (d, raw) => if isCrypto raw then some d.gain else none)
  if gain ≤ 0 then [] else
  [charge .pit "Gevinst ved realisasjon av virtuell valuta (alminnelig inntekt 22 %)" gain id
    (fun b => divR .down (2200 * b) BP) (event := "disposals of virtual currency") (onDisposal := true)
    (statute := "Skatteloven § 5-1 (2) (gain on realisation of a capital asset outside business), § 9-3 (1) a not applicable, § 15-1; Stortingets skattevedtak 2026: ordinary income 22 %")]

def routeBondDisposals (g : CanonGlobal) (c : HouseholdLine) : HouseholdLine :=
  if g.disposals.isEmpty then c else
    let gain := isum ((rawDisposals g).filterMap fun (disposal, raw) =>
      if verifiedBond g disposal raw then some disposal.gain else none)
    if gain == 0 then c else
      let ordinaryCapital := c.interest + gain
      { c with interest := ordinaryCapital, raw := c.raw.setObjVal! TaxKernel.K.«interest».name (toJson ordinaryCapital) }

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1100 Gevinst på aksjer (oppjustert 1,72 x 22 %)", covers := [],
     run := fun args g prev =>
       p6cgCharges g ++ cryptoCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["NO 1100 Gevinst på aksjer (oppjustert 1,72 x 22 %): PwC WWTS Individual - Income determination, 2025-08-03 (an archived copy) (grade B)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.disposals.any (·.kind.isRealEstate) then ["1100 gains on real property (22 %, home exempt after one year of ownership and use) not modelled: the conditions are not in the B source"] else [])
  ++ (if (rawDisposals g).any (fun (disposal, raw) => disposal.kind == .bonds && !verifiedBond g disposal raw) then
        ["1100 bond disposals require a verified taxable mass-issued instrument, acquisition year and single-person household allocation; company, exempt and unverified cases are not calculated here"] else [])
  ++ (if (rawDisposals g).any (fun (d, raw) => !(d.kind.isShares || d.kind == .bonds || d.kind.isRealEstate || isCrypto raw)) then ["1100 gains on other assets (business, vehicles, other) not modelled"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard p6cgSecTax (p6cgSecBase [{ kind := .listedShares, proceeds := 150000, cost := 50000, heldMonths := 12 }]) == 37840
#guard p6cgSecBase [{ kind := .listedShares, proceeds := 50000, cost := 150000 }] == 0

end NoGlobal.Capital
