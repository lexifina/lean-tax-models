import FrGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# France 2025 and 2026: impôt sur la fortune immobilière (4200)

Sources: CGI copies of the 1.x French model (`fr/law/y2025/`): art. 964 (version 2018-01-01), 973 (2023-12-31),
977 (2018-01-01).
* **art. 964**: the IFI is due by persons whose net real-estate wealth is "supérieure à 1 300 000 €" (strict entry threshold).
* **art. 973**: "un abattement de 30 % est effectué sur la valeur vénale réelle de l'immeuble lorsque celui-ci est
  occupé à titre de résidence principale par son propriétaire".
* **art. 977 1**: "N'excédant pas 800 000 € 0"; "Supérieure à 800 000 € et inférieure ou égale à 1 300 000 € 0,50";
  "... 2 570 000 € 0,70"; "... 5 000 000 € 1"; "... 10 000 000 € 1,25"; "Supérieure à 10 000 000 € 1,50".
  **977 2**: between 1 300 000 € and 1 400 000 € the tax is "réduit d'une somme égale à 17 500 €-1,25 % P, où P est la
  valeur nette taxable du patrimoine".
Only real estate is counted (the entity's `home`, `realEstate`, `land` assets), debts on it deducted (art. 974, read
in structure only).


FT review (2026-11-21):
* **art. 973** gives the 30 % to "l'immeuble ... occupé à titre de résidence principale par son propriétaire": one home.
  The entity's first `home` is read as the résidence principale; any further home counts in full (the model gave
  30 % to every home).
* **art. 979 I** (`fr/law/y2025/979.md`, version of the Loi n° 2018-1317 du 28 décembre 2018): the IFI "est réduit
  de la différence entre, d'une part, le total de cet impôt et des impôts dus en France ... au titre des revenus et
  produits de l'année précédente ... et, d'autre part, 75 % du total des revenus mondiaux nets de frais professionnels
  de l'année précédente"; **II**: incomes "sans considération des exonérations, seuils, réductions et abattements ... à
  l'exception de ceux représentatifs de frais professionnels". Read with the 1.x model's line for the entity's own year
  (the previous year's figures are not in the entity): income = its `rni` (wages net of contributions and of the 10 %
  for frais professionnels), taxes = its income tax + CSG/CRDS on wages.
-/

namespace FrGlobal.Wealth
open TaxKernel TaxKernel.Global

def ifi : WealthTax :=
  { name := "Impôt sur la fortune immobilière",
    valuation := fun k => if k == .home then 7000 else 10000, useAssessed := false,
    exemptKinds := [.listedShares, .unlistedShares, .bonds, .deposits, .business, .pensionFund, .vehicle, .other],
    -- CGI964 (2018-01-01 onward): "supérieure à 1 300 000 €".
    -- The kernel uses an inclusive entry with integer EUR; equality is untaxed.
    entryThreshold := some 1300001,
    sched := Schedule.ofList [(0, 0), (800000, 50), (1300000, 70), (2570000, 100), (5000000, 125), (10000000, 150)] }

-- provenance: property (well-formedness of the parameter record)
theorem ifi_valid : TaxKernel.Global.WealthTax.wf ifi = true := by decide

/-- CGI977 (2018-01-01 onward): "17 500 €-1,25 % P".
Keep the tariff and décote in basis-point units until final liquidation. -/
def decoteTicks (p : Int) : Int :=
  if 1300000 ≤ p ∧ p < 1400000 then pos (17500 * BP - 125 * p) else 0

/-- CGI974I, version2018-12-31, national2025/2026:
"Sont déductibles ... les dettes ... afférentes à des actifs imposables".
Debts on excluded financial/movable assets do not reduce taxable property.
Held official974.md and current DILA F563 (verified06March2026);
https://www.service-public.gouv.fr/particuliers/vosdroits/F563 .
Other974 conditions remain the existing statutory-debt input convention;
this helper changes only debts attached to kinds excluded from IFI. -/
def eligibleDebtAssets (as : List Asset) : List Asset :=
  as.map fun a => if ifi.exemptKinds.contains a.kind then { a with debt := 0 } else a

def ifiTicks (as : List Asset) : Int :=
  let p := ifi.base (eligibleDebtAssets as) -- CGI974I: debts attached to taxable assets only.
  pos (ifi.sched.ticks p - decoteTicks p)

/-- CGI1724 (2002-03-31 onward, both years): "arrondie à l'euro le plus proche";
"La fraction d'euro égale à 0,50 est comptée pour 1". -/
def ifiTax (as : List Asset) : Int := divR .halfUp (ifiTicks as) BP

def charges (g : CanonGlobal) : List Charge :=
  if g.entity == .company || !(g.assets.any (·.kind.isRealEstate)) then [] else
  [charge .wealth ifi.name (ifi.netWealth (eligibleDebtAssets g.assets)) (fun _ => ifi.base (eligibleDebtAssets g.assets)) (fun _ => ifiTax g.assets)
     (event := s!"1 January {g.year}") (statute := "CGI art. 964, 974 I (debts attached to taxable assets), 973 (30 % résidence principale), 977 (tarif, décote); CGI964: net taxable wealth strictly above EUR1300000; conditions at 1 January of the supplied year; CGI1724: final IFI rounded to nearest EUR, 0.50 up after tariff, decote and cap")]

/-- art. 973: the abatement for the résidence principale applies to one home, the entity's first `home`; any further
home counts as other real estate (in full). -/
def rpAssets (as : List Asset) : List Asset :=
  (as.foldl (fun (acc : List Asset × Bool) a =>
     if a.kind == .home then
       (if acc.2 then (acc.1 ++ [{ a with kind := .realEstate }], true) else (acc.1 ++ [a], true))
     else (acc.1 ++ [a], acc.2)) ([], false)).1

/-- art. 979 I: reduced by the excess of (IFI + taxes on the income) over 75 % of the income. -/
def ifiCap : WealthTax := { ifi with capBp := some 7500 }

-- provenance: property (well-formedness of the parameter record)
theorem ifiCap_valid : TaxKernel.Global.WealthTax.wf ifiCap = true := by decide

/-- The cap's inputs from the 1.x line: (income tax + CSG/CRDS on wages, rni). -/
def capInputs (args : List String) (g : CanonGlobal) : Int × Int :=
  let j := pitLine args g.household.raw
  let d := match j.getObjVal? TaxKernel.K.«detail».name with | .ok x => x | _ => Lean.Json.null
  (jsonIncomeTax j + TaxKernel.K.«csgCrdsWages».int d, TaxKernel.K.«rni».int d)

/-- CGI979 I (2018-12-31 onward, both rule years): "domicile fiscal en France";
"au titre des revenus et produits de l'année précédente". These are supplied
statutory aggregates, including the adjustments in CGI979 I-II. Fiscal domicile
is at 1 January (CGI964). Zero income/tax is meaningful; absence selects the
existing current-year convention. Source versions, hashes, full French text and
conditions: owners/FR/IFI_PRIOR_SOURCES.md. -/
def hasIfiCapFacts (g : CanonGlobal) : Bool :=
  g.entity != .company && (g.year == 2025 || g.year == 2026) &&
    ["frIfiTaxDomicileCountry", "frIfiIncomeYear", "frIfiPriorYearNetWorldwideIncome",
     "frIfiPriorYearIncomeTaxes"].any (fun key => (g.raw.getObjVal? key).toOption.isSome)

def statedCapInputs (g : CanonGlobal) : Option (Int × Int) :=
  match (g.raw.getObjValAs? String "frIfiTaxDomicileCountry").toOption,
    (g.raw.getObjValAs? Int "frIfiIncomeYear").toOption,
    (g.raw.getObjValAs? Int "frIfiPriorYearNetWorldwideIncome").toOption,
    (g.raw.getObjValAs? Int "frIfiPriorYearIncomeTaxes").toOption with
  | some domicile, some incomeYear, some income, some taxes =>
    if domicile != "FR" || incomeYear + 1 != Int.ofNat g.year || taxes < 0 then none
    else some (taxes, income)
  | _, _, _, _ => none

def ifiCapped (args : List String) (g : CanonGlobal) : Int :=
  let (t, inc) := if hasIfiCapFacts g then (statedCapInputs g).getD (0, 0) else capInputs args g
  -- CGI979 (2018-12-31 onward): "75 % du total des revenus mondiaux".
  -- Use supplied prior-year facts when complete; otherwise the diagnosed legacy path.
  -- Do not truncate the percentage
  -- or the uncapped amount before the single CGI1724 final rounding.
  divR .halfUp (min (ifiTicks (rpAssets g.assets)) (pos (ifiCap.capBp.getD 0 * pos inc - BP * t))) BP

def chargesCapped (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company || !(g.assets.any (·.kind.isRealEstate)) ||
    (hasIfiCapFacts g && (statedCapInputs g).isNone) then [] else
  [charge .wealth ifi.name (ifi.netWealth (eligibleDebtAssets (rpAssets g.assets))) (fun _ => ifi.base (eligibleDebtAssets (rpAssets g.assets))) (fun _ => ifiCapped args g)
     (event := s!"1 January {g.year}") (statute := "CGI art. 964, 974 I (debts attached to taxable assets), 973 (30 % résidence principale, one home), 977 (tarif, décote), 979 (plafonnement 75 %); CGI964: net taxable wealth strictly above EUR1300000; conditions at 1 January of the supplied year; CGI1724: final IFI rounded to nearest EUR, 0.50 up after tariff, decote and cap" ++
       (if hasIfiCapFacts g then "; CGI979 I-II: French fiscal domicile at 1 January; supplied prior-year worldwide income and taxes due on that income, after statutory adjustments" else ""))]

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "4200 IFI", covers := [.wealth],
     run := fun args g prev =>
       chargesCapped args g }]

def absent : List Absent :=
  []

def notes : List String := ["FR 4200: IFI on real estate"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.assets.any (·.kind.isRealEstate) then
    if hasIfiCapFacts g then
      ["IFI: the household is one foyer; shares of real-estate companies (art. 965 2°) and exempt business property (art. 975) not modelled; the first home is the résidence principale; territorial/new-resident asset rules, debt restrictions, donation and foreign-IFI credits are not determined here",
       if (statedCapInputs g).isSome then
         "IFI CGI979: cap uses supplied income and taxes due on the previous year's income; professional costs, permitted deficits, exempt income, capital gains, controlled-company adjustments, foreign-tax credits/withholdings and foyer allocation must already be reflected in those statutory aggregates"
       else "IFI unassessed: supplied cap facts require French fiscal domicile at 1 January, income year equal to IFI year minus one, integer worldwide net income and nonnegative integer taxes due on that income; a missing charge is not a tax exemption; nonresident territorial assessment is not represented"]
    else ["IFI: the household is one foyer; shares of real-estate companies (art. 965 2°) and exempt business property (art. 975) not modelled; the first home is the résidence principale; the art. 979 cap reads the entity's own year (not the previous year), income tax + CSG/CRDS on wages"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ifiTax [{ kind := .realEstate, value := 1299999 }] == 0
#guard ifiTax [{ kind := .realEstate, value := 1300000 }] == 0
#guard ifiTax [{ kind := .realEstate, value := 1300001 }] == 1250
-- 1 350 000 €: 2 500 + 350 = 2 850 less the décote 17 500 - 16 875 = 625
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ifiTax [{ kind := .realEstate, value := 1350000 }] == 2225
#guard ifiTax [{ kind := .realEstate, value := 1300026 }] == 1251
#guard ifiTax [{ kind := .realEstate, value := 1399999 }] == 3200
#guard ifiTax [{ kind := .realEstate, value := 3000000 }] == 2500 + 8890 + 4300
#guard ifiTax [{ kind := .home, value := 1800000 }] == 0
#guard ifiTax [{ kind := .listedShares, value := 9000000 }] == 0
-- art. 973: one résidence principale (1 800 000 x 70 % + 1 000 000 = 2 260 000: 2 500 + 6 720)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ifiTax (rpAssets [{ kind := .home, value := 1800000 }, { kind := .home, value := 1000000 }]) == 9220
-- art. 979: IFI 10 000, taxes 0, income 10 000: reduced by 10 000 - 7 500
#guard ifiCap.capped 10000 0 10000 == 7500
#guard ifiCap.capped 10000 5000 100000 == 10000
#guard ifiCap.capped 10000 9000 10000 == 0

end FrGlobal.Wealth

-- B6 statute tests: begin (euros, IFI; expected values by arithmetic from the anchored décote (FrGlobal/Anchors.lean) and the quoted CGI articles; not the model's output)
/- CGI art. 977: 0,5 % from 800 000 to 1 300 000, 0,7 % to 2 570 000; décote 17 500 - 1,25 % x P for P from 1 300 000 to
   1 400 000; art. 964: taxable above 1 300 000. Real estate (not the main home) worth 1 350 000: 2 500 + 350 = 2 850, less
   17 500 - 16 875 = 625: 2 225; 1 400 000: 2 500 + 700 = 3 200, no décote; 1 300 000: not taxable. -/
-- provenance: statute (CGI art. 977 décote, via anchor anchor_FrGlobal_Wealth_decoteTicks; art. 964)
#guard FrGlobal.Wealth.ifiTax [{ kind := .realEstate, value := 1350000 }] == 2225
#guard FrGlobal.Wealth.ifiTax [{ kind := .realEstate, value := 1400000 }] == 3200
#guard FrGlobal.Wealth.ifiTax [{ kind := .realEstate, value := 1300000 }] == 0
#guard FrGlobal.Wealth.ifiTicks [{ kind := .realEstate, value := 1350000 }] == 2225 * 10000
-- B6 statute tests: end
