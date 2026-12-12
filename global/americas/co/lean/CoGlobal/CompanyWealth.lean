import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! # Domestic declaring company wealth, 2026

Decree173/2026 arts1-4 as amended by Decree240/2026 arts15-18;
current ET292-3(6),294-3,296-3. Source URLs, hashes, original Spanish,
version dates and all conditions: owners/CO/FIXES.md candidate8.
"primero (1) de marzo de 2026"; "igual o superior ... (200.000) UVT";
"0,50%" and named financial/extraction classes "1,6%".
2026 UVT52374: official DIAN Resolution000238/2025 art1.

coCompanyWealth2026ScopeConfirmed asserts a domestic resident declaring
corporation, no health/State-intervention/domiciliary-utility exemption,
no special cooperative/reserve/fund/guild/nonprofit base or liquidation
on29April2026, and no relevant February25-March1 demerger. The declared
March1 net precedes exclusions; the declared final base includes all
required art4 exclusions, statutory valuation and net-asset ratios.
Under this complete confirmation, omitted numeric values declare zero.
Neither generic company assets nor profit establish these facts.
Foreign PE March31, special bases, instalment collection and the affected
AutoA533/2026 classes need separate facts. No wealth deduction or credit
is applied to corporate income tax (Decree240 art18).
-/
namespace CoGlobal.CompanyWealth
open TaxKernel TaxKernel.Global Lean

def co (g : CanonGlobal) : Json := g.raw.getObjValD TaxKernel.K.«company».name
def selected (g : CanonGlobal) : Bool :=
  g.year == 2026 && g.entity == .company &&
    TaxKernel.K.«coCompanyWealth2026ScopeConfirmed».bool (co g)

def rate (g : CanonGlobal) : Option Int :=
  match TaxKernel.K.«coCompanyWealthSector2026».str (co g) with
  | "ordinary" => some 50
  | "financial" => some 160
  | "extraction" =>
    if ["0510", "0520", "0610"].contains (TaxKernel.K.«coCompanyWealthExtractionCode2026».str (co g))
    then some 160 else none
  | _ => none

def net (g : CanonGlobal) : Int := TaxKernel.K.«coCompanyWealthNet2026».int (co g)
def finalBase (g : CanonGlobal) : Int := TaxKernel.K.«coCompanyWealthBase2026».int (co g)
def validBase (g : CanonGlobal) : Bool :=
  net g >= 0 && finalBase g >= 0 && finalBase g <= net g

def family : Family :=
  { name := "4200 domestic declaring company wealth 2026", covers := [.wealth],
    run := fun _ g _ =>
      if !selected g || !validBase g then [] else
      match rate g with
      | none => []
      | some bp =>
        [charge .wealth "Impuesto al patrimonio de personas juridicas 2026" (net g)
          (fun _ => finalBase g)
          (fun _ => if net g < 200000 * 52374 then 0 else divR .down (finalBase g * bp) BP)
          (event := "1 March 2026")
          (statute := "Decree173/2026 arts1-4; Decree240/2026 arts15-18; ET292-3(6)/294-3/296-3; domestic confirmed scope, March1 net >=200000UVT, final base after statutory exclusions; ordinary0.50%, named financial/extraction1.6%; UVT2026=52374; official sources/conditions owners/CO/FIXES.md")] }

def notes (g : CanonGlobal) : List String :=
  if !selected g then [] else
  if (rate g).isNone || !validBase g then
    ["4200 uncomputed: confirmed domestic company wealth2026 requires a stated ordinary/financial/extraction statutory class, valid extraction CIIU when applicable, and nonnegative March1 net/final base with base<=net."]
  else
    ["Company wealth2026: declared domestic taxpayer scope and statutory March1 net/final base; excluded taxpayer classes, demerger reconstruction, valuation/certification and instalment collection are not inferred. No corporate income-tax deduction or credit."]

def wrap (m : GlobalModel) : GlobalModel :=
  if m.year != "2026" then m else
  let families := m.families ++ [family]
  let unsupported := fun args g => m.unsupported args g ++ notes g
  { m with families, unsupported }

end CoGlobal.CompanyWealth
