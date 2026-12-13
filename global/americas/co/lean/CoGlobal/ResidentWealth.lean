import CoGlobal.Property
import CoGlobal.Y2026.Property
import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead
import CoGlobal.FamilyIds

/-! # Primary-home net exclusion, 2025 and 2026
ET295-3/par1: "valor patrimonial neto ... multiplicar ... patrimonio líquido
por el patrimonio bruto a primero (1) de enero". The declared primary home's
gross statutory value is at most "doce mil (12.000) UVT", so cap placement
does not change the result. Current ET294-3/296-3 and official DIAN Concept6365
of29May2023, source words/version/URL/hash: owners/CO/FIXES.md candidate9.
The confirmation establishes a resident natural person, ONE taxpayer's complete
January1 statutory assets/debts and ONE actual primary home within the limit.
Other valuation/ownership/residence facts are not inferred. Larger homes,
multiple primary-home records and other taxpayers require separate review.
Exact rational tariff precedes the existing whole-peso DOWN wealth convention;
ledger base alone is displayed in integer COP. Declaration/payment approximation
is not certified. Both year UVTs were read in their official annual resolutions.
Registry record access: household flag takes precedence
over legacy root when present, including false; legal scope is unchanged.
See owners/CO/FIXES.md candidate11.
-/
namespace CoGlobal.ResidentWealth
open TaxKernel TaxKernel.Global Lean

def uvt (year : Nat) : Int := if year == 2026 then 52374 else 49799
/-- Present record flag, including false, precedes legacy root; absence is compatible. -/
def confirmed (g : CanonGlobal) : Bool :=
  let recordJ := g.household.raw
  if (recordJ.getObjVal? TaxKernel.K.«coResidentWealthHomeWithinLimitConfirmed».name).toOption.isSome then
    TaxKernel.K.«coResidentWealthHomeWithinLimitConfirmed».bool recordJ
  else TaxKernel.K.«coResidentWealthHomeWithinLimitConfirmed».bool g.raw

def selected (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) && g.entity != .company &&
    confirmed g
def gross (g : CanonGlobal) : Int := sumInts (g.assets.map (·.statutoryValue))
def debts (g : CanonGlobal) : Int := sumInts (g.assets.map (·.debt))
def net (g : CanonGlobal) : Int := gross g - debts g
def homes (g : CanonGlobal) : List Asset := g.assets.filter (fun a => a.kind == .home)
def home (g : CanonGlobal) : Int := sumInts ((homes g).map (·.statutoryValue))
def known (g : CanonGlobal) : Bool :=
  (homes g).length == 1 && home g > 0 && home g <= 12000 * uvt g.year &&
    gross g > 0 && net g >= 0 &&
    g.assets.all (fun a => a.statutoryValue >= 0 && a.debt >= 0)
def baseNumerator (g : CanonGlobal) : Int := net g * (gross g - home g)

def due (g : CanonGlobal) : Int :=
  if net g < 72000 * uvt g.year then 0 else
  let scaled := baseNumerator g
  let unit := uvt g.year * gross g
  let ticks := if scaled <= 72000 * unit then 0
    else if scaled <= 122000 * unit then (scaled - 72000 * unit) * 50
    else if scaled <= 239000 * unit then (scaled - 122000 * unit) * 100 + 250 * unit * BP
    else (scaled - 239000 * unit) * 150 + 1420 * unit * BP
  divR .down ticks (BP * gross g)

def family (f : Family) : Family :=
  { f with run := fun args g taxes =>
      if !selected g then f.run args g taxes else
      if !known g then [] else
      [charge .wealth "Impuesto al patrimonio" (net g)
        (fun _ => divR .down (baseNumerator g) (gross g)) (fun _ => due g)
        (event := "1 January " ++ toString g.year)
        (statute := "ET294-3/295-3 par1/296-3; confirmed resident one-taxpayer January1 pool and one primary home <=12000UVT; home exclusion uses net/gross ratio, entry net72000UVT before exclusion; current-year UVT and exact rational tariff, whole-peso DOWN; official sources/conditions owners/CO/FIXES.md")] }

def notes (g : CanonGlobal) : List String :=
  if !selected g then [] else
  if !known g then
    ["4200 uncomputed: declared resident primary-home profile requires one January1 primary home with positive statutory value <=12000 current-year UVT, complete nonnegative asset/debt values and nonnegative net wealth. Larger/multiple homes need separate source review."]
  else
    ["Resident wealth: declared one-taxpayer January1 statutory pool and primary home within12000UVT; net/gross home exclusion, exact rational tariff and existing whole-peso DOWN convention. Ownership/valuation qualification and declaration/payment approximation are not inferred."]

def wrap (m : GlobalModel) : GlobalModel :=
  if m.year != 2025 && m.year != 2026 then m else
  let families := m.families.map (fun f => if (f.id == some CoGlobal.FamilyIds.fam4200ImpuestoAlPatrimonio) then family f else f)
  let unsupported := fun args g => m.unsupported args g ++ notes g
  { m with families, unsupported }

end CoGlobal.ResidentWealth
