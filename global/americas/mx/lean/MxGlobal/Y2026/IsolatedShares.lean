import MxGlobal.Y2026.Capital
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Mexico 2026: isolated ordinary unlisted-share annual income
Read LISR arts. 119-120, 121 and 126 in held official Chamber text; DOF
28-12-2025 note5777219, Anexo8 C.II, annual2026 rows read26-11-2026.
The ordinary isolated gain is not employment income: no wage subsidy or IMSS
is introduced. General regime, one adult, no other income/deductions, current-year
art120III(a) rate. Cost, elections, loss relief and holding-period detail remain qualified.
-/
namespace MxGlobal.Y2026.IsolatedShares
open TaxKernel TaxKernel.Global

/-- Annual art152 rows, cents: official Anexo8 C.II, not monthly rows multiplied by12. -/
def annualRows : List MxTax26.Row := [
  ⟨1, 0, 192⟩, ⟨1013512, 19459, 640⟩, ⟨8602212, 505137, 1088⟩,
  ⟨15117620, 1214013, 1600⟩, ⟨17573567, 1606964, 1792⟩,
  ⟨21040370, 2228214, 2136⟩, ⟨42435398, 6798192, 2352⟩,
  ⟨66884015, 12548507, 3000⟩, ⟨127692599, 30791081, 3200⟩,
  ⟨170256798, 44411623, 3400⟩, ⟨510770393, 160186246, 3500⟩]

def noIncomeFields (j : Lean.Json) : Bool :=
  ["wages", "selfEmployment", "pension", "bankInterest", "interest", "dividends",
   "rentalIncome", "capitalGains", "charitable", "donations", "ppr"].all fun key => intField j key == 0

def inScope (g : CanonGlobal) : Bool :=
  let j := (TaxKernel.K.«adults».arr g.household.raw).getD 0 Lean.Json.null
  g.year == 2026 && g.entity != .company && g.household.adults.length == 1
  && g.household.adults.all (fun a => a.wages == 0 && a.selfEmployment == 0 && a.pension == 0)
  && noIncomeFields g.household.raw && noIncomeFields j
  && (TaxKernel.K.«monthly@list».arr j).isEmpty && (TaxKernel.K.«wageMonths».arr j).isEmpty
  && TaxKernel.K.«regime».str j TaxKernel.K.«general».name == "general"
  && TaxKernel.K.«regime».str g.household.raw TaxKernel.K.«general».name == "general"
  && g.incomes.isEmpty && !g.disposals.isEmpty
  && g.disposals.all (fun d => d.kind == .unlistedShares && 0 <= d.gain)

def amounts (g : CanonGlobal) : Int × Int :=
  let parts := g.disposals.map fun d =>
    let years : Int := max 1 (min 20 ((d.heldMonths : Int) / 12))
    let gain := pos d.gain
    (gain / years, gain - gain / years)
  (isum (parts.map Prod.fst), isum (parts.map Prod.snd))

/-- Art120 I-III(a): ordinary tariff on A, N at tariff(A)/A; aggregate cents then whole currency. -/
def tax (a n : Int) : Int :=
  if a <= 0 then 0 else
  let ticks := MxTax26.tarifaTicks annualRows (MxTax26.cts a)
  let accCents := divR .halfUp ticks BP
  let nonAccCents := divR .halfUp (MxTax26.cts n * ticks) (BP * MxTax26.cts a)
  MxTax26.cffPesos (accCents + nonAccCents)

def evidence : String := "LISR arts119-120I-III(a), read held official Chamber text, and DOF28-12-2025 note5777219 Anexo8C.II annual2026 table, read26-11-2026: isolated ordinary unlisted-share gain, current-year tariff rate. No employment subsidy or IMSS on synthetic gain. The unchanged2025 model adds gains to wages and is a known accuracy limitation; cross-key saving is not established by that reference. Declared indexed costs/expenses and positive gains assumed; loss relief, special share-cost rules arts22-24, exact holding dates/years, five-year-rate election, prior instalments and mixed income not verified. Whole-currency cent rounding retained as represented convention."

def charges (g : CanonGlobal) : List Charge :=
  let (a, n) := amounts g
  if a + n <= 0 then [] else
  [flatCharge .pit "ISR por enajenación de acciones no cotizadas (art. 120)"
    (tax a n) (base := a + n) (event := "disposals of unlisted shares") (statute := evidence)]
end MxGlobal.Y2026.IsolatedShares
