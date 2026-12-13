import RuGlobal.HouseholdConcepts
import RuGlobal.LossLimit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! Code217(17.2),210(6)(8): relief does not extend to the annual base
«превышающей50миллионов рублей». Both2025/2026; per taxpayer.
Source/year/conditions: owners/RU/SHARE_ANNUAL_LIMIT_SOURCE.md.
This restricts the inherited unlisted-share exemption, without certifying
eligibility below the ceiling. No generated classifier is changed. -/
namespace RuGlobal.ShareAnnualLimit
open TaxKernel TaxKernel.Global Lean
open RuGlobal.HouseholdConcepts

def scope (g : CanonGlobal) : Bool :=
  let h := g.household
  let hj := g.raw.getObjValD TaxKernel.K.«household».name
  g.entity != .company && (g.year == 2025 || g.year == 2026) &&
    !g.disposals.isEmpty && g.incomes.isEmpty && g.assets.isEmpty && g.transfers.isEmpty &&
    (h.interest == 0 && h.dividends == 0 && h.capitalGains == 0 && h.rentalIncome == 0 &&
      h.pensionContributions == 0) &&
    h.adults.all (fun a => a.pension == 0 && a.selfEmployment == 0) &&
    ["incomes", "assets", "transfers"].all (RuGlobal.LossLimit.optionalEmpty g.raw) &&
    ["securitiesTrades", "gambling"].all (RuGlobal.LossLimit.optionalEmpty hj) &&
    ["childInvestmentIncome", "otherIncome", "interest", "dividends", "capitalGains",
      "rentalIncome", "pensionContributions"].all (RuGlobal.LossLimit.optionalZero hj) &&
    (!TaxKernel.K.«company».has g.raw || g.raw.getObjValD TaxKernel.K.«company».name == Json.mkObj []) &&
    g.disposals.all (fun d => d.kind == .unlistedShares && 60 < d.heldMonths && !d.listed &&
      d.person < h.adults.length && d.gain >= 0 && d.cost >= 0 && d.costs >= 0 && d.indexBp == 10000)

def excess (g : CanonGlobal) (person : Nat) : Int :=
  pos ((g.disposals.filter (fun d => d.person == person)).foldl (fun s d => s + d.gain) 0 - 50000000)

def tax (base : Int) : Int :=
  divR .halfUp (13 * min (pos base) 2400000 + 15 * pos (base - 2400000)) 100

def people (g : CanonGlobal) : List Nat := (g.disposals.map (·.person)).eraseDups

def charges (g : CanonGlobal) : List Charge :=
  if !scope g then [] else
  (people g).filterMap fun i =>
    let b := excess g i
    if b <= 0 then none else
    some (flatCharge .pit "НДФЛ: годовое ограничение освобождения доходов от акций" (tax b)
      (event := s!"disposals annual share limit adult {i + 1}") (onDisposal := true) (base := b)
      (statute := "НК РФ ст.217(17.2),210(6)(8),216,224(1.1),225(1.1),52(6);2025/2026: часть годовой базы свыше50000000рублей;13%до2400000рублей,15%свыше;полные рубли"))

def notes (g : CanonGlobal) : List String :=
  if scope g && (people g).any (fun i => excess g i > 0) then
    ["1100 Annual share-relief ceiling applied separately per taxpayer to the stated nonnegative long-held unlisted-share gains. Existing relief eligibility below the ceiling is not certified; issuer, property-composition, status and tacking conditions and mixed investment-base reconciliation remain unresolved (grade C)"]
  else []

def family : Family :=
  { name := "1100 Годовое ограничение освобождения доходов от акций", covers := [.pit], run := fun _ g _ => charges g }

def model (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families ++ [family],
    unsupported := fun args g => m.unsupported args g ++ notes g }

def dated (d : DatedModel) : DatedModel :=
  { d with base := model d.base, years := d.years.map model }
end RuGlobal.ShareAnnualLimit
