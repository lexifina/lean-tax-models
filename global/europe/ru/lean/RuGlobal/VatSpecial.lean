import RuGlobal.Y2026.Consumption
import RuGlobal.FamilyIds

/- National company VAT on the stated continuing simplified regime,2025/2026.
TaxCode145(1),(5),164(8),(9),170(2)(8),346.12(2);176-FZart8(11.1).
Official FNS VAT page version20.11.2026 publishes the2026coefficient1.090:
https://www.nalog.gov.ru/rn77/taxation/taxes/nds/ .
Original quotes, hashes, year-specific limits and every condition:
global/owners/RU/VAT_SPECIAL_SOURCE.md.
Only ordinary domestic supplies, final statutory incomes and an established
continuing election/status are represented. Crossing months, entry/cessation,
invoice kopecks, period rounding and credit restoration are not reconstructed.
-/
namespace RuGlobal.VatSpecial
open TaxKernel TaxKernel.Global

def ordinary (g : CanonGlobal) : Bool :=
  g.entity == .company && !g.company.sales.isEmpty &&
    (g.company.sales ++ g.company.inputs).all
      (fun s => s.good == .other && !s.exported && decide (s.net >= 0))

def exemptionLimit (y : Nat) : Int := if y == 2026 then 20000000 else 60000000

def special26 (g : CanonGlobal) : Bool :=
  let prior := Consumption.vatIncome g "vatPriorYearIncome"
  let current := Consumption.vatIncome g "vatCurrentYearIncome"
  let mode := Consumption.vatMode g
  g.year == 2026 && ordinary g && prior >= 0 && current >= 0 &&
    (if mode == "exemptSimplified" then prior <= 20000000 && current <= 20000000 else
      prior > 20000000 &&
        (if mode == "simplified5" then prior <= 250000000 && current <= 272500000 else
          mode == "simplified7" && prior <= 450000000 && current <= 490500000))

def ordinaryFromPrior (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) && ordinary g &&
    Consumption.vatMode g == "exemptSimplified" &&
    Consumption.vatIncome g "vatPriorYearIncome" > exemptionLimit g.year &&
    Consumption.vatIncome g "vatCurrentYearIncome" >= 0

def active (g : CanonGlobal) : Bool := special26 g || ordinaryFromPrior g

def replacement (g : CanonGlobal) : Charge :=
  let v := if g.year == 2026 then Y2026.Consumption.vat26 else Consumption.vat
  let normal := ordinaryFromPrior g
  let rate := if Consumption.vatMode g == "exemptSimplified" then 0
    else if Consumption.vatMode g == "simplified5" then 500 else 700
  let due := if normal then v.outputTax g.company.sales - v.inputTax g.company.inputs
    else isum (g.company.sales.map (fun s => divR .down (s.net * rate) BP))
  charge .vat v.name (isum (g.company.sales.map (·.net))) id (fun _ => due)
    (eventTag := some .supplies) (bearer := .consumer)
    (statute := if normal then
      "TaxCode145(1),(5),164(3): prior statutory income exceeds the simplified exemption limit; ordinary domestic VAT with the year's standard rate, no special-rate election stated"
    else "TaxCode145(1),(5),164(8),(9),170(2)(8),346.12(2);2026exemption20m,current5%/7%incomeceilings272.5m/490.5m(FNS20.11.2026coefficient1.090);prior2025profile250m/450m;noinputVATdeduction")

def wrapFamily (f : Family) : Family :=
  if f.id != some RuGlobal.FamilyIds.fam5111 then f else
    { f with run := fun args g prev =>
        let original := f.run args g prev
        if !active g then original else
          original.filter (fun c => !(c.oecd == .vat && c.isEvent .supplies)) ++ [replacement g] }

def wrap (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families.map wrapFamily
    unsupported := fun args g =>
      let prior := m.unsupported args g
      if active g then
        prior.filter (fun s => !(s.startsWith "exemption of ст. 145") &&
          !(s.startsWith "5111 grade C: valid2025 vatRegime")) ++
        ["5111 company VAT: continuing regime/election and final statutory income are supplied facts; ordinary domestic supplies only. Threshold-crossing periods, entry/cessation, special supplies, invoice kopecks and period rounding, documentation for ordinary input credits and restoration are not reconstructed."]
      else if g.year == 2026 && ordinary g && Consumption.vatMode g != "" then
        prior ++ ["5111 company VAT: stated special regime is outside the supported continuing profile; retained ordinary output does not resolve its eligibility or transition period."]
      else prior }

def dated (dm : DatedModel) : DatedModel :=
  { dm with base := wrap dm.base, years := dm.years.map wrap }
end RuGlobal.VatSpecial
