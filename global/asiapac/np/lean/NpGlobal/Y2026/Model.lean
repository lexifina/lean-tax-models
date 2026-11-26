import NpGlobal.Model
import NpGlobal.Y2026.Dated
import NpGlobal.Y2026.Capital
import NpGlobal.Y2026.Consumption

/-!
# Nepal: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| PIT (1.x) | unchanged (FY 2082/83 = consolidation to FA 2082) | was unknown (FY 2082/83 bands not settled in np.json) |
| 1200 corporate + withholding, 1100 capital income | unchanged (FY 2082/83) |
| 5111 VAT, 1100 share gains | unchanged to 2026-07-16, C after (dated) | `Y2026.Dated` |
| employer, customs | unknown |
-/

namespace NpGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def y26StaticRaw (j : Lean.Json) : Lean.Json :=
  match Lean.Json.parse ((j.compress.replace "\"year\":2026" "\"year\":2025").replace "\"date\":\"2026-" "\"date\":\"2025-") with
  | .ok r => r
  | .error _ => j

def y26StaticInput (g : CanonGlobal) : CanonGlobal :=
  { g with year := 2025, raw := y26StaticRaw g.raw, household := { g.household with year := 2025, raw := y26StaticRaw g.household.raw } }

/-- Read Finance Act2083 art1(2)/56(16): immediate schedule substitution on publication.
Gazette first page Asar30,2083; current official IRD calendar lists Asar1 June15,
Shrawan1 July17, so publication is14July2026. Annual fiscal periods remain separate. -/
def exciseRules26 : List ExciseRule :=
  NpGlobal.Excise.rules.map fun r => { r with
    validFrom := if r.validFrom == "2026-07-17" then "2026-07-14" else r.validFrom
    validTo := if r.validTo == "2026-07-17" then "2026-07-14" else r.validTo
    statute := (r.statute.replace "from 17.7.2026; gazette scan, OCR" "from 14.7.2026; actual gazette images1/2/109/121 read and official IRD calendar").replace "17.7.2025-16.7.2026" "17.7.2025-13.7.2026; old2082 dates/rates retained, 2026 unverified" }

def exciseFamily26 : Family :=
  { exciseRuleFamily "Excise duty" exciseRules26 with
    run := fun _ g _ => (exciseRuleCharges exciseRules26 g).filter (0 < ·.base) ++ NpGlobal.Excise.grapeWineCharges g }

def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 corporate income tax and withholding" =>
    .same "FY 2082/83: ITA Schedule 1 s. 2 (1) 25 %, (2) 30 % and s. 88 non-resident rates as in the IRD consolidation to FA 2082 the 2025 build read"
  | "1100 capital income (final/schedular)" =>
    .same "FY 2082/83: ITA s. 88 (1) final TDS as consolidated to FA 2082 (last amended FA 2080; B)"
  | "5111 Value added tax" => .replace [ConsumptionRead.family]
  | "1100 capital gains" => .replace [CapitalRead.family]
  | "5121 Excise duty" => .replace [exciseFamily26]
  | "2200 employer social contributions" => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"
  | "5123 customs import duty (WTO IDB 2025)" => .replace ((NpGlobal.model.families.filter (·.name == "5123 customs import duty (WTO IDB 2025)")).map fun f =>
      { f with run := fun a g p => (f.run a (y26StaticInput g) p).map fun ch =>
          { ch with statute := ch.statute ++ "; carried forward, 2026 unverified; excluded2025 family retained with2025 calendar input" } })
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "Income Tax Act 2058 consolidated to the Finance Act 2082 (the 1.x text; every provision used last changed by FA 2080 or earlier): Schedule 1 para 1 bands, SST 1 %, ss. 12, 63 caps and ss. 88, 92 rates of FY 2082/83 equal the 1.x",
    families := familyYear,
    absent := [],
    notes := ["Nepal 2026: kernel 2.10.0 dated model; family statuses in NpGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => NpGlobal.Y2026.notes26 g ++ NpGlobal.Excise.unsupported g ++ CapitalRead.notes g ++ ConsumptionRead.notes g }

def model : GlobalModel := NpGlobal.model.forYear plan

#guard (NpGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end NpGlobal.Y2026

namespace NpGlobal
open TaxKernel TaxKernel.Global

/-- Nepal with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end NpGlobal
