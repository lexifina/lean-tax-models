import ZmGlobal.Model
import ZmGlobal.Y2026.Consumption
import ZmGlobal.Y2026.Social
import ZmGlobal.Y2026.Pit

/-!
# Zambia: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

10, 11, 17, 18, 19, 21, archived copy).

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | changed: bands unchanged; employee NAPSA at the 2026 ceiling K37 236 (Y2026.Pit) | `Y2026.Pit` |
| 2200 NAPSA employer | changed: ceiling K37 236 a month | `Y2026.Social` |
| 5121 excise | changed: clear beer 40 % (Act No. 18 of 2025), wine/spirits 80 %, petrol K2.34 | `Y2026.Consumption` |
| VAT, CIT + non-resident WHT, PTT, dividend WHT | unchanged: Acts 17, 19, 21 of 2025 read | |
| SDL, NHIMA, road tax, customs (as first built; see summary.json years.2026) | unknown | |
-/

namespace ZmGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def y26StaticRaw (j : Lean.Json) : Lean.Json :=
  match Lean.Json.parse ((j.compress.replace "\"year\":2026" "\"year\":2025").replace "\"date\":\"2026-" "\"date\":\"2025-") with
  | .ok r => r
  | .error _ => j

def y26StaticInput (g : CanonGlobal) : CanonGlobal :=
  { g with year := 2025, raw := y26StaticRaw g.raw, household := { g.household with year := 2025, raw := y26StaticRaw g.household.raw } }

def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 Value Added Tax" =>
    .same "VAT Act Cap. 331 standard rate 16 %: VAT (Amendment) Act No. 19 of 2025 (in operation 1.1.2026) amends only s. 19 (remission of irrecoverable tax); Acts of 2026 Nos. 1-74 list no Income Tax, VAT, Customs and Excise or Property Transfer Tax amendment (Nos. 34, 35 not fetched) (parliament.gov.zm Acts of 2025 via copy of 2026-07-19/20260813; 2025 caps: B)"
  | "1200 Corporate income tax" =>
    .same "ITA Cap. 323 Charging Schedule para 3 (30 %) and para 6-7 non-resident rates (20 %) not amended by Income Tax (Amendment) (No. 2) Act No. 17 of 2025 (in operation 1.1.2026; it changes para 5 (e) rental turnover rates, adds 5 (m), deletes s. 82A (1) (g), whose text is not held); Acts of 2026 Nos. 1-74 list no Income Tax, VAT, Customs and Excise or Property Transfer Tax amendment (Nos. 34, 35 not fetched) (parliament.gov.zm Acts of 2025 via copy of 2026-07-19/20260813: B)"
  | "4400 Property Transfer Tax on land and buildings (5 % of the realised value, charged on the transferor)" =>
    .same "Property Transfer Tax Act Cap. 340 rate 5 %: Property Transfer Tax (Amendment) Act No. 21 of 2025 (in operation 1.1.2026) amends only s. 5 (2B) and s. 6 (1) (h); Acts of 2026 Nos. 1-74 list no Income Tax, VAT, Customs and Excise or Property Transfer Tax amendment (Nos. 34, 35 not fetched) (parliament.gov.zm Acts of 2025 via copy of 2026-07-19/20260813: B)"
  | "1100 Withholding tax on dividends received by resident individuals (15 %, final)" =>
    .same "ITA Cap. 323 Charging Schedule dividend rate 15 % not amended by Act No. 17 of 2025 (in operation 1.1.2026); Acts of 2026 Nos. 1-74 list no Income Tax, VAT, Customs and Excise or Property Transfer Tax amendment (Nos. 34, 35 not fetched) (parliament.gov.zm Acts of 2025 via copy of 2026-07-19/20260813: B)"
  | "5121 Excise duty (Customs and Excise Act, Second Schedule)" => .replace ZmGlobal.Y2026.exciseFamilies26
  | "5200 Carbon emission surtax on motor vehicles (annual, by engine capacity)" =>
    .same "Customs and Excise (Amendment) Act No. 25 of 2022 schedule (fee units by engine capacity) not touched by Acts No. 11 of 2025 (19.8.2025) and No. 18 of 2025 (30.12.2025, for 2026: import surtax and duty rows only); fee unit K0.40 (SI 25 of 2024), no later fee-unit SI held (zm 12)"
  | "3000 Skills Development Levy (0,5 % of gross emoluments)" =>
    .same "Skills Development Levy Act: no amendment among the 2025-26 Acts screened"
  | "2200 NAPSA employer contribution (5 % up to the 2025 ceiling K34 164 a month)" => .replace [ZmGlobal.Y2026.napsa26]
  | "2200 National Health Insurance contribution, employer share (1 % of basic salary)" =>
    .same "ZambiaLII (Laws.Africa point-in-time database) lists the National Health Insurance Act No. 2 of 2018 and the General Regulations SI 63 of 2019 each with only their original expression (2018-04-11, 2019-09-20) and no amending Act or SI under \"health insurance\" (read 23.11.2026; the act pages them ..."
  | "5200 Motor vehicle licence tax ('road tax': private motor cars by net weight, motor-cycles; in fee units)" => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"
  | "5123 customs import duties" => .replace ((ZmGlobal.model.families.filter (·.name == "5123 customs import duties")).map fun f =>
      { f with run := fun a g p => (f.run a (y26StaticInput g) p).map fun ch =>
          { ch with statute := ch.statute ++ "; carried forward, 2026 unverified; excluded2025 family retained with2025 calendar input" } })
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => (ZmGlobal.Y2026.Pit.k26.computeWith args c).toJson)
      ("ITA Cap. 323 Charging Schedule para 2 (1) individual bands (0 % to 61,200; 20 % to 85,200; 30 % to 110,400; 37 % above) not amended by Income Tax (Amendment) (No. 2) Act No. 17 of 2025 (assent 23.12.2025, in operation 1.1.2026) or Act No. 10 of 2025; Acts of 2026 Nos. 1-74 list no Income Tax, VAT, Customs and Excise or Property Transfer Tax amendment (Nos. 34, 35 not fetched) (parliament.gov.zm Acts of 2025 via copy of 2026-07-19/20260813: A); NAPSA employee 5 % kept with the 2025 ceiling K34,164 a month (2026 ceiling notice not read, flagged: B); charge year = calendar 2026" ++ "; 2026 employee NAPSA ceiling K37 236 a month (B: PaySpace, Sage, PwC, secondary; Y2026/Pit.lean)"),
    families := familyYear,
    absent := [{ oecd := .wealth, why := "PwC Zambia individual other taxes (Last reviewed 24.7.2026): Zambia does not have a net wealth/net worth tax (not levied in 2026, as in 2025); the only property tax is the property transfer tax." }],
    notes := ["Zambia 2026: kernel 2.10.0 dated model; family statuses in ZmGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => ZmGlobal.Y2026.exciseNotes26 g ++ ZmGlobal.corporateNotes g
      ++ vehicleTaxUnknown "Carbon emission surtax on motor vehicles (annual, by engine capacity)" ZmGlobal.carbonTaxes g }

def model : GlobalModel := ZmGlobal.model.forYear plan

#guard (ZmGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end ZmGlobal.Y2026

namespace ZmGlobal
open TaxKernel TaxKernel.Global

/-- Zambia with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end ZmGlobal
