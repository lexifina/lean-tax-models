import ByGlobal.Model
import TaxKernel.Global2
import ByGlobal.Y2026.Other
import ByGlobal.Y2026.PitLine
import ByGlobal.Y2026.Corporate

/-!
# Belarus: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| VAT, CIT, foreign organisations | same: ст. 122, 184, 192 |
| PIT withheld on services of non-residents | replace (A): ст. 214 п. 1.2, 1.3 bands applied by the tax agent (Y2026/Corporate.lean) |
| PIT | line (A): Закон № 127-З, 1.x copy Y2026/Pit (by pit) |
| Транспортный налог | replace (A): приложение 27 2026, electric exemption ended 31.12.2025 |
-/

namespace ByGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((ByGlobal.model.families.filter fun f => ["5111 Налог на добавленную стоимость", "1200 Налог на прибыль", "1200 Налог на доходы иностранных организаций (услуги) (9)", "5200 Транспортный налог (11)"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Подоходный налог с физических лиц (налоговый агент: услуги нерезидентам)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (incomplete)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5200 Транспортный налог (11)" => .replace ((ByGlobal.Y2026.Other.families).map fun f => { f with run := fun a g p => (f.run a g p).filter fun ch => !(["Подоходный налог с физических лиц (налоговый агент: услуги нерезидентам)"].any fun t => ch.tax.startsWith t) })
  | "5111 Налог на добавленную стоимость" => .replace ((ByGlobal.model.families.filter (·.name == "5111 Налог на добавленную стоимость")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Подоходный налог с физических лиц (налоговый агент: услуги нерезидентам)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: pravo.by current text of the Особенная часть (fetched 2026-11-22) vs the 2025-06-14 text: ст. 122 п. 2-4 (10 / 20 / 25 %) unchanged (by 1)" } })
  | "1200 Налог на прибыль" => .replace ((ByGlobal.model.families.filter (·.name == "1200 Налог на прибыль")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Подоходный налог с физических лиц (налоговый агент: услуги нерезидентам)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: pravo.by current text of the Особенная часть (fetched 2026-11-22) vs the 2025-06-14 text: ст. 184 п. 1 (20 %; 25 % banks and insurers) and ст. 192 (foreign organisations) unchanged (by 3, 4)" } })
  | "1200 Налог на доходы иностранных организаций (услуги) (9)" => .replace ((ByGlobal.model.families.filter (·.name == "1200 Налог на доходы иностранных организаций (услуги) (9)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Подоходный налог с физических лиц (налоговый агент: услуги нерезидентам)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: pravo.by current text of the Особенная часть (fetched 2026-11-22) vs the 2025-06-14 text: ст. 192 п. 1.5 (15 %) unchanged; ст. 189 п. 1.12 narrowed only for sea-port services (by 5)" } })
  | "1200 Подоходный налог с физических лиц (налоговый агент: услуги нерезидентам) (10)" => .replace [ByGlobal.Y2026.Corporate.p10F26]
  | "1100 Подоходный налог с физических лиц: доходы от реализации ценных бумаг, долей и имущества (X1)" => .same "Tax Code special part art. 208 item 44 (exemption of one dwelling or plot per five years, one car per year, other property), art. 202 and art. 214 item 1.1 (13 %), read in the 2026 text (saved from pravo.by 2026-11-23) and the 2025-06-14 copy: art. 208 item 44 and art. 202 are word for word the same; Law 127-Z (30.12.2025) does not touch them. The 25 %/30 % bands (above BYN 350,000 / 600,000, from 2026) apply to wages and dividends, not to gains."
  | "4100 Налог на недвижимость (X1)" => .same "Tax Code ch. 25: art. 230 rates unchanged (individuals 0.1 % of the calculated value; organisations 1 %; councils may double); the base for individuals is the calculated value per m2 of Prilozhenie 28-323 times area. Prilozhenie 323 (added by Law 127-Z from 1.1.2026) updates the value per m2 (Minsk house 816 -> 871, apartment 1020 -> 1089, garage 374 -> 399, dacha 623 -> 665, other 1983 -> 2116) and for individuals multiplies it by 1, 2, 3 above area thresholds (house 200/300 m2, apartment 150/250 m2, dacha 200/400 m2); joint owners pay with a factor 0.5 each. Reference municipality: Minsk city (Minsk value row)."
  | "5121 Акцизы (Налоговый кодекс ст. 155, приложение 1) (X1)" => .replace [ByGlobal.X1Excise2.family26]
  | "5200 Транспортный налог (иные транспортные средства) (X1)" => .replace [ByGlobal.X1Vehicles8.family26]
  | "2200 Obligatory insurance contributions to the Fund of social protection (employer 28 % + 6 %, employee 1 %) (Y1)" => .replace [ByGlobal.Y1Wages12.family26]
  | _ => .unknown

/-- by pit (A). -/
def pitEvidence : String := "Закон № 127-З (30.12.2025, pravo.by official PDF, published 1.1.2026) ст. 2 п. 98 (НК ст. 214 п. 1.2, 1.3; п. 8 deleted): 13 %; 25 % on wages above 350 000 to 600 000 BYN, 30 % above 600 000 BYN; dividends 25 % above 350 000 BYN counted apart; п. 93 (ст. 209 п. 1.1, 1.2): 216 BYN a month to a month income of 1 308 BYN, 63 / 120 BYN a child; ст. 6: from 1.1.2026 (by pit); 1.x copy ByGlobal/Y2026/Pit"

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => ByGlobal.Y2026.pitLine26 args c.raw) pitEvidence,
    families := familyYear,
    absent := [{ oecd := .wealth, why := "Law 127-З of 30.12.2025) has a chapter for each tax and levy (VAT, excises, profit tax, foreign organisations, PIT, real estate, land, ecological, natural resources, offshore, stamp, consular, sta ..." }, { oecd := .estate, why := "Law 127-З of 30.12.2025) has a chapter for each tax and levy (VAT, excises, profit tax, foreign organisations, PIT, real estate, land, ecological, natural resources, offshore, stamp, consular, sta ..." }] ++ [{ oecd := .transactions, why := "4400: not levied in 2025 and 2026: No ad valorem transfer or stamp tax in the special part of the Tax Code (2026 text and 2025-06-14 copy). State duty on real-estate registration and notarial acts is a fixed amount in base units (art. 286, Prilozhenie 13-22), which the transfers[].price input cannot express; not modelled. Not levied as a price-based tax in both years." }],
    notes := ["Belarus 2026: kernel 2.10.0 dated model; family statuses in ByGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => ByGlobal.Y1Wages12.notes26 g ++ ByGlobal.X1Vehicles8.notes26 g ++ ByGlobal.X1Excise2.notes26 g ++ ByGlobal.X1Property11.notes26 g ++ ByGlobal.X1Gains0.notes26 g ++ ByGlobal.Y2026.Other.notes26 g ++ ByGlobal.Y2026.Corporate.notes26 g ++ droppedNotes args g }

def model : GlobalModel := ByGlobal.model.forYear plan

#guard ByGlobal.model.families.all (fun f => !plan.isUnknown f)
#guard model.year == "2026"

end ByGlobal.Y2026

namespace ByGlobal
open TaxKernel TaxKernel.Global

/-- Belarus with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end ByGlobal
