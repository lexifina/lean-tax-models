import ByGlobal.Model
import TaxKernel.Global2
import ByGlobal.Y2026.Other
import ByGlobal.Y2026.PitLine
import ByGlobal.Y2026.Corporate
import TaxKernel.Keys

/-!
# Belarus: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).

L057 (reviewer D12 2026-12-12): in 1 reworked arm(s) the tax-prefix drop was vacuous and is gone: each dropped tax is made only in defs the arm's 2025 family does not reach (agentD12/vac3.py R1-R7), so the filter kept every charge.

L057 (reviewer D12 2026-12-12): in 1 `.replace` arm(s) of year families the tax-prefix drop was vacuous and is gone (1 generated wrapper(s) now `.replace (LIST)`): each dropped tax is made only in defs those families do not reach (agentD12/vac4.py), so the filter kept every charge.

L057 (reviewer D14 2026-12-12): in 2 arm(s) every tax-prefix drop was vacuous and is gone: each dropped tax is made only in defs the arm's family does not reach (agentD14/vac6.py: agentD12/vac3.py / vac4.py R1-R7, with an inline family taken as its own struct literal, structure fields and local binders not counted as references, and no use of the earlier charges by the family), so the filter kept every charge.
-/

namespace ByGlobal.Y2026
open TaxKernel TaxKernel.Global

def x1Taxes26 (co : Bool) : List VehicleTax :=
  ByGlobal.pre1992NonCarRule :: (if co then ByGlobal.X1Vehicles8.taxesCo26 else ByGlobal.X1Vehicles8.taxes26)

def x1Vehicles26 : Family :=
  { name := ByGlobal.X1Vehicles8.name, covers := [.useOfGoods],
    run := fun _ g _ =>
      let g' := ByGlobal.nonCarG g
      vehicleTaxCharges (x1Taxes26 (g'.entity == .company)) g' (firstOnly := true) }

def x1VehicleNotes26 (g : CanonGlobal) : List String :=
  let g' := ByGlobal.nonCarG g
  let ts := x1Taxes26 (g'.entity == .company)
  vehicleTaxUnknown "Транспортный налог (иные транспортные средства)" ts g'
    ++ vehicleTaxUnmatched "Транспортный налог (иные транспортные средства)" ts g'

set_option linter.unusedVariables false in
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((ByGlobal.model.families.filter fun f => ["5111 Налог на добавленную стоимость", "1200 Налог на прибыль", "1200 Налог на доходы иностранных организаций (услуги) (pass 9)", "5200 Транспортный налог (pass 11)"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Подоходный налог с физических лиц (налоговый агент: услуги нерезидентам)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5200 Транспортный налог (pass 11)" => .replace (ByGlobal.Y2026.Other.families)
  | "5111 Налог на добавленную стоимость" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch =>
        if ch.isId ByGlobal.Consumption.byCode112VatId then ch
        else { ch with statute := ch.statute ++ "; 2026: pravo.by current text of the Особенная часть (fetched 2026-11-22) vs the 2025-06-14 text: ст. 122 п. 2-4 (10 / 20 / 25 %) unchanged (errata reviewer L3 by 1, A)" } })
  | "1200 Налог на прибыль" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ "; 2026: pravo.by consolidation (2026-11-20): ст. 184 п. 1 (20 %; 25 % свыше 25 000 000 BYN) и ст. 192 unchanged" } })
  | "1200 Налог на доходы иностранных организаций (услуги) (pass 9)" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ "; 2026: pravo.by current text of the Особенная часть (fetched 2026-11-22) vs the 2025-06-14 text: ст. 192 п. 1.5 (15 %) unchanged; ст. 189 п. 1.12 narrowed only for sea-port services (errata reviewer L3 by 5, A)" } })
  | "1200 Подоходный налог с физических лиц (налоговый агент: услуги нерезидентам) (pass 10)" => .replace [ByGlobal.Y2026.Corporate.p10F26]
  | "1100 Подоходный налог с физических лиц: доходы от реализации ценных бумаг, долей и имущества (reviewer X1)" => .same "NEEDS25 (reviewer RC1): Tax Code special part art. 208 item 44, art. 202 and art. 214 item 1.1 (13 %), read in the 2026 text and the 2025-06-14 copy: unchanged. (reviewer X1)"
  | "4100 Налог на недвижимость (reviewer X1)" => .same "NEEDS25 (reviewer RC1): Tax Code ch. 25: art. 230 rates unchanged (individuals 0.1 % of the calculated value; organisations 1 %). (reviewer X1)"
  | "5121 Акцизы (Налоговый кодекс ст. 155, приложение 1) (reviewer X1)" => .replace [ByGlobal.X1Excise2.family26]
  | "5200 Транспортный налог (иные транспортные средства) (reviewer X1)" => .replace [x1Vehicles26]
  | "2200 Obligatory insurance contributions to the Fund of social protection (employer 28 % + 6 %, employee 1 %) (reviewer Y1)" => .replace [ByGlobal.Y1Wages12.family26]
  | _ => .unknown

def pitEvidence : String := "Закон № 127-З (30.12.2025, pravo.by official PDF, published 1.1.2026) ст. 2 п. 98 (НК ст. 214 п. 1.2, 1.3; п. 8 deleted): 13 %; 25 % on ст. 199 п. 8² incomes above 350 000 to 600 000 BYN, 30 % above 600 000 BYN; dividends 25 % above 350 000 BYN counted apart; п. 93 (ст. 209 п. 1.1, 1.2): 216 BYN a month to a month income of 1 308 BYN, 63 / 120 BYN a child; ст. 6: from 1.1.2026 (reviewer R3 by pit, A); 1.x copy ByGlobal/Y2026/Pit (builder B4)"

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => ByGlobal.Y2026.pitLine26 args c.raw) pitEvidence,
    families := familyYear,
    absent := [{ oecd := .wealth, why := "Law 127-З of 30.12.2025: Special Part of the Tax Code has no net wealth tax chapter (builder B17)" },
               { oecd := .estate, why := "Law 127-З of 30.12.2025: Special Part of the Tax Code has no inheritance/gift tax chapter; ст. 208 п. 21, 22 govern PIT exemptions (builder B17)" },
               { oecd := .transactions, why := "4400: not levied in 2025 and 2026: No ad valorem transfer or stamp tax in the special part of the Tax Code (2026 text and 2025-06-14 copy). State duty on real-estate registration and notarial acts is a fixed amount in base units (art. 286, Prilozhenie 13-22). (reviewer X1)" },
               { oecd := .other, why := "6000: Налоговый кодекс Республики Беларусь (Общая часть, 19.12.2002 № 166-З, с изм. Закона № 127-З от 30.12.2025) ст. 7–10 и Особенная часть гл. 14–44: исчерпывающий перечень налогов и сборов относится к разделам 1000–5000" }],
    notes := ["Belarus 2026: kernel 2.10.0 dated model; family statuses in ByGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => ByGlobal.Consumption.unsupported args g ++ ByGlobal.Corporate.unsupported args g ++ ByGlobal.Y1Wages12.notes26 g ++ x1VehicleNotes26 g ++ ByGlobal.X1Excise2.notes26 g ++ ByGlobal.X1Property11.notes26 g ++ ByGlobal.X1Gains0.notes26 g ++ ByGlobal.Y2026.Other.notes26 g ++ ByGlobal.Y2026.Corporate.notes26 g ++ droppedNotes args g }

def modelPreHome : GlobalModel := ByGlobal.model.forYear plan

/-- The standard home as property facts (2 Dec 2026). The property levies of this model read the line's "property"
object. A household line without that object that holds a home (`assets[]` kind home) or buys one (`purchases[]`
kind home) is read as the same facts: the home's assessed value where given, else its market value, as the
property's market, assessed and cadastral value; use residential, owner-occupied; its region as the zone; a purchase
as a transfer of an existing dwelling with the household as buyer (`firstHome` carried). The yearly levies are
computed on the home owned, the transfer levies on the home bought. A line with a "property" object is left as it
is. -/
def homeFacts (value assessed : Int) (zone : String) (transfer : Option Purchase) : Lean.Json :=
  let v := if assessed < 0 then value else assessed
  Lean.Json.mkObj ([("marketValue", Lean.toJson value), ("assessedValue", Lean.toJson v), ("cadastralValue", Lean.toJson v),
      ("use", Lean.Json.str "residential"), ("ownerOccupied", Lean.Json.bool true)]
    ++ (if zone == "" then [] else [("zone", Lean.Json.str zone)])
    ++ (match transfer with
        | some p => [("transfers", Lean.Json.arr #[Lean.Json.mkObj [("price", Lean.toJson p.price), ("firstHome", Lean.Json.bool p.firstHome),
            ("newBuild", Lean.Json.bool false), ("role", Lean.Json.str "buyer"), ("buyerType", Lean.Json.str (if p.nonResident then "nonResident" else "individual"))]])]
        | none => []))

def withProperty (g : CanonGlobal) (o : Lean.Json) : CanonGlobal :=
  { g with raw := match g.raw with
      | .obj _ => g.raw.setObjVal! TaxKernel.K.«property».name o
      | _ => Lean.Json.mkObj [("property", o)] }

/-- (the line as the home owned, the line as the home bought); `none` when the line is not bridged. -/
def homeLines (g : CanonGlobal) : Option (Option CanonGlobal × Option CanonGlobal) :=
  if g.entity == .company || (propObj? g.raw).isSome then none else
  let own := (g.assets.find? (·.kind == .home)).map fun a => withProperty g (homeFacts a.value a.assessed a.region none)
  let buy := (g.purchases.find? (·.kind == .home)).map fun p => withProperty g (homeFacts p.price p.assessed p.region (some p))
  if own.isNone && buy.isNone then none else some (own, buy)

def homeFamilies : List String := ["4100 Налог на недвижимость (reviewer X1)"]

def model : GlobalModel :=
  { modelPreHome with
    families := modelPreHome.families.map fun f =>
      if homeFamilies.contains f.name then
        { f with run := fun a g p =>
            match homeLines g with
            | none => f.run a g p
            | some (own, buy) =>
              (match own with | some x => (f.run a x p).filter (fun ch => ch.transfer.isNone) | none => [])
              ++ (match buy with | some x => (f.run a x p).filter (fun ch => ch.transfer.isSome) | none => []) }
      else f,
    unsupported := fun args g =>
      match homeLines g with
      | none => modelPreHome.unsupported args g
      | some (own, buy) => modelPreHome.unsupported args ((buy.orElse fun _ => own).getD g) }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ByGlobal.model.families.all (fun f => !plan.isUnknown f)
#guard model.year == 2026

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["5111 Налог на добавленную стоимость", "1200 Налог на прибыль", "1200 Налог на доходы иностранных организаций (услуги) (pass 9)"].all fun n => (ByGlobal.model.families.filter (·.name == n)).length == 1
section L057D15
open TaxKernel TaxKernel.Global

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- L057 (reviewer D15 2026-12-12): the tax-prefix drop that reviewer D14 removed from the arm "1200 Налог на прибыль" on a static analysis (agentD14/vac6.py) is vacuous for all inputs: every family the arm rewrites keeps all its charges under that drop, so the plan with and without it is the same. -/
theorem dropVacuous1 : ∀ f ∈ ByGlobal.model.families, f.name = "1200 Налог на прибыль" →
    ∀ a g p, ((f.run a g p).filter fun ch => !(["Подоходный налог с физических лиц (налоговый агент: услуги нерезидентам)"].any fun t => ch.tax.startsWith t)) = f.run a g p := by
  simp only [ByGlobal.Capital.families, ByGlobal.Consumption.families, ByGlobal.Consumption.familiesLegacy, ByGlobal.Corporate.families, ByGlobal.Other.families, ByGlobal.Property.families, ByGlobal.Social.families, ByGlobal.Wealth.families, ByGlobal.base, ByGlobal.model, GlobalModel.ofCountry, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
  repeat' apply And.intro
  all_goals intro hn
  all_goals (try (exfalso; simp [ByGlobal.X1Excise2.family25, ByGlobal.X1Gains0.family25, ByGlobal.X1Property11.family25, ByGlobal.Y1Wages12.family25, ByGlobal.X1Gains0.name, ByGlobal.X1Excise2.name, ByGlobal.X1Property11.name, ByGlobal.Y1Wages12.name, propertyLevyFamily, ByGlobal.x1Vehicles25, ByGlobal.X1Vehicles8.name] at hn))
  all_goals (intro a g p; apply List.filter_taxPrefix_vacuous; intro c hc)
  simp only [List.mem_append] at hc
  rcases hc with hc | hc <;> split at hc
  · simp only [List.mem_singleton] at hc; subst hc
    simp only [ByGlobal.Corporate.citChargeOf]
    split <;> simp [CorpRegime.citCharge_tax, ByGlobal.Corporate.cit, ByGlobal.Corporate.citHigh]
  · simp at hc
  · rw [Wht.charges_tax _ _ c hc]; simp [ByGlobal.Corporate.wht]
  · simp at hc

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- L057 (reviewer D15 2026-12-12): the tax-prefix drop that reviewer D14 removed from the arm "1200 Налог на доходы иностранных организаций (услуги) (pass 9)" on a static analysis (agentD14/vac6.py) is vacuous for all inputs: every family the arm rewrites keeps all its charges under that drop, so the plan with and without it is the same. -/
theorem dropVacuous2 : ∀ f ∈ ByGlobal.model.families, f.name = "1200 Налог на доходы иностранных организаций (услуги) (pass 9)" →
    ∀ a g p, ((f.run a g p).filter fun ch => !(["Подоходный налог с физических лиц (налоговый агент: услуги нерезидентам)"].any fun t => ch.tax.startsWith t)) = f.run a g p := by
  simp only [ByGlobal.Capital.families, ByGlobal.Consumption.families, ByGlobal.Consumption.familiesLegacy, ByGlobal.Corporate.families, ByGlobal.Other.families, ByGlobal.Property.families, ByGlobal.Social.families, ByGlobal.Wealth.families, ByGlobal.base, ByGlobal.model, GlobalModel.ofCountry, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
  repeat' apply And.intro
  all_goals intro hn
  all_goals (try (exfalso; simp [ByGlobal.X1Excise2.family25, ByGlobal.X1Gains0.family25, ByGlobal.X1Property11.family25, ByGlobal.Y1Wages12.family25, ByGlobal.X1Gains0.name, ByGlobal.X1Excise2.name, ByGlobal.X1Property11.name, ByGlobal.Y1Wages12.name, propertyLevyFamily, ByGlobal.x1Vehicles25, ByGlobal.X1Vehicles8.name] at hn))
  all_goals (intro a g p; apply List.filter_taxPrefix_vacuous; intro c hc)
  split at hc
  · rw [Wht.charges_tax _ _ c hc]; simp [ByGlobal.Corporate.p9wht2]
  · simp at hc

end L057D15

end ByGlobal.Y2026

namespace ByGlobal
open TaxKernel TaxKernel.Global

def dated : DatedModel := { base := model, years := [Y2026.model] }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem dated_base : dated.base = model := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard modelledYears dated.forYear == [2025, 2026]

end ByGlobal
