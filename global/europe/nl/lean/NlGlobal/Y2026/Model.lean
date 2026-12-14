import NlGlobal.Model
import NlGlobal.Y2026.PitLine
import NlGlobal.Y2026.PitGuards
import NlGlobal.Y2026.Other
import NlGlobal.Y2026.Property
import NlGlobal.Y2026.Transfers
import NlGlobal.Y2026.Social
import NlGlobal.Y2026.Consumption
import NlGlobal.Social
import NlGlobal.FamilyIds

/-!
# Netherlands: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/nl.json` (wetten.overheid.nl, geldig op 2026-01-01). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/nl_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT | changed (A; box 3 B) | 1.x copy + y2026 (nl_patch26.py): IB 2026 text, AKW/Wkb/WML 2026, premies, Zvw |
| 5111 Omzetbelasting | VAT kept (filter), excises dropped C | art. 9, 25a 2026 text |
| 1200 Vpb, bronbelasting, no service WHT | unchanged | 2026 texts |
| 5200 MRB | changed (Y2026/Other.lean) | art. 23, 23b 2026 text (EV 70 %, PHEV full) |
| 4400 overdrachtsbelasting | changed (Y2026/Property.lean) | art. 14 lid 2 8 %, art. 15 p 555 000 |
| 4300 erfbelasting | changed (Y2026/Transfers.lean) | art. 24, 32 2026 text |
| 4100 OZB | unchanged (errata H3 nl 13, builder 5) | Gemeentewet art. 220-220h 2025 = 1.10.2026 |
| 5121 accijns | changed (Y2026/Consumption.lean, errata H3 nl 2) | Wet op de accijns art. 27 from 1.1.2026 |
| 1200 Dividendbelasting | unchanged (errata H3 nl 4) | Wet DB 1965 art. 5 |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).

L057 (reviewer D12 2026-12-12): in 2 `.replace` arm(s) of year families the tax-prefix drop was vacuous and is gone (2 generated wrapper(s) now `.replace (LIST)`): each dropped tax is made only in defs those families do not reach (agentD12/vac4.py), so the filter kept every charge.

L057 (reviewer D14 2026-12-12): in 3 arm(s) every tax-prefix drop was vacuous and is gone: each dropped tax is made only in defs the arm's family does not reach (agentD14/vac6.py: agentD12/vac3.py / vac4.py R1-R7, with an inline family taken as its own struct literal, structure fields and local binders not counted as references, and no use of the earlier charges by the family), so the filter kept every charge.

L057 (reviewer D14 2026-12-12): in 3 arm(s) every tax-prefix drop was vacuous and is gone (2 `.replace` wrapper(s) now `.replace (LIST)`): each dropped tax is made only in defs the arm's family does not reach (agentD14/vac6.py: agentD12/vac3.py / vac4.py R1-R7, with an inline family taken as its own struct literal, structure fields and local binders not counted as references, and no use of the earlier charges by the family), so the filter kept every charge.
-/

namespace NlGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((NlGlobal.model.families.filter fun f => ["5111 Omzetbelasting", "1200 Vennootschapsbelasting", "1200 Bronbelasting (rente, royalty's) (pass 8)", "1200 Geen bronheffing op dienstvergoedingen (lichamen) (pass 9)", "1200 Geen bronheffing op dienstvergoedingen (natuurlijke personen) (pass 10)", "5200 Motorrijtuigenbelasting (pass 10)", "4400 transfer duties", "4300 erfbelasting", "2200/3000 employer contributions"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Accijns", "accijns", "Tabak", "Verbruiksbelasting"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5200 BPM (personenauto)" => .replace [NlGlobal.Y2026.Other.bpmF26]
  | "5200 Motorrijtuigenbelasting (pass 10)" => .replace (NlGlobal.Y2026.Other.families)
  | "4400 transfer duties" => .replace (NlGlobal.Y2026.Property.families)
  | "4300 erfbelasting" => .replace (NlGlobal.Y2026.Transfers.families)
  | "2200/3000 employer contributions" => .replace (NlGlobal.Y2026.Social.families)
  | "5111 Omzetbelasting" => .rework (fun f =>
      { f with run := fun a g p => (((f.run a g p).filter fun ch => ch.oecd != .excise).map fun ch => { ch with statute := ch.statute ++ "; 2026: Wet OB 1968 art. 9 (21 % / 9 %) and 25a in the 2026 text (A); art. 11 vrijstellingen not re-read; wetten.overheid.nl consolidated text geldig op 2026-01-01 (y2026/research/nl.json)" }) ++ NlGlobal.Y2026.Consumption.excise26Charges g.consumption })
  | "1200 Vennootschapsbelasting" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ (if ch.tax.startsWith "Dividendbelasting" then "; 2026: Wet op de dividendbelasting 1965 art. 5 (15 %), version geldend van 01-01-2025 t/m heden read 22.11.2026 (wetten.overheid.nl BWBR0002515; errata H3 nl 4): unchanged" else "; 2026: Wet Vpb 1969 art. 22 (19 % / 25,8 %, 200 000) in the 2026 text (A); wetten.overheid.nl consolidated text geldig op 2026-01-01 (y2026/research/nl.json)") } })
  | "1200 Bronbelasting (rente, royalty's) (pass 8)" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ "; 2026: Wet bronbelasting 2021: rate = highest Vpb rate (25,8 %), Vpb art. 22 2026 text; act itself not re-read (B); wetten.overheid.nl consolidated text geldig op 2026-01-01 (y2026/research/nl.json)" } })
  | "1200 Geen bronheffing op dienstvergoedingen (lichamen) (pass 9)" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ "; 2026: no withholding on services in the 2026 Vpb text (B); wetten.overheid.nl consolidated text geldig op 2026-01-01 (y2026/research/nl.json)" } })
  | "1200 Geen bronheffing op dienstvergoedingen (natuurlijke personen) (pass 10)" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ "; 2026: Wet IB 2001 art. 7.1, 7.2 2026 text: no withholding (B); wetten.overheid.nl consolidated text geldig op 2026-01-01 (y2026/research/nl.json)" } })
  | "4100 Onroerendezaakbelastingen (eigenaren, woningen) (local rate input, framework pass)" => .same "Gemeentewet art. 220-220h identical in the versions geldend 01-01-2025 and 01-10-2026 t/m heden (wetten.overheid.nl BWBR0005416, read 22.11.2026; errata H3 nl 13); the municipal rate stays an input"
  | "1100 Inkomstenbelasting box 2 (aanmerkelijk belang) (reviewer F2)" => .replace [NlGlobal.F2Gains0.family26]
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "Wet IB 2001 geldig op 2026-01-01 (art. 2.10, 2.10a, 2.12, 2.13, 3.76, 5.2, 5.3, 5.5, 8.10, 8.11, 8.14a, 8.17, 8.18; y2026/research/src/nl/wetib-2.10-2026.html); AKW art. 12 lid 3 (2026-01-01, 2026-07-01), Wkb art. 1-2, WML art. 8 (2026-01-01; y2026/build/b2/nl_s3/law/); premies volksverzekeringen 2026 17,90/0,10/9,65 % to 38 883 (Belastingdienst table 2024-2026); Zvw 4,85 % / 79 409 (Belastingdienst, NLTax.Params); box3 annual projection: bank1.28%/debt2.70% from Belastingdienst2026 provisional publication; WetIB5.2/10.6ter, definitive2026 bank/debt rates not yet published",
    families := familyYear,
    absent := [{ oecd := .wealth, why := "Vermogensbelasting not levied: none in the 2026 texts read (B)" }],
    notes := ["Netherlands 2026: kernel 2.10.0 dated model; family statuses in NlGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => NlGlobal.F2Gains0.notes26 g ++ NlGlobal.Y2026.Other.unsupported args g ++ NlGlobal.Y2026.Consumption.unsupported26 g ++ NlGlobal.Y2026.Property.unsupported args g ++ NlGlobal.Transfers.unsupported args g ++ NlGlobal.Corporate.unsupported args g ++ (if g.entity == .household then ["1100 PIT2026 Box3 annual projection uses published provisional bank1.28% and debt2.70% (Belastingdienst2026; WetIB5.2/10.6ter). Definitive2026 bank/debt rates are not yet published. Proven actual return, when supplied, is compared with this provisional deemed benchmark; this is not a definitive assessment or the authority provisional-notice procedure (grade B)."] else []) ++ droppedNotes args g }

def model : GlobalModel := NlGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard NlGlobal.model.families.all (fun f => !plan.isUnknown f)
#guard model.year == 2026

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["5111 Omzetbelasting", "1200 Vennootschapsbelasting", "1200 Bronbelasting (rente, royalty's) (pass 8)", "1200 Geen bronheffing op dienstvergoedingen (lichamen) (pass 9)", "1200 Geen bronheffing op dienstvergoedingen (natuurlijke personen) (pass 10)"].all fun n => (NlGlobal.model.families.filter (·.name == n)).length == 1
-- provenance: property (L057 reviewer D13: on every contribution def and static contribution list of the model, picking a contribution by its typed id (`isContrib`) selects exactly the contributions its name did)
#guard [NlGlobal.Social.c0, NlGlobal.Social.c1, NlGlobal.Social.c2, NlGlobal.Social.c3, NlGlobal.Y2026.Social.c0, NlGlobal.Y2026.Social.c1, NlGlobal.Y2026.Social.c2, NlGlobal.Y2026.Social.c3].all fun c => (c.name == NlGlobal.Social.c0.name) == c.isContrib NlGlobal.Social.c0
#guard (NlGlobal.Social.contribs.map (·.1)).all fun c => (c.name == NlGlobal.Social.c0.name) == c.isContrib NlGlobal.Social.c0
#guard (NlGlobal.Y2026.Social.contribs.map (·.1)).all fun c => (c.name == NlGlobal.Social.c0.name) == c.isContrib NlGlobal.Social.c0
#guard NlGlobal.Social.c0.id.isSome
#guard [NlGlobal.Social.c0, NlGlobal.Social.c1, NlGlobal.Social.c2, NlGlobal.Social.c3, NlGlobal.Y2026.Social.c0, NlGlobal.Y2026.Social.c1, NlGlobal.Y2026.Social.c2, NlGlobal.Y2026.Social.c3].all fun c => (c.name == NlGlobal.Social.c1.name) == c.isContrib NlGlobal.Social.c1
#guard (NlGlobal.Social.contribs.map (·.1)).all fun c => (c.name == NlGlobal.Social.c1.name) == c.isContrib NlGlobal.Social.c1
#guard (NlGlobal.Y2026.Social.contribs.map (·.1)).all fun c => (c.name == NlGlobal.Social.c1.name) == c.isContrib NlGlobal.Social.c1
#guard NlGlobal.Social.c1.id.isSome
#guard [NlGlobal.Social.c0, NlGlobal.Social.c1, NlGlobal.Social.c2, NlGlobal.Social.c3, NlGlobal.Y2026.Social.c0, NlGlobal.Y2026.Social.c1, NlGlobal.Y2026.Social.c2, NlGlobal.Y2026.Social.c3].all fun c => (c.name == NlGlobal.Social.c2.name) == c.isContrib NlGlobal.Social.c2
#guard (NlGlobal.Social.contribs.map (·.1)).all fun c => (c.name == NlGlobal.Social.c2.name) == c.isContrib NlGlobal.Social.c2
#guard (NlGlobal.Y2026.Social.contribs.map (·.1)).all fun c => (c.name == NlGlobal.Social.c2.name) == c.isContrib NlGlobal.Social.c2
#guard NlGlobal.Social.c2.id.isSome
#guard [NlGlobal.Social.c0, NlGlobal.Social.c1, NlGlobal.Social.c2, NlGlobal.Social.c3, NlGlobal.Y2026.Social.c0, NlGlobal.Y2026.Social.c1, NlGlobal.Y2026.Social.c2, NlGlobal.Y2026.Social.c3].all fun c => (c.name == NlGlobal.Y2026.Social.c1.name) == c.isContrib NlGlobal.Y2026.Social.c1
#guard (NlGlobal.Social.contribs.map (·.1)).all fun c => (c.name == NlGlobal.Y2026.Social.c1.name) == c.isContrib NlGlobal.Y2026.Social.c1
#guard (NlGlobal.Y2026.Social.contribs.map (·.1)).all fun c => (c.name == NlGlobal.Y2026.Social.c1.name) == c.isContrib NlGlobal.Y2026.Social.c1
#guard NlGlobal.Y2026.Social.c1.id.isSome
#guard [NlGlobal.Social.c0, NlGlobal.Social.c1, NlGlobal.Social.c2, NlGlobal.Social.c3, NlGlobal.Y2026.Social.c0, NlGlobal.Y2026.Social.c1, NlGlobal.Y2026.Social.c2, NlGlobal.Y2026.Social.c3].all fun c => (c.name == NlGlobal.Y2026.Social.c2.name) == c.isContrib NlGlobal.Y2026.Social.c2
#guard (NlGlobal.Social.contribs.map (·.1)).all fun c => (c.name == NlGlobal.Y2026.Social.c2.name) == c.isContrib NlGlobal.Y2026.Social.c2
#guard (NlGlobal.Y2026.Social.contribs.map (·.1)).all fun c => (c.name == NlGlobal.Y2026.Social.c2.name) == c.isContrib NlGlobal.Y2026.Social.c2
-- provenance: property (L057 reviewer D18: on each year's contribution list, two contributions make charges with the same typed id exactly when they have the same printed name, and every one has an id)
#guard (NlGlobal.Social.contribs.map (·.1)).all fun a => (NlGlobal.Social.contribs.map (·.1)).all fun b => (a.name == b.name) == (NlGlobal.Social.contribChargeId a == NlGlobal.Social.contribChargeId b) && (NlGlobal.Social.contribChargeId a).isSome
#guard (NlGlobal.Y2026.Social.contribs.map (·.1)).all fun a => (NlGlobal.Y2026.Social.contribs.map (·.1)).all fun b => (a.name == b.name) == (NlGlobal.Social.contribChargeId a == NlGlobal.Social.contribChargeId b) && (NlGlobal.Social.contribChargeId a).isSome
#guard (NlGlobal.Social.contribs.map (·.1)).all fun a => NlGlobal.Social.contribChargeId a != some NlGlobal.Social.whkChargeId
#guard NlGlobal.Y2026.Social.c2.id.isSome
-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard NlGlobal.model.families.all fun f => (f.name == "1200 Vennootschapsbelasting") == (f.id == some NlGlobal.FamilyIds.fam1200Vennootschapsbelasting)
#guard model.families.all fun f => (f.name == "1200 Vennootschapsbelasting") == (f.id == some NlGlobal.FamilyIds.fam1200Vennootschapsbelasting)
#guard NlGlobal.model.families.all fun f => (f.name == "4300 erfbelasting") == (f.id == some NlGlobal.FamilyIds.fam4300Erfbelasting)
#guard model.families.all fun f => (f.name == "4300 erfbelasting") == (f.id == some NlGlobal.FamilyIds.fam4300Erfbelasting)
#guard NlGlobal.model.families.all fun f => (f.name == "4400 transfer duties") == (f.id == some NlGlobal.FamilyIds.fam4400TransferDuties)
#guard model.families.all fun f => (f.name == "4400 transfer duties") == (f.id == some NlGlobal.FamilyIds.fam4400TransferDuties)
-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard NlGlobal.model.families.all fun f => (f.name == "2200/3000 employer contributions") == (f.id == some NlGlobal.FamilyIds.fam22003000EmployerContributions)
#guard model.families.all fun f => (f.name == "2200/3000 employer contributions") == (f.id == some NlGlobal.FamilyIds.fam22003000EmployerContributions)

/-- L057 (reviewer D14 2026-12-12): consumption inputs for the typed-drop guard below: every good, a household and a company
selling it, 2025 and 2026 (60 lines, all parsed). -/
private def d14Probe : List TaxKernel.Global.CanonGlobal :=
  (["food", "nonAlcoholic", "beer", "wine", "spirits", "cigarettes", "tobaccoOther", "clothing", "electricity", "gas", "petrol", "diesel", "heatingOil", "restaurants", "other"].flatMap fun good =>
    [2025, 2026].flatMap fun y => ["household", "company"].map fun e =>
      s!"\{\"schema\":\"global/2.0\",\"entity\":\"{e}\",\"year\":{y},\"id\":\"p\",\"household\":\{\"id\":\"h\",\"adults\":[\{\"age\":40,\"wages\":60000}],\"children\":[]},\"company\":\{\"turnover\":1300000,\"profit\":200000,\"sales\":[\{\"good\":\"{good}\",\"net\":100000}]},\"consumption\":[\{\"good\":\"{good}\",\"amount\":200000,\"quantity\":100000,\"abvBp\":{if good == "beer" then 500 else if good == "spirits" then 4000 else if good == "wine" then 1200 else 0}}]}").filterMap fun l =>
    match (Lean.Json.parse l).bind TaxKernel.Global.parseGlobal with
    | .ok g => some g
    | .error _ => none

-- provenance: property (L057 reviewer D14: on d14Probe the typed excise test (kernel ExciseRule.toCharge_oecd, filter_excise_eq_prefix) and the tax-prefix test it replaced agree on every charge of the family; the probe makes excise charges)
#guard d14Probe.length == 60 && (NlGlobal.model.families.filter (·.name == "5111 Omzetbelasting")).all (fun f => d14Probe.all fun g => (f.run [] g []).all fun ch => (ch.oecd == .excise) == (["Accijns", "accijns", "Excise", "Tabak", "Verbruiksbelasting", "Dividendbelasting", "OZB eigenaren (woningen)"].any fun t => ch.tax.startsWith t)) && (NlGlobal.model.families.filter (·.name == "5111 Omzetbelasting")).any (fun f => d14Probe.any fun g => (f.run [] g []).any (·.oecd == .excise))
section L057D15
open TaxKernel TaxKernel.Global

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- L057 (reviewer D15 2026-12-12): the tax-prefix drop that reviewer D14 removed from the arm "5200 Motorrijtuigenbelasting (pass 10)" on a static analysis (agentD14/vac6.py) is vacuous for all inputs: every family the arm rewrites keeps all its charges under that drop, so the plan with and without it is the same. -/
theorem dropVacuous1 : ∀ f ∈ (NlGlobal.Y2026.Other.families),
    ∀ a g p, ((f.run a g p).filter fun ch => !(["OZB eigenaren (woningen)"].any fun t => ch.tax.startsWith t)) = f.run a g p := by
  simp only [NlGlobal.Y2026.Other.families, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals (intro a g p; apply List.filter_taxPrefix_vacuous; intro c hc)
  obtain ⟨r, hr, e⟩ := vehicleTaxCharges_tax _ _ _ c hc
  rw [e]; clear hc e; revert r
  simp [NlGlobal.Y2026.MrbAuthority.rules, NlGlobal.Y2026.Other.veh26, NlGlobal.Other.p10nlCar]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- L057 (reviewer D15 2026-12-12): the tax-prefix drop that reviewer D14 removed from the arm "1200 Vennootschapsbelasting" on a static analysis (agentD14/vac6.py) is vacuous for all inputs: every family the arm rewrites keeps all its charges under that drop, so the plan with and without it is the same. -/
theorem dropVacuous2 : ∀ f ∈ NlGlobal.model.families, f.name = "1200 Vennootschapsbelasting" →
    ∀ a g p, ((f.run a g p).filter fun ch => !(["OZB eigenaren (woningen)"].any fun t => ch.tax.startsWith t)) = f.run a g p := by
  simp only [NlGlobal.Capital.families, NlGlobal.Consumption.families, NlGlobal.Corporate.families, NlGlobal.Other.families, NlGlobal.Property.families, NlGlobal.Social.families, NlGlobal.Transfers.families, NlGlobal.Wealth.families, NlGlobal.base, NlGlobal.model, GlobalModel.ofLine, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
  repeat' apply And.intro
  all_goals intro hn
  all_goals (try (exfalso; revert hn; decide))
  all_goals (intro a g p; apply List.filter_taxPrefix_vacuous; intro c hc)
  have hdiv : ∀ g' (c : Charge), c ∈ NlGlobal.Corporate.dividendCharges g' → c.tax = NlGlobal.Corporate.wht.name := by
    intro g' c hc
    simp only [NlGlobal.Corporate.dividendCharges, List.mem_map] at hc
    obtain ⟨⟨q, i⟩, _, rfl⟩ := hc
    repeat' split
    all_goals (rw [StateWht.chargeOf_tax]; rfl)
  simp only [List.mem_append] at hc
  rcases hc with hc | hc
  · repeat' split at hc
    all_goals (simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc)
    all_goals (repeat' rcases hc with hc | hc)
    all_goals (try subst hc)
    all_goals (simp_all [flatCharge_tax, CorpRegime.citCharge_tax, NlGlobal.Corporate.cit])
  · split at hc
    · rw [hdiv _ c hc]; simp [NlGlobal.Corporate.wht]
    · simp at hc

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- L057 (reviewer D15 2026-12-12): the tax-prefix drop that reviewer D14 removed from the arm "1200 Bronbelasting (rente, royalty's) (pass 8)" on a static analysis (agentD14/vac6.py) is vacuous for all inputs: every family the arm rewrites keeps all its charges under that drop, so the plan with and without it is the same. -/
theorem dropVacuous3 : ∀ f ∈ NlGlobal.model.families, f.name = "1200 Bronbelasting (rente, royalty's) (pass 8)" →
    ∀ a g p, ((f.run a g p).filter fun ch => !(["OZB eigenaren (woningen)"].any fun t => ch.tax.startsWith t)) = f.run a g p := by
  simp only [NlGlobal.Capital.families, NlGlobal.Consumption.families, NlGlobal.Corporate.families, NlGlobal.Other.families, NlGlobal.Property.families, NlGlobal.Social.families, NlGlobal.Transfers.families, NlGlobal.Wealth.families, NlGlobal.base, NlGlobal.model, GlobalModel.ofLine, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
  repeat' apply And.intro
  all_goals intro hn
  all_goals (try (exfalso; revert hn; decide))
  all_goals (intro a g p; apply List.filter_taxPrefix_vacuous; intro c hc)
  split at hc
  · rw [StateWht.charges_tax _ _ c hc]; simp [NlGlobal.Corporate.p10nlSw, NlGlobal.Corporate.p8wht]
  · simp at hc

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- L057 (reviewer D15 2026-12-12): the tax-prefix drop that reviewer D14 removed from the arm "1200 Geen bronheffing op dienstvergoedingen (lichamen) (pass 9)" on a static analysis (agentD14/vac6.py) is vacuous for all inputs: every family the arm rewrites keeps all its charges under that drop, so the plan with and without it is the same. -/
theorem dropVacuous4 : ∀ f ∈ NlGlobal.model.families, f.name = "1200 Geen bronheffing op dienstvergoedingen (lichamen) (pass 9)" →
    ∀ a g p, ((f.run a g p).filter fun ch => !(["OZB eigenaren (woningen)"].any fun t => ch.tax.startsWith t)) = f.run a g p := by
  simp only [NlGlobal.Capital.families, NlGlobal.Consumption.families, NlGlobal.Corporate.families, NlGlobal.Other.families, NlGlobal.Property.families, NlGlobal.Social.families, NlGlobal.Transfers.families, NlGlobal.Wealth.families, NlGlobal.base, NlGlobal.model, GlobalModel.ofLine, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
  repeat' apply And.intro
  all_goals intro hn
  all_goals (try (exfalso; revert hn; decide))
  all_goals (intro a g p; apply List.filter_taxPrefix_vacuous)
  all_goals (try simp only [List.forall_mem_map, List.not_mem_nil, false_implies, implies_true, and_true, List.forall_mem_ite, Wht.charges])
  all_goals (try simp [Wht.chargeOf_tax, NlGlobal.Corporate.p9wht2])
  all_goals (try (intros; simp_all [Wht.chargeOf_tax, ExciseRule.toCharge_tax, VehicleTax.toChargeIn_tax, charge_tax, flatCharge_tax, Charge.withIdOpt_tax, CorpRegime.citCharge_tax, Vat.basketCharge_oecd_tax, Vat.businessCharge_oecd_tax, NlGlobal.Corporate.alDividendWht, NlGlobal.Corporate.cit, NlGlobal.Corporate.dividendCharges, NlGlobal.Corporate.p10nlSw, NlGlobal.Corporate.p10whti, NlGlobal.Corporate.p8wht, NlGlobal.Corporate.p9wht2, NlGlobal.Corporate.veDirectDividendWht, NlGlobal.Corporate.vePortfolioDividendWht, NlGlobal.Corporate.wht, NlGlobal.Other.p10nlCar, NlGlobal.Other.p10nlYear, NlGlobal.Social.c0, NlGlobal.Social.c1, NlGlobal.Social.c2, NlGlobal.Social.c3, NlGlobal.Social.controllingDirector, NlGlobal.Social.fullYearEmployeeInsuranceContribs, NlGlobal.Social.publicEmploymentContribs, NlGlobal.Social.whkAt, NlGlobal.Social.whkCharges, NlGlobal.Y2026.MrbAuthority.rules, NlGlobal.Y2026.MrbAuthority.tableDRDiesel, NlGlobal.Y2026.MrbAuthority.tableDRPetrol, NlGlobal.Y2026.MrbAuthority.tableFLDiesel, NlGlobal.Y2026.MrbAuthority.tableFLPetrol, NlGlobal.Y2026.MrbAuthority.tableFRDiesel, NlGlobal.Y2026.MrbAuthority.tableFRPetrol, NlGlobal.Y2026.MrbAuthority.tableGLDiesel, NlGlobal.Y2026.MrbAuthority.tableGLPetrol, NlGlobal.Y2026.MrbAuthority.tableGRDiesel, NlGlobal.Y2026.MrbAuthority.tableGRPetrol, NlGlobal.Y2026.MrbAuthority.tableLIDiesel, NlGlobal.Y2026.MrbAuthority.tableLIPetrol, NlGlobal.Y2026.MrbAuthority.tableNBDiesel, NlGlobal.Y2026.MrbAuthority.tableNBPetrol, NlGlobal.Y2026.MrbAuthority.tableNHDiesel, NlGlobal.Y2026.MrbAuthority.tableNHPetrol, NlGlobal.Y2026.MrbAuthority.tableOVDiesel, NlGlobal.Y2026.MrbAuthority.tableOVPetrol, NlGlobal.Y2026.MrbAuthority.tableUTDiesel, NlGlobal.Y2026.MrbAuthority.tableUTPetrol, NlGlobal.Y2026.MrbAuthority.tableZHDiesel, NlGlobal.Y2026.MrbAuthority.tableZHPetrol, NlGlobal.Y2026.MrbAuthority.tableZLDiesel, NlGlobal.Y2026.MrbAuthority.tableZLPetrol, NlGlobal.Y2026.Other.base26, NlGlobal.Y2026.Other.diesel26, NlGlobal.Y2026.Other.gas26, NlGlobal.Y2026.Other.other26, NlGlobal.Y2026.Other.veh26, NlGlobal.Y2026.Social.c0, NlGlobal.Y2026.Social.c1, NlGlobal.Y2026.Social.c2, NlGlobal.Y2026.Social.c3, NlGlobal.Y2026.Social.classifiedContribs, NlGlobal.Y2026.Social.companyCharges, NlGlobal.Y2026.Social.contribs, NlGlobal.Y2026.Social.householdCharges]))
  all_goals (try (intros; split <;> simp_all [Wht.chargeOf_tax, ExciseRule.toCharge_tax, VehicleTax.toChargeIn_tax, charge_tax, flatCharge_tax, Charge.withIdOpt_tax, CorpRegime.citCharge_tax, Vat.basketCharge_oecd_tax, Vat.businessCharge_oecd_tax, NlGlobal.Corporate.alDividendWht, NlGlobal.Corporate.cit, NlGlobal.Corporate.dividendCharges, NlGlobal.Corporate.p10nlSw, NlGlobal.Corporate.p10whti, NlGlobal.Corporate.p8wht, NlGlobal.Corporate.p9wht2, NlGlobal.Corporate.veDirectDividendWht, NlGlobal.Corporate.vePortfolioDividendWht, NlGlobal.Corporate.wht, NlGlobal.Other.p10nlCar, NlGlobal.Other.p10nlYear, NlGlobal.Social.c0, NlGlobal.Social.c1, NlGlobal.Social.c2, NlGlobal.Social.c3, NlGlobal.Social.controllingDirector, NlGlobal.Social.fullYearEmployeeInsuranceContribs, NlGlobal.Social.publicEmploymentContribs, NlGlobal.Social.whkAt, NlGlobal.Social.whkCharges, NlGlobal.Y2026.MrbAuthority.rules, NlGlobal.Y2026.MrbAuthority.tableDRDiesel, NlGlobal.Y2026.MrbAuthority.tableDRPetrol, NlGlobal.Y2026.MrbAuthority.tableFLDiesel, NlGlobal.Y2026.MrbAuthority.tableFLPetrol, NlGlobal.Y2026.MrbAuthority.tableFRDiesel, NlGlobal.Y2026.MrbAuthority.tableFRPetrol, NlGlobal.Y2026.MrbAuthority.tableGLDiesel, NlGlobal.Y2026.MrbAuthority.tableGLPetrol, NlGlobal.Y2026.MrbAuthority.tableGRDiesel, NlGlobal.Y2026.MrbAuthority.tableGRPetrol, NlGlobal.Y2026.MrbAuthority.tableLIDiesel, NlGlobal.Y2026.MrbAuthority.tableLIPetrol, NlGlobal.Y2026.MrbAuthority.tableNBDiesel, NlGlobal.Y2026.MrbAuthority.tableNBPetrol, NlGlobal.Y2026.MrbAuthority.tableNHDiesel, NlGlobal.Y2026.MrbAuthority.tableNHPetrol, NlGlobal.Y2026.MrbAuthority.tableOVDiesel, NlGlobal.Y2026.MrbAuthority.tableOVPetrol, NlGlobal.Y2026.MrbAuthority.tableUTDiesel, NlGlobal.Y2026.MrbAuthority.tableUTPetrol, NlGlobal.Y2026.MrbAuthority.tableZHDiesel, NlGlobal.Y2026.MrbAuthority.tableZHPetrol, NlGlobal.Y2026.MrbAuthority.tableZLDiesel, NlGlobal.Y2026.MrbAuthority.tableZLPetrol, NlGlobal.Y2026.Other.base26, NlGlobal.Y2026.Other.diesel26, NlGlobal.Y2026.Other.gas26, NlGlobal.Y2026.Other.other26, NlGlobal.Y2026.Other.veh26, NlGlobal.Y2026.Social.c0, NlGlobal.Y2026.Social.c1, NlGlobal.Y2026.Social.c2, NlGlobal.Y2026.Social.c3, NlGlobal.Y2026.Social.classifiedContribs, NlGlobal.Y2026.Social.companyCharges, NlGlobal.Y2026.Social.contribs, NlGlobal.Y2026.Social.householdCharges]))
  all_goals (try (intros; split <;> split <;> simp_all [Wht.chargeOf_tax, ExciseRule.toCharge_tax, VehicleTax.toChargeIn_tax, charge_tax, flatCharge_tax, Charge.withIdOpt_tax, CorpRegime.citCharge_tax, Vat.basketCharge_oecd_tax, Vat.businessCharge_oecd_tax, NlGlobal.Corporate.alDividendWht, NlGlobal.Corporate.cit, NlGlobal.Corporate.dividendCharges, NlGlobal.Corporate.p10nlSw, NlGlobal.Corporate.p10whti, NlGlobal.Corporate.p8wht, NlGlobal.Corporate.p9wht2, NlGlobal.Corporate.veDirectDividendWht, NlGlobal.Corporate.vePortfolioDividendWht, NlGlobal.Corporate.wht, NlGlobal.Other.p10nlCar, NlGlobal.Other.p10nlYear, NlGlobal.Social.c0, NlGlobal.Social.c1, NlGlobal.Social.c2, NlGlobal.Social.c3, NlGlobal.Social.controllingDirector, NlGlobal.Social.fullYearEmployeeInsuranceContribs, NlGlobal.Social.publicEmploymentContribs, NlGlobal.Social.whkAt, NlGlobal.Social.whkCharges, NlGlobal.Y2026.MrbAuthority.rules, NlGlobal.Y2026.MrbAuthority.tableDRDiesel, NlGlobal.Y2026.MrbAuthority.tableDRPetrol, NlGlobal.Y2026.MrbAuthority.tableFLDiesel, NlGlobal.Y2026.MrbAuthority.tableFLPetrol, NlGlobal.Y2026.MrbAuthority.tableFRDiesel, NlGlobal.Y2026.MrbAuthority.tableFRPetrol, NlGlobal.Y2026.MrbAuthority.tableGLDiesel, NlGlobal.Y2026.MrbAuthority.tableGLPetrol, NlGlobal.Y2026.MrbAuthority.tableGRDiesel, NlGlobal.Y2026.MrbAuthority.tableGRPetrol, NlGlobal.Y2026.MrbAuthority.tableLIDiesel, NlGlobal.Y2026.MrbAuthority.tableLIPetrol, NlGlobal.Y2026.MrbAuthority.tableNBDiesel, NlGlobal.Y2026.MrbAuthority.tableNBPetrol, NlGlobal.Y2026.MrbAuthority.tableNHDiesel, NlGlobal.Y2026.MrbAuthority.tableNHPetrol, NlGlobal.Y2026.MrbAuthority.tableOVDiesel, NlGlobal.Y2026.MrbAuthority.tableOVPetrol, NlGlobal.Y2026.MrbAuthority.tableUTDiesel, NlGlobal.Y2026.MrbAuthority.tableUTPetrol, NlGlobal.Y2026.MrbAuthority.tableZHDiesel, NlGlobal.Y2026.MrbAuthority.tableZHPetrol, NlGlobal.Y2026.MrbAuthority.tableZLDiesel, NlGlobal.Y2026.MrbAuthority.tableZLPetrol, NlGlobal.Y2026.Other.base26, NlGlobal.Y2026.Other.diesel26, NlGlobal.Y2026.Other.gas26, NlGlobal.Y2026.Other.other26, NlGlobal.Y2026.Other.veh26, NlGlobal.Y2026.Social.c0, NlGlobal.Y2026.Social.c1, NlGlobal.Y2026.Social.c2, NlGlobal.Y2026.Social.c3, NlGlobal.Y2026.Social.classifiedContribs, NlGlobal.Y2026.Social.companyCharges, NlGlobal.Y2026.Social.contribs, NlGlobal.Y2026.Social.householdCharges]))

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- L057 (reviewer D15 2026-12-12): the tax-prefix drop that reviewer D14 removed from the arm "1200 Geen bronheffing op dienstvergoedingen (natuurlijke personen) (pass 10)" on a static analysis (agentD14/vac6.py) is vacuous for all inputs: every family the arm rewrites keeps all its charges under that drop, so the plan with and without it is the same. -/
theorem dropVacuous5 : ∀ f ∈ NlGlobal.model.families, f.name = "1200 Geen bronheffing op dienstvergoedingen (natuurlijke personen) (pass 10)" →
    ∀ a g p, ((f.run a g p).filter fun ch => !(["OZB eigenaren (woningen)"].any fun t => ch.tax.startsWith t)) = f.run a g p := by
  simp only [NlGlobal.Capital.families, NlGlobal.Consumption.families, NlGlobal.Corporate.families, NlGlobal.Other.families, NlGlobal.Property.families, NlGlobal.Social.families, NlGlobal.Transfers.families, NlGlobal.Wealth.families, NlGlobal.base, NlGlobal.model, GlobalModel.ofLine, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
  repeat' apply And.intro
  all_goals intro hn
  all_goals (try (exfalso; revert hn; decide))
  all_goals (intro a g p; apply List.filter_taxPrefix_vacuous)
  all_goals (try simp only [List.forall_mem_map, List.not_mem_nil, false_implies, implies_true, and_true, List.forall_mem_ite, Wht.charges])
  all_goals (try simp [Wht.chargeOf_tax, NlGlobal.Corporate.p10whti])
  all_goals (try (intros; simp_all [Wht.chargeOf_tax, ExciseRule.toCharge_tax, VehicleTax.toChargeIn_tax, charge_tax, flatCharge_tax, Charge.withIdOpt_tax, CorpRegime.citCharge_tax, Vat.basketCharge_oecd_tax, Vat.businessCharge_oecd_tax, NlGlobal.Corporate.alDividendWht, NlGlobal.Corporate.cit, NlGlobal.Corporate.dividendCharges, NlGlobal.Corporate.p10nlSw, NlGlobal.Corporate.p10whti, NlGlobal.Corporate.p8wht, NlGlobal.Corporate.p9wht2, NlGlobal.Corporate.veDirectDividendWht, NlGlobal.Corporate.vePortfolioDividendWht, NlGlobal.Corporate.wht, NlGlobal.Other.p10nlCar, NlGlobal.Other.p10nlYear, NlGlobal.Social.c0, NlGlobal.Social.c1, NlGlobal.Social.c2, NlGlobal.Social.c3, NlGlobal.Social.controllingDirector, NlGlobal.Social.fullYearEmployeeInsuranceContribs, NlGlobal.Social.publicEmploymentContribs, NlGlobal.Social.whkAt, NlGlobal.Social.whkCharges, NlGlobal.Y2026.MrbAuthority.rules, NlGlobal.Y2026.MrbAuthority.tableDRDiesel, NlGlobal.Y2026.MrbAuthority.tableDRPetrol, NlGlobal.Y2026.MrbAuthority.tableFLDiesel, NlGlobal.Y2026.MrbAuthority.tableFLPetrol, NlGlobal.Y2026.MrbAuthority.tableFRDiesel, NlGlobal.Y2026.MrbAuthority.tableFRPetrol, NlGlobal.Y2026.MrbAuthority.tableGLDiesel, NlGlobal.Y2026.MrbAuthority.tableGLPetrol, NlGlobal.Y2026.MrbAuthority.tableGRDiesel, NlGlobal.Y2026.MrbAuthority.tableGRPetrol, NlGlobal.Y2026.MrbAuthority.tableLIDiesel, NlGlobal.Y2026.MrbAuthority.tableLIPetrol, NlGlobal.Y2026.MrbAuthority.tableNBDiesel, NlGlobal.Y2026.MrbAuthority.tableNBPetrol, NlGlobal.Y2026.MrbAuthority.tableNHDiesel, NlGlobal.Y2026.MrbAuthority.tableNHPetrol, NlGlobal.Y2026.MrbAuthority.tableOVDiesel, NlGlobal.Y2026.MrbAuthority.tableOVPetrol, NlGlobal.Y2026.MrbAuthority.tableUTDiesel, NlGlobal.Y2026.MrbAuthority.tableUTPetrol, NlGlobal.Y2026.MrbAuthority.tableZHDiesel, NlGlobal.Y2026.MrbAuthority.tableZHPetrol, NlGlobal.Y2026.MrbAuthority.tableZLDiesel, NlGlobal.Y2026.MrbAuthority.tableZLPetrol, NlGlobal.Y2026.Other.base26, NlGlobal.Y2026.Other.diesel26, NlGlobal.Y2026.Other.gas26, NlGlobal.Y2026.Other.other26, NlGlobal.Y2026.Other.veh26, NlGlobal.Y2026.Social.c0, NlGlobal.Y2026.Social.c1, NlGlobal.Y2026.Social.c2, NlGlobal.Y2026.Social.c3, NlGlobal.Y2026.Social.classifiedContribs, NlGlobal.Y2026.Social.companyCharges, NlGlobal.Y2026.Social.contribs, NlGlobal.Y2026.Social.householdCharges]))
  all_goals (try (intros; split <;> simp_all [Wht.chargeOf_tax, ExciseRule.toCharge_tax, VehicleTax.toChargeIn_tax, charge_tax, flatCharge_tax, Charge.withIdOpt_tax, CorpRegime.citCharge_tax, Vat.basketCharge_oecd_tax, Vat.businessCharge_oecd_tax, NlGlobal.Corporate.alDividendWht, NlGlobal.Corporate.cit, NlGlobal.Corporate.dividendCharges, NlGlobal.Corporate.p10nlSw, NlGlobal.Corporate.p10whti, NlGlobal.Corporate.p8wht, NlGlobal.Corporate.p9wht2, NlGlobal.Corporate.veDirectDividendWht, NlGlobal.Corporate.vePortfolioDividendWht, NlGlobal.Corporate.wht, NlGlobal.Other.p10nlCar, NlGlobal.Other.p10nlYear, NlGlobal.Social.c0, NlGlobal.Social.c1, NlGlobal.Social.c2, NlGlobal.Social.c3, NlGlobal.Social.controllingDirector, NlGlobal.Social.fullYearEmployeeInsuranceContribs, NlGlobal.Social.publicEmploymentContribs, NlGlobal.Social.whkAt, NlGlobal.Social.whkCharges, NlGlobal.Y2026.MrbAuthority.rules, NlGlobal.Y2026.MrbAuthority.tableDRDiesel, NlGlobal.Y2026.MrbAuthority.tableDRPetrol, NlGlobal.Y2026.MrbAuthority.tableFLDiesel, NlGlobal.Y2026.MrbAuthority.tableFLPetrol, NlGlobal.Y2026.MrbAuthority.tableFRDiesel, NlGlobal.Y2026.MrbAuthority.tableFRPetrol, NlGlobal.Y2026.MrbAuthority.tableGLDiesel, NlGlobal.Y2026.MrbAuthority.tableGLPetrol, NlGlobal.Y2026.MrbAuthority.tableGRDiesel, NlGlobal.Y2026.MrbAuthority.tableGRPetrol, NlGlobal.Y2026.MrbAuthority.tableLIDiesel, NlGlobal.Y2026.MrbAuthority.tableLIPetrol, NlGlobal.Y2026.MrbAuthority.tableNBDiesel, NlGlobal.Y2026.MrbAuthority.tableNBPetrol, NlGlobal.Y2026.MrbAuthority.tableNHDiesel, NlGlobal.Y2026.MrbAuthority.tableNHPetrol, NlGlobal.Y2026.MrbAuthority.tableOVDiesel, NlGlobal.Y2026.MrbAuthority.tableOVPetrol, NlGlobal.Y2026.MrbAuthority.tableUTDiesel, NlGlobal.Y2026.MrbAuthority.tableUTPetrol, NlGlobal.Y2026.MrbAuthority.tableZHDiesel, NlGlobal.Y2026.MrbAuthority.tableZHPetrol, NlGlobal.Y2026.MrbAuthority.tableZLDiesel, NlGlobal.Y2026.MrbAuthority.tableZLPetrol, NlGlobal.Y2026.Other.base26, NlGlobal.Y2026.Other.diesel26, NlGlobal.Y2026.Other.gas26, NlGlobal.Y2026.Other.other26, NlGlobal.Y2026.Other.veh26, NlGlobal.Y2026.Social.c0, NlGlobal.Y2026.Social.c1, NlGlobal.Y2026.Social.c2, NlGlobal.Y2026.Social.c3, NlGlobal.Y2026.Social.classifiedContribs, NlGlobal.Y2026.Social.companyCharges, NlGlobal.Y2026.Social.contribs, NlGlobal.Y2026.Social.householdCharges]))
  all_goals (try (intros; split <;> split <;> simp_all [Wht.chargeOf_tax, ExciseRule.toCharge_tax, VehicleTax.toChargeIn_tax, charge_tax, flatCharge_tax, Charge.withIdOpt_tax, CorpRegime.citCharge_tax, Vat.basketCharge_oecd_tax, Vat.businessCharge_oecd_tax, NlGlobal.Corporate.alDividendWht, NlGlobal.Corporate.cit, NlGlobal.Corporate.dividendCharges, NlGlobal.Corporate.p10nlSw, NlGlobal.Corporate.p10whti, NlGlobal.Corporate.p8wht, NlGlobal.Corporate.p9wht2, NlGlobal.Corporate.veDirectDividendWht, NlGlobal.Corporate.vePortfolioDividendWht, NlGlobal.Corporate.wht, NlGlobal.Other.p10nlCar, NlGlobal.Other.p10nlYear, NlGlobal.Social.c0, NlGlobal.Social.c1, NlGlobal.Social.c2, NlGlobal.Social.c3, NlGlobal.Social.controllingDirector, NlGlobal.Social.fullYearEmployeeInsuranceContribs, NlGlobal.Social.publicEmploymentContribs, NlGlobal.Social.whkAt, NlGlobal.Social.whkCharges, NlGlobal.Y2026.MrbAuthority.rules, NlGlobal.Y2026.MrbAuthority.tableDRDiesel, NlGlobal.Y2026.MrbAuthority.tableDRPetrol, NlGlobal.Y2026.MrbAuthority.tableFLDiesel, NlGlobal.Y2026.MrbAuthority.tableFLPetrol, NlGlobal.Y2026.MrbAuthority.tableFRDiesel, NlGlobal.Y2026.MrbAuthority.tableFRPetrol, NlGlobal.Y2026.MrbAuthority.tableGLDiesel, NlGlobal.Y2026.MrbAuthority.tableGLPetrol, NlGlobal.Y2026.MrbAuthority.tableGRDiesel, NlGlobal.Y2026.MrbAuthority.tableGRPetrol, NlGlobal.Y2026.MrbAuthority.tableLIDiesel, NlGlobal.Y2026.MrbAuthority.tableLIPetrol, NlGlobal.Y2026.MrbAuthority.tableNBDiesel, NlGlobal.Y2026.MrbAuthority.tableNBPetrol, NlGlobal.Y2026.MrbAuthority.tableNHDiesel, NlGlobal.Y2026.MrbAuthority.tableNHPetrol, NlGlobal.Y2026.MrbAuthority.tableOVDiesel, NlGlobal.Y2026.MrbAuthority.tableOVPetrol, NlGlobal.Y2026.MrbAuthority.tableUTDiesel, NlGlobal.Y2026.MrbAuthority.tableUTPetrol, NlGlobal.Y2026.MrbAuthority.tableZHDiesel, NlGlobal.Y2026.MrbAuthority.tableZHPetrol, NlGlobal.Y2026.MrbAuthority.tableZLDiesel, NlGlobal.Y2026.MrbAuthority.tableZLPetrol, NlGlobal.Y2026.Other.base26, NlGlobal.Y2026.Other.diesel26, NlGlobal.Y2026.Other.gas26, NlGlobal.Y2026.Other.other26, NlGlobal.Y2026.Other.veh26, NlGlobal.Y2026.Social.c0, NlGlobal.Y2026.Social.c1, NlGlobal.Y2026.Social.c2, NlGlobal.Y2026.Social.c3, NlGlobal.Y2026.Social.classifiedContribs, NlGlobal.Y2026.Social.companyCharges, NlGlobal.Y2026.Social.contribs, NlGlobal.Y2026.Social.householdCharges]))

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- L057 (reviewer D15 2026-12-12): the tax-prefix drop that reviewer D14 removed from the arm "2200/3000 employer contributions" on a static analysis (agentD14/vac6.py) is vacuous for all inputs: every family the arm rewrites keeps all its charges under that drop, so the plan with and without it is the same. -/
theorem dropVacuous6 : ∀ f ∈ (NlGlobal.Y2026.Social.families),
    ∀ a g p, ((f.run a g p).filter fun ch => !(["OZB eigenaren (woningen)"].any fun t => ch.tax.startsWith t)) = f.run a g p := by
  simp only [NlGlobal.Y2026.Social.families, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals (intro a g p; apply List.filter_taxPrefix_vacuous; intro c hc)
  have hw : ∀ ce r w u e b, ∀ x ∈ NlGlobal.Social.whkAt ce r w u e b, (fun n => (["OZB eigenaren (woningen)"].any fun t => n.startsWith t) = false) x.tax := by
    intro ce r w u e b x hx
    simp only [NlGlobal.Social.whkAt] at hx
    split at hx
    · split at hx
      · simp at hx
      · simp only [List.mem_singleton] at hx; subst hx; simp [charge_tax]
    · simp at hx
  have hc0 : ∀ x ∈ NlGlobal.Y2026.Social.contribs, (fun n => (["OZB eigenaren (woningen)"].any fun t => n.startsWith t) = false) x.1.name := by
    simp [NlGlobal.Y2026.Social.contribs, NlGlobal.Y2026.Social.c0, NlGlobal.Y2026.Social.c1, NlGlobal.Y2026.Social.c2,
      NlGlobal.Y2026.Social.c3, NlGlobal.Social.c0, NlGlobal.Social.c1, NlGlobal.Social.c2, NlGlobal.Social.c3,
      Contribution.withContribId]
  have hcl : ∀ g' x, x ∈ NlGlobal.Y2026.Social.classifiedContribs g' → (fun n => (["OZB eigenaren (woningen)"].any fun t => n.startsWith t) = false) x.1.name := by
    intro g' x hx
    simp only [NlGlobal.Y2026.Social.classifiedContribs] at hx
    split at hx
    · exact hc0 x hx
    · simp only [List.mem_map] at hx
      obtain ⟨⟨c', o, st⟩, hy, rfl⟩ := hx
      have := hc0 _ hy
      repeat' split
      all_goals simp_all
  have hpub : ∀ g' i xs x, (∀ y ∈ xs, (fun n => (["OZB eigenaren (woningen)"].any fun t => n.startsWith t) = false) y.1.name) →
      x ∈ NlGlobal.Social.publicEmploymentContribs g' i xs → (fun n => (["OZB eigenaren (woningen)"].any fun t => n.startsWith t) = false) x.1.name := by
    intro g' i xs x hxs hx
    simp only [NlGlobal.Social.publicEmploymentContribs] at hx
    split at hx
    · exact hxs x hx
    · simp only [List.mem_map] at hx
      obtain ⟨⟨c', o, st⟩, hy, rfl⟩ := hx
      have := hxs _ hy
      repeat' split
      all_goals simp_all [Contribution.withContribId]
  have hfy : ∀ g' age xs x, x ∈ NlGlobal.Social.fullYearEmployeeInsuranceContribs g' age xs → x ∈ xs := by
    intro g' age xs x hx
    simp only [NlGlobal.Social.fullYearEmployeeInsuranceContribs] at hx
    split at hx
    · exact (List.mem_filter.mp hx).1
    · exact hx
  simp only [List.mem_append] at hc
  rcases hc with (hc | hc) | hc
  · simp only [NlGlobal.Y2026.Social.householdCharges] at hc
    split at hc
    · simp at hc
    · simp only [List.mem_flatMap] at hc
      obtain ⟨⟨ad, i⟩, _, hc⟩ := hc
      split at hc
      · simp at hc
      · simp only [List.mem_map] at hc
        obtain ⟨⟨c', o, st⟩, hy, rfl⟩ := hc
        exact hpub _ _ _ _ (fun y hy => hcl _ y hy) (hfy _ _ _ _ hy)
  · simp only [NlGlobal.Y2026.Social.companyCharges] at hc
    split at hc
    · simp at hc
    · simp only [List.mem_map] at hc
      obtain ⟨⟨c', o, st⟩, hy, rfl⟩ := hc
      exact hcl _ _ hy
  · simp only [NlGlobal.Social.whkCharges] at hc
    split at hc
    · simp at hc
    · split at hc
      · exact hw _ _ _ _ _ _ c hc
      · simp only [List.mem_flatMap] at hc
        obtain ⟨_, _, hc⟩ := hc
        split at hc
        · simp at hc
        · simp only [List.mem_map] at hc
          obtain ⟨c', hc', rfl⟩ := hc
          exact hw _ _ _ _ _ _ c' hc'

end L057D15

end NlGlobal.Y2026

namespace NlGlobal
open TaxKernel TaxKernel.Global

/-- Netherlands with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem dated_base : dated.base = model := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard modelledYears dated.forYear == [2025, 2026]

end NlGlobal
