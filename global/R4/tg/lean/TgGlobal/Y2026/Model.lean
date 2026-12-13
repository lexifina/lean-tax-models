import TgGlobal.Model
import TgGlobal.Y2026.Req75FolleEnchere

/-!
# TG: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/tg.json` (unchanged rows) by the bulk builder. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/tg_cfg.json`.

| 2025 family | 2026 |
|---|---|
| 5123 customs import duties | same (B): WTO IDB applied tariff notified for 2026 (HS 2022, member C768) read with research_m/idb5.py --year 2026 (cache customs/ |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).

L057 (reviewer D12 2026-12-12): the customs arm's tax-prefix drop is gone: every customs charge carries its rule's name (kernel TariffRule.charges_tax) and no rule name starts with a dropped prefix (#guard below), so it kept every charge (customsFamily_filter_vacuous).
-/

namespace TgGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((TgGlobal.model.families.filter fun f => ["5123 customs import duties"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Retenue sur les produits de placements à revenus fixes (intérêts), personnes physiques (13 %, libératoire)", "Retenue sur les revenus de capitaux mobiliers (produits distribués)", "Retenue à la source (non-résidents)", "Taxe sur les plus-values de cession d'immeubles et d'actions ou parts sociales (7 %, libératoire)", "Impôt sur les sociétés", "Assurance maladie obligatoire (employer share)", "CNSS employer contributions", "Taxes foncières", "Droits de mutation à titre gratuit (successions, donations)", "Droits d'enregistrement et d'immatriculation (ventes d'immeubles)", "Taxe sur la valeur ajoutée", "Droit d'accises sur les produits pétroliers", "Droits d'accises (autres boissons alcoolisées)", "Droits d'accises (bières)", "Droits d'accises (boissons non alcoolisées sucrées)", "Droits d'accises (tabacs)", "Patente (rate of the turnover bracket on the whole turnover; commerce column)", "Taxe sur les véhicules à moteur (TVM; passenger vehicles by fiscal horsepower)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5123 customs import duties" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ "; 2026: WTO IDB applied tariff notified for 2026 (HS 2022, member C768) read with research_m/idb5.py --year 2026 (cache customs/cache/idb/C768_2026, 73 requests) for the 22 HS6 of customs/packs/tg.json and compared row by row with the 2025 notification the model uses (research_r/cmp_all_r6.py C768): 50 ... (Reviewer R6; builder B7, B)" } })
  | "5121 droits d'accises (CGI art. 240-246)" =>
    .same "LF arts. 7-19 specific measures) and the Journal officiel API (laws 2026-001 to 2026-019 complete and none fiscal; ordinances 2025-26 none fiscal; 222 decrees 2025-26, none setting a tax rate). Droits d accises and DAPP (CGI arts. 240-246) not amended by LF 2026. (Reviewer R8; builder B9, B)"
  | "1200 impôt sur les sociétés" =>
    .same "LF arts. 7-19 specific measures) and the Journal officiel API (laws 2026-001 to 2026-019 complete and none fiscal; ordinances 2025-26 none fiscal; 222 decrees 2025-26, none set ...; LF arts. 7-19 specific measures) and the Journal officiel API (laws 2026-001 to 2026-019 complete and none fiscal; ordinances 2025-26 none fiscal; 222 decrees 2025-26, none set ... (Reviewer R8; builder B9, B)"
  | "1100 Retenue sur les revenus de capitaux mobiliers (produits distribués)" =>
    .same "LF arts. 7-19 specific measures) and the Journal officiel API (laws 2026-001 to 2026-019 complete and none fiscal; ordinances 2025-26 none fiscal; 222 decrees 2025-26, none setting a tax rate). CGI art. 79 (13 %) not amended. (Reviewer R8; builder B9, B)"
  | "1100 Retenue sur les produits de placements à revenus fixes (intérêts), personnes physiques (13 %, libératoire)" =>
    .same "LF arts. 7-19 specific measures) and the Journal officiel API (laws 2026-001 to 2026-019 complete and none fiscal; ordinances 2025-26 none fiscal; 222 decrees 2025-26, none setting a tax rate). CGI art. 80 (13 % individuals) not amended. (Reviewer R8; builder B9, B)"
  | "1100 Taxe sur les plus-values de cession d'immeubles et d'actions ou parts sociales (7 %, libératoire)" =>
    .same "LF arts. 7-19 specific measures) and the Journal officiel API (laws 2026-001 to 2026-019 complete and none fiscal; ordinances 2025-26 none fiscal; 222 decrees 2025-26, none setting a tax rate). CGI arts. 82-90 (7 % final) not amended. (Reviewer R8; builder B9, B)"
  | "4100 Taxes foncières" =>
    .same "LF arts. 7-19 specific measures) and the Journal officiel API (laws 2026-001 to 2026-019 complete and none fiscal; ordinances 2025-26 none fiscal; 222 decrees 2025-26, none setting a tax rate). Taxes foncieres arts. 275-276 (7,5 % built on the revenu net cadastral, 0,5 % unbuilt) not amended. (Reviewer R8; builder B9, B)"
  | "4400 Droits d'enregistrement et d'immatriculation (ventes d'immeubles)" =>
    .same "LF arts. 7-19 specific measures) and the Journal officiel API (laws 2026-001 to 2026-019 complete and none fiscal; ordinances 2025-26 none fiscal; 222 decrees 2025-26, none setting a tax rate). (Reviewer R8; builder B9, B)"
  | "4300 Droits de mutation à titre gratuit (successions, donations)" =>
    .same "LF arts. 7-19 specific measures) and the Journal officiel API (laws 2026-001 to 2026-019 complete and none fiscal; ordinances 2025-26 none fiscal; 222 decrees 2025-26, none setting a tax rate). Arts. 414, 419, 420 not amended. (Reviewer R8; builder B9, B)"
  | "5200 Patente (rate of the turnover bracket on the whole turnover; commerce column)" =>
    .same "LF arts. 7-19 specific measures) and the Journal officiel API (laws 2026-001 to 2026-019 complete and none fiscal; ordinances 2025-26 none fiscal; 222 decrees 2025-26, none setting a tax rate). Patente (CGI Livre II arts. 250, 252, 254) not amended. (Reviewer R8; builder B9, B)"
  | "5200 Taxe sur les véhicules à moteur (TVM; passenger vehicles by fiscal horsepower)" =>
    .same "LF arts. 7-19 specific measures) and the Journal officiel API (laws 2026-001 to 2026-019 complete and none fiscal; ordinances 2025-26 none fiscal; 222 decrees 2025-26, none setting a tax rate). TVM (arts. 154, 159, 162) not amended. (Reviewer R8; builder B9, B)"
  | "5111 Taxe sur la valeur ajoutée" =>
    .same "Reviewer R8: OTR Cahier fiscal \"Principales dispositions de la loi de finances 2026\" (official summary of every CGI/LPF article the LF 2026 amends: CGI arts. 35-37 gambling gains, 95-2, 120, 171 ter, 183 bis, 197, 271, 407, 411, 443, 641, 642; LF arts. 7-19 specific measures) and the Journal officiel API (laws 2026-001 to 2026-019 complete and none fiscal; ordinances 2025-26 none fiscal; 222 decrees 2025-26, none setting a tax rate). Gap: JO issues after 3.12.2025 are not online, so a December 2025 LFR is not excluded. Grade B. TVA 18 % (art. 195) unchanged. LF 2026 art. 18: new VAT exemption for feed (provenderie) for local livestock and fishery products and for sales of those products processed by registered operators; art. 197-2: no VAT deduction on any restaurant, lodging, reception and show expenses (was only for managers and staff); art. 183 bis: VAT on digital services of non-residents by regulation. NOT BUILDABLE from the inputs: no purchase kind for locally processed livestock/fishery products; deduction rules not modelled. | earlier: pass 3 brief: not read. Unlock: Loi de finances gestion 2026 (Togo) VAT .same (18 %); the LF 2026 art. 18 exemption is not buildable: listed (reviewer R8; builder B9, B)"
  | "2200 CNSS employer contributions" => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"
  | "2200 Assurance maladie obligatoire (employer share)" => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"
  | _ => .unknown

/-- 2026-11-30: CGI arts. 14-16, 74, 77 (OTR consolidation 2025; loi n° 2025-002 art. 21 leaves them unchanged for
2026): rent of built property is property income (art. 14); art. 16 deducts a standard 50 % of the gross rent (and the
property tax paid, unless real expenses are elected: neither is an input here); art. 77 applies the art. 74 barème to the net
property income, as its own category, as the model taxes wages and pensions each on its own base (base rounded down to the
thousand, tax to the ten: `TgTax.taxOnBase`). A couple's household rent is split half each (kernel convention). -/
def rentFamily : Family :=
  { name := "1100 IRPP revenus fonciers (CGI arts. 14-16, 74, 77)", covers := [],
    run := fun _ g _ =>
      if g.entity == .company || g.household.rentalIncome ≤ 0 then [] else
      let r := g.household.rentalIncome
      let shares : List Int := if 2 ≤ g.household.adults.length then [half1 r, half2 r] else [r]
      shares.zipIdx.filterMap fun (x, i) =>
        let base := x / 2
        let t := TgTax.taxOnBase base
        if t ≤ 0 then none else
        some (flatCharge .pit "IRPP revenus fonciers" t (event := s!"adult {i + 1} rent") (base := base)
          (statute := "CGI arts. 14, 16 (forfait 50 %), 74 (barème), 77; property tax paid and the real-expense election not input")) }

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    extra := [Req75FolleEnchere.family], -- the rent is charged in the income-tax line (TgTax.rentTax) for 2025 and 2026: the owner's whole rent on one art. 74 base
    pit := .same "Reviewer R8: OTR Cahier fiscal \"Principales dispositions de la loi de finances 2026\" (official summary of every CGI/LPF article the LF 2026 amends: CGI arts. 35-37 gambling gains, 95-2, 120, 171 ter, 183 bis, 197, 271, 407, 411, 443, 641, 642; LF arts. 7-19 specific measures) and the Journal officiel API (laws 2026-001 to 2026-019 complete and none fiscal; ordinances 2025-26 none fiscal; 222 decrees 2025-26, none setting a tax rate). Gap: JO issues after 3.12.2025 are not online, so a December 2025 LFR is not excluded. Grade B. IRPP scale and salary rules not amended. New in LF 2026 (not modelled): gambling gains above 500 000 F per gain are BNC taxed by a 5 % final withholding (CGI arts. 35-37, LPF 99 bis). | earlier: pass 3 brief: not read. Unlock: Loi de finances gestion 2026 (Togo) (reviewer R8; builder B9, B)",
    families := familyYear,
    absent := [{ oecd := .wealth, why := "LF arts. 7-19 specific measures) and the Journal officiel API (laws 2026-001 to 2026-019 complete and none fiscal; ordinances 2025-26 none fiscal; 222 decrees 2025-26, none setting a tax rate). (builder B9, apply_same)" }],
    notes := ["TG 2026: kernel 2.10.0 dated model; family statuses in TgGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => [] ++ Req75FolleEnchere.unsupported g ++ droppedNotes args g ++ ((if g.consumption.isEmpty then [] else ["LF 2026 art. 18: VAT exemption for feed for local livestock and fishery products and for sales of those products processed by registered operators: not modelled (no such purchase kind)"]) ++ (if g.entity != .company then [] else ["LF 2026: no VAT deduction on restaurant, lodging, reception and show expenses (art. 197-2) and VAT on digital services of non-residents (art. 183 bis): not modelled"])) }

/-- Décret n° 2023-096/PR (assurance maladie universelle) art. 19 (official text read by character recognition): for
pensioners "Le taux de cotisations est fixé à 5% du montant de la pension mensuelle soumise à cotisation", withheld by
the paying fund (art. 38). Code général des impôts art. 74: compulsory social contributions come off the income before
the pension abatement of arts. 27 and 76, so the income tax on the pension is recomputed on the pension less the
contribution. The loi de finances 2026 was not read for changes. -/
def amuPensionFamily26 : Family :=
  { name := "2100 AMU: cotisation des pensionnés (5 %)", covers := [],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      (g.household.adults.zipIdx.flatMap fun (a, i) =>
        if a.pension ≤ 0 then [] else
        let amu := divR .down (5 * a.pension) 100
        let less := TgTax.pensionTax (a.pension - amu) - TgTax.pensionTax a.pension
        [charge .sscEmployee "AMU: cotisation des pensionnés (5 %)" a.pension id (fun _ => amu)
          (event := s!"adult {i + 1}") (level := .social)
          (statute := "Décret n° 2023-096/PR arts. 18, 19, 38: 5 % of the pension")] ++
        (if less == 0 then [] else
          [flatCharge .pit "IRPP: cotisation AMU déduite de la pension (CGI art. 74)" less (base := amu)
            (statute := "CGI arts. 27, 74, 76: the compulsory contribution is deducted before the pension abatement")])) }

def model : GlobalModel :=
  { TgGlobal.model.forYear plan with
    families := (TgGlobal.model.forYear plan).families ++ [amuPensionFamily26] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (TgGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["5123 customs import duties"].all fun n => (TgGlobal.model.families.filter (·.name == n)).length == 1
-- provenance: property (L057 reviewer D12: on the base and year models, picking a family by its typed id (`isFamily`) selects exactly the families its name did)
#guard TgGlobal.model.families.all fun f => (f.name == TgGlobal.patente.name) == f.isFamily TgGlobal.patente
#guard model.families.all fun f => (f.name == TgGlobal.patente.name) == f.isFamily TgGlobal.patente
#guard TgGlobal.model.families.all fun f => (f.name == TgGlobal.pv.name) == f.isFamily TgGlobal.pv
#guard model.families.all fun f => (f.name == TgGlobal.pv.name) == f.isFamily TgGlobal.pv
#guard TgGlobal.model.families.all fun f => (f.name == TgGlobal.regImm.name) == f.isFamily TgGlobal.regImm
#guard model.families.all fun f => (f.name == TgGlobal.regImm.name) == f.isFamily TgGlobal.regImm
#guard TgGlobal.model.families.all fun f => (f.name == TgGlobal.tvm.name) == f.isFamily TgGlobal.tvm
#guard model.families.all fun f => (f.name == TgGlobal.tvm.name) == f.isFamily TgGlobal.tvm
-- provenance: property (L057 reviewer D12: no customs rule's name starts with a prefix the plan dropped, so the drop kept every customs charge: kernel customsFamily_filter_vacuous)
#guard [TgGlobal.tariff].all fun t => !(["Retenue sur les produits de placements à revenus fixes (intérêts), personnes physiques (13 %, libératoire)", "Retenue sur les revenus de capitaux mobiliers (produits distribués)", "Retenue à la source (non-résidents)", "Taxe sur les plus-values de cession d'immeubles et d'actions ou parts sociales (7 %, libératoire)", "Impôt sur les sociétés", "Assurance maladie obligatoire (employer share)", "CNSS employer contributions", "Taxes foncières", "Droits de mutation à titre gratuit (successions, donations)", "Droits d'enregistrement et d'immatriculation (ventes d'immeubles)", "Taxe sur la valeur ajoutée", "Droit d'accises sur les produits pétroliers", "Droits d'accises (autres boissons alcoolisées)", "Droits d'accises (bières)", "Droits d'accises (boissons non alcoolisées sucrées)", "Droits d'accises (tabacs)", "Patente (rate of the turnover bracket on the whole turnover; commerce column)", "Taxe sur les véhicules à moteur (TVM; passenger vehicles by fiscal horsepower)"].any fun d => t.name.startsWith d)
end TgGlobal.Y2026

namespace TgGlobal
open TaxKernel TaxKernel.Global

/-- TG with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end TgGlobal
