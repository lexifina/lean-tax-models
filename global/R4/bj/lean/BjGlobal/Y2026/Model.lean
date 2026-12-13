import BjGlobal.Model
import BjGlobal.Y2026.FamilyBenefits
import TaxKernel.Keys
import TaxKernel.KeyRead
import BjGlobal.FamilyIds

/-!
# BJ: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/bj.json` (unchanged rows) by the bulk builder. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/bj_cfg.json`.

| 2025 family | 2026 |
|---|---|
| 5123 customs import duties | same (B): WTO IDB applied tariff notified for 2026 (HS 2022, member C204) read with research_m/idb5.py --year 2026 (cache customs/ |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).

L057 (reviewer D12 2026-12-12): the customs arm's tax-prefix drop is gone: every customs charge carries its rule's name (kernel TariffRule.charges_tax) and no rule name starts with a dropped prefix (#guard below), so it kept every charge (customsFamily_filter_vacuous).
-/

namespace BjGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((BjGlobal.model.families.filter fun f => ["5123 customs import duties"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["IRCM on dividends (10 %)", "IRCM on interest from claims and deposits (15 %)", "Impôt sur les revenus fonciers (12 %)", "Retenue à la source (non-résidents)", "Taxe sur les plus-values immobilières (5 % of the gain)", "Impôt sur les sociétés", "CNSS employer contributions (family benefits 9 %, pensions 6,4 %, occupational risks 1 %)", "Versement patronal sur salaires (4 %)", "Taxe foncière unique (default rates 6 % built on rental value, 5 % unbuilt on administrative value)", "Registration duty on gifts inter vivos (5 %)", "Registration duty on transfers of immovable property (5 %)", "Taxe sur la valeur ajoutée", "Taxe sur les boissons alcoolisées", "Taxe sur les boissons non alcoolisées", "Taxe sur les produits pétroliers", "Taxe sur les tabacs", "Contribution des patentes (fixed duty on turnover + proportional duty on rental value; Cotonou, 1st zone)", "Taxe sur les véhicules à moteur (private vehicles by fiscal horsepower; company passenger cars)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5123 customs import duties" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ "; 2026: WTO IDB applied tariff notified for 2026 (HS 2022, member C204) read with research_m/idb5.py --year 2026 (cache customs/cache/idb/C204_2026, 73 requests) for the 22 HS6 of customs/packs/bj.json and compared row by row with the 2025 notification the model uses (research_r/cmp_all_r6.py C204): 50 ... (Reviewer R6; builder B7, B)" } })
  | "1200 impôt sur les sociétés" =>
    .same "LFR 2026 art. 3 adds art. 69-10 b): profits neither distributed nor invested within three years taxed as distributed (IRCM art. 86 3) 15 %; 7,5 % if regularised by 31.12.2026): ...; Art. 142 20 % (non-residents), art. 86 1) 5 % dividends to non-residents, art. 88 15 % interest: unchanged. (Reviewer R8; builder B9, B)"
  | "4300 Registration duty on gifts inter vivos (5 %)" =>
    .same "Art. 394 2) gifts 5 % unchanged. (Reviewer R8; builder B9, B)"
  | "5200 Contribution des patentes (fixed duty on turnover + proportional duty on rental value; Cotonou, 1st zone)" =>
    .same "Patente arts. 202 (70 000 / 60 000 F up to 1 bn, + 10 000 F per further bn) and 205 (Cotonou 17 %, minimum a third of the fixed duty) unchanged. (Reviewer R8; builder B9, B)"
  | "5200 Taxe sur les véhicules à moteur (private vehicles by fiscal horsepower; company passenger cars)" =>
    .same "TVM art. 168 (20 000 / 30 000 / 40 000 / 60 000 F; company cars 150 000 / 200 000 F) unchanged. (Reviewer R8; builder B9, B)"
  | "1100 IRCM on dividends (10 %)" =>
    .same "IRCM art. 86 2) 10 % unchanged. (Reviewer R8; builder B9, B)"
  | "1100 IRCM on interest from claims and deposits (15 %)" =>
    .same "IRCM art. 88 15 % unchanged. (Reviewer R8; builder B9, B)"
  | "1100 Impôt sur les revenus fonciers (12 %)" =>
    .same "IRF art. 104 12 % + 4 000 F ORTB unchanged. (Reviewer R8; builder B9, B)"
  | "1100 Taxe sur les plus-values immobilières (5 % of the gain)" =>
    .same "TPVI art. 115 5 % of the gain, at least 1 % of the price, unchanged. (Reviewer R8; builder B9, B)"
  | "3000 Versement patronal sur salaires (4 %)" =>
    .same "VPS art. 194 4 % (2 % private schools) unchanged. (Reviewer R8; builder B9, B)"
  | "2200 CNSS employer contributions (family benefits 9 %, pensions 6,4 %, occupational risks 1 %)" =>
    .same "CNSS Benin page \"Recouvrement\" as served on 20.11.2026 (world/B07-west-africa-fr-pt/bj/law/w5/bj_cnss_recouvrement.html): family benefits 9 %, occupational risks 1-4 %, pensions 10 % of which 6,4 % employer: the modelled rates. Grade B (official page current in November 2026). (Reviewer R8; builder B9, B)"
  | "4100 Taxe foncière unique (default rates 6 % built on rental value, 5 % unbuilt on administrative value)" =>
    .same "TFU art. 159 default rates 6 % built, 5 % unbuilt unchanged; (Reviewer R8; builder B9, B)"
  | "4400 Registration duty on transfers of immovable property (5 %)" =>
    .same "Art. 331 5 % (as amended by LF 2024: company acquisitions up to 50 000 000 F registered free, not modelled) unchanged in 2026. (Reviewer R8; builder B9, B)"
  | "5111 Taxe sur la valeur ajoutée" =>
    .same "Reviewer R8: official CGI 2026 edition (updated for LF 2026, loi 2025-22 of 8.12.2025; each article tagged with the finance laws that changed it: LF 2026 changed only arts. 64, 156, 247, 254), the LF 2026 text and the LFR 2026 (loi 2026-10 of 24.6.2026) read; DGI list of finance laws: no LFR 2025. TVA 18 % (art. 241) unchanged; LF 2026 arts. 16-17 change deduction exclusions (art. 247) and refunds (art. 254), not modelled. LF 2026 art. 5: new four-wheeled vehicles imported, made or sold new in Benin are VAT-exempt (and their customs value is abated 90 %, hybrids 95 %, electric 99 %) from 1.1 to 31.12.2026 (whether LF 2025 had the same measure not checked). NOT BUILDABLE as a plain rate: needs a new-vehicle purchase kind; the customs abatement also bears on entry 19 (IDB rates do not show it). | earlier: pass 3 brief: not read. Unlock: Loi de finances 2026 (Benin), CGI 2026 VAT .same (18 %); the 2026 new-vehicle exemption is not buildable: listed (reviewer R8; builder B9, B)"
  | "5121 taxes spécifiques (CGI 2023 art. 275-283)" =>
    .same "Reviewer R8: official CGI 2026 edition (updated for LF 2026, loi 2025-22 of 8.12.2025; each article tagged with the finance laws that changed it: LF 2026 changed only arts. 64, 156, 247, 254), the LF 2026 text and the LFR 2026 (loi 2026-10 of 24.6.2026) read; DGI list of finance laws: no LFR 2025. Taxe sur certains produits art. 277 as amended by LF 2025 (in force 1.1.2025): tobacco products 40 %, alcoholic drinks 15 % (one rate), non-alcoholic 7 %, energy drinks 20 %; the 2025 model (CGI 2023) charges tobacco 50 %, beer 20 %, wine 40 %, spirits 45 % (2025-model error, errata). Petroleum tax art. 283 (super 65 F/l, gas-oil 20 F/l) unchanged; LF 2026 changes none of these. | earlier: pass 3 brief: not read. Unlock: Loi de finances 2026 (Benin), CGI 2026 After BJ 2025-FIX-1 the 2025 model has the LF 2025 rates (tobacco 40 %, alcoholic drinks 15 %), which LF 2026 and LFR 2026 keep: the family is the same (reviewer R8; builder B9, B)"
  | "4400 Droit de timbre (reviewer Z1)" => .same "reviewer RS 2026-11-23: Reviewer RS: CGI 2026 edition (research src bj/r8/cgi2026.txt) arts. 399-446 read (droit de timbre). Art. 423 (receipt stamp) was last modified by LF 2025 (in force 1.1.2025), so 2025 and 2026 are identical; R8 found no stamp article amended by LF 2026 or LFR 2026. Fixed dimension stamp 1 200 F per sheet whatever the size (art. 410). Bills 1 F per 1 000 F or part (art. 415). Receipt stamp: 100 F per receipt, plus 1 % of the whole cash payment above 100 000 F collected by the payee (art. 423 s. 4). The State's own acts are borne by the citizen (art. 403). Exempt (art. 402): insurance contracts, employment contracts, shares and bonds, micro-credit loans under 2 000 000 F, acts between authorities. (reviewer Z1)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "Reviewer R8: official CGI 2026 edition (updated for LF 2026, loi 2025-22 of 8.12.2025; each article tagged with the finance laws that changed it: LF 2026 changed only arts. 64, 156, 247, 254), the LF 2026 text and the LFR 2026 (loi 2026-10 of 24.6.2026) read; DGI list of finance laws: no LFR 2025. ITS art. 125 (0/10/15/19/30 %, ORTB 1 000 + 3 000 F), IRCM arts. 86 2) 10 % and 88 15 %, IRF art. 104 12 % + 4 000 F: the modelled values; neither LF 2026 nor LFR 2026 touches them. | earlier: pass 3 brief: not read. Unlock: Loi de finances 2026 (Benin), CGI 2026 (reviewer R8; builder B9, B)",
    families := familyYear,
    absent := [{ oecd := .wealth, why := "official CGI 2026 edition (updated for LF 2026, loi 2025-22 of 8.12.2025; each article tagged with the finance laws that changed it: LF 2026 changed only arts. 64, 156, 247, 254), the LF 2026 text ... (builder B9, apply_same)" }],
    notes := ["BJ 2026: kernel 2.10.0 dated model; family statuses in BjGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => BjGlobal.Z1Records5.notes26 g ++ [] ++ droppedNotes args g ++ (BjGlobal.consumptionNotes g ++ (if g.consumption.isEmpty then [] else ["LF 2026 (loi 2025-22) art. 5: new four-wheeled vehicles VAT-exempt from 1.1 to 31.12.2026, customs value abated 90 % (hybrid 95 %, electric 99 %): not modelled (no new-vehicle purchase kind)"]) ++ (if g.entity != .company then [] else ["LFR 2026 (loi 2026-10): profits neither distributed nor invested within three years taxed as distributed (art. 69-10 b), gains of non-residents on shares of Benin companies (art. 81) and platform withholding on lets (art. 106-9): not modelled"])) }

/-- IRCM on profits neither distributed nor invested within three years (2 Dec 2026). Code général des impôts
art. 69 point 10 b) as rewritten by the loi n° 2026-10 du 24 juin 2026 portant loi de finances rectificative
(art. 3; text of the Direction générale des impôts, impots.bj, read 2 Dec 2026 through OCR): subject to the impôt sur
le revenu des capitaux mobiliers are «les bénéfices et réserves non distribués, capitalisés ou non ... n'ayant pas
servi à un investissement dans l'entreprise dans les trois années suivant la clôture de l'exercice fiscal au cours
duquel ils ont été réalisés»; art. 83 point 10 (base: the cumulative undistributed distributable profits of the
balance sheet, less the legal reserve, profits already taxed, losses and capital restructuring); art. 86 point 3
(15 %); art. 91 point 1 (paid by «le 31 mars de l'année suivant l'expiration du délai de trois (3) ans»).
Art. 7 of the same law: companies whose such profits, «antérieurs à l'entrée en vigueur de la présente loi, qui
régularisent leur situation avant le 31 décembre 2026 bénéficient d'un taux réduit d'imposition égal à 7,5 %».
On the 2026 key the three years have run for profits of the years closed in 2022 or before: the company's
`retainedProfits2022`, `retainedProfits2021` and `retainedProfits2020` (each the distributable profit of that year
still undistributed and not invested, net of the art. 83 deductions) are charged at the 7.5 % of art. 7, the
regularisation being taken as made in 2026. Profits of 2023 (`retainedProfits2023`) fall due on 31 March 2027 and
are not charged on this key (listed). The later set-off against the withholding on an effective distribution is
not modelled. -/
def bjCompanyJson (g : CanonGlobal) : Lean.Json :=
  match g.raw.getObjVal? TaxKernel.K.«company».name with
  | .ok j => j
  | .error _ => Lean.Json.null

def ircmNonDistribues26 : Family :=
  { name := "1200 IRCM sur les bénéfices non distribués ni investis (CGI art. 69-10 b)", covers := [.cit],
    run := fun _ g _ =>
      if g.entity != .company then [] else
      let j := bjCompanyJson g
      let b := max 0 (TaxKernel.K.«retainedProfits2022».int j) + max 0 (TaxKernel.K.«retainedProfits2021».int j) + max 0 (TaxKernel.K.«retainedProfits2020».int j)
      let due := divR .down (75 * b) 1000
      if due ≤ 0 then [] else
      [flatCharge .cit "IRCM, bénéfices non distribués ni investis dans les trois ans" due (base := b)
        (statute := "CGI arts. 69-10 b), 83-10, 86-3 (loi 2026-10 arts. 3, 5); loi 2026-10 art. 7: 7,5 % for earlier profits regularised before 31 December 2026")] }

def ircmNonDistribuesNotes26 (g : CanonGlobal) : List String :=
  if g.entity == .company && TaxKernel.K.«retainedProfits2023».int (bjCompanyJson g) > 0 then
    ["1200 IRCM (CGI art. 69-10 b): profits of 2023 not distributed nor invested fall due on 31 March 2027 at 15 %: not charged on the 2026 key"] else []

def model : GlobalModel :=
  ({ BjGlobal.model.forYear plan with
    families := (BjGlobal.model.forYear plan).families ++ [ircmNonDistribues26],
    unsupported := fun args g => (BjGlobal.model.forYear plan).unsupported args g ++ ircmNonDistribuesNotes26 g } : GlobalModel).withBenefits
    [FamilyBenefits.rule]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (BjGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["5123 customs import duties"].all fun n => (BjGlobal.model.families.filter (·.name == n)).length == 1
-- provenance: property (L057 reviewer D12: no customs rule's name starts with a prefix the plan dropped, so the drop kept every customs charge: kernel customsFamily_filter_vacuous)
#guard [BjGlobal.tariff].all fun t => !(["IRCM on dividends (10 %)", "IRCM on interest from claims and deposits (15 %)", "Impôt sur les revenus fonciers (12 %)", "Retenue à la source (non-résidents)", "Taxe sur les plus-values immobilières (5 % of the gain)", "Impôt sur les sociétés", "CNSS employer contributions (family benefits 9 %, pensions 6,4 %, occupational risks 1 %)", "Versement patronal sur salaires (4 %)", "Taxe foncière unique (default rates 6 % built on rental value, 5 % unbuilt on administrative value)", "Registration duty on gifts inter vivos (5 %)", "Registration duty on transfers of immovable property (5 %)", "Taxe sur la valeur ajoutée", "Taxe sur les boissons alcoolisées", "Taxe sur les boissons non alcoolisées", "Taxe sur les produits pétroliers", "Taxe sur les tabacs", "Contribution des patentes (fixed duty on turnover + proportional duty on rental value; Cotonou, 1st zone)", "Taxe sur les véhicules à moteur (private vehicles by fiscal horsepower; company passenger cars)"].any fun d => t.name.startsWith d)
-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard BjGlobal.model.families.all fun f => (f.name == "1100 IRCM on dividends (10 %)") == (f.id == some BjGlobal.FamilyIds.fam1100IrcmOnDividends10)
#guard model.families.all fun f => (f.name == "1100 IRCM on dividends (10 %)") == (f.id == some BjGlobal.FamilyIds.fam1100IrcmOnDividends10)
end BjGlobal.Y2026

namespace BjGlobal
open TaxKernel TaxKernel.Global

/-- BJ with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end BjGlobal
