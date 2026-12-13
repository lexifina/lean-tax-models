import MlGlobal.Model

/-!
# ML: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/ml.json` (reviewer R6 row ml 20 by builder B7; reviewer R7 rows ml pit, 0, 2, 3, 6, 7, 9-15 and the 2025-fix families of Ord. 2025-007 by builder B8). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/ml_cfg.json`.

| 2025 family | 2026 |
|---|---|
| 5111 Taxe sur la valeur ajoutée | same (B): Reviewer R7: complete screen of the Journal officiel 2025-26 (89 issues on sgg-mali.ml, to JO 2026-26; every Ordo |
| 1200 Impôt sur les sociétés | same (B): Reviewer R7: complete screen of the Journal officiel 2025-26 (89 issues on sgg-mali.ml, to JO 2026-26; every Ordo |
| 1100 Impôt sur les revenus de valeurs mobilières, dividends (10 %) | same (B): Reviewer R7: complete screen of the Journal officiel 2025-26 (89 issues on sgg-mali.ml, to JO 2026-26; every Ordo |
| 1100 Impôt sur les revenus de valeurs mobilières, interest on deposits and current accounts (9 %) | same (B): Reviewer R7: complete screen of the Journal officiel 2025-26 (89 issues on sgg-mali.ml, to JO 2026-26; every Ordo |
| 1100 Impôt sur les revenus fonciers (12 % of gross rent) | same (B): Reviewer R7: complete screen of the Journal officiel 2025-26 (89 issues on sgg-mali.ml, to JO 2026-26; every Ordo |
| 1100 Taxe sur les plus-values de cession réalisées par les particuliers, shares (7 %) | same (B): Reviewer R7: complete screen of the Journal officiel 2025-26 (89 issues on sgg-mali.ml, to JO 2026-26; every Ordo |
| 3000 Contribution forfaitaire à la charge des employeurs (3,5 %) | same (B): Reviewer R7: complete screen of the Journal officiel 2025-26 (89 issues on sgg-mali.ml, to JO 2026-26; every Ordo |
| 3000 Taxe de formation professionnelle (2 %) | same (B): Reviewer R7: complete screen of the Journal officiel 2025-26 (89 issues on sgg-mali.ml, to JO 2026-26; every Ordo |
| 3000 Taxe-emploi jeunes (2 %) | same (B): Reviewer R7: complete screen of the Journal officiel 2025-26 (89 issues on sgg-mali.ml, to JO 2026-26; every Ordo |
| 5112 Contribution spéciale de Solidarité | same (B): Reviewer R7: complete screen of the Journal officiel 2025-26 (89 issues on sgg-mali.ml): Ord. 2025-007 of 7.2.202 |
| 5121 Contribution spéciale sur la consommation des boissons alcoolisées | same (B): Reviewer R7: complete screen of the Journal officiel 2025-26 (89 issues on sgg-mali.ml): Ord. 2025-007 of 7.2.202 |
| 5123 customs import duties | same (B): WTO IDB applied tariff notified for 2026 (HS 2022, member C466) read with research_m/idb5.py --year 2026 (cache customs/ |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).

L057 (reviewer D12 2026-12-12): 11 arm(s) whose every tax-prefix drop was vacuous are `.same` again: each dropped tax is made at one site, in a def the arm's 2025 family does not reach (agentD12/vac3.py R1-R6), so the filter kept every charge and `Family.reuse` cites the evidence exactly as the arm did.

L057 (reviewer D14 2026-12-12): in 1 arm(s) every tax-prefix drop was vacuous and is gone: each dropped tax is made only in defs the arm's family does not reach (agentD14/vac6.py: agentD12/vac3.py / vac4.py R1-R7, with an inline family taken as its own struct literal, structure fields and local binders not counted as references, and no use of the earlier charges by the family), so the filter kept every charge.
-/

namespace MlGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((MlGlobal.model.families.filter fun f => ["5123 customs import duties", "5111 Taxe sur la valeur ajoutée", "1200 Impôt sur les sociétés", "1100 Impôt sur les revenus de valeurs mobilières, dividends (10 %)", "1100 Impôt sur les revenus de valeurs mobilières, interest on deposits and current accounts (9 %)", "1100 Impôt sur les revenus fonciers (12 % of gross rent)", "1100 Taxe sur les plus-values de cession réalisées par les particuliers, shares (7 %)", "3000 Contribution forfaitaire à la charge des employeurs (3,5 %)", "3000 Taxe de formation professionnelle (2 %)", "3000 Taxe-emploi jeunes (2 %)", "5112 Contribution spéciale de Solidarité", "5121 Contribution spéciale sur la consommation des boissons alcoolisées"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["INPS / AMO employer contributions (family 8 %, AMO 3,5 %, work accidents 1 %, old age 3,4 %, invalidity-death 2 %)", "Taxe foncière (3 % of annual rental value; owner-occupied home exempt)", "Droit d'enregistrement sur les mutations d'immeubles à titre onéreux (15 %)", "Contribution des patentes (traders, tableau A exceptional class, Bamako: fixed duty by turnover + 10 % of rental value)", "Taxe sur les véhicules automobiles (vignette, cars by fiscal horsepower)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "4300 Droits de mutation sur les donations entre personnes non parentes" =>
    .same "National CGI arts. 261–263 and 301(2), DGI 23 August 2017: unrelated private gift tariff carried forward; enacted 2026 état U not held, tariff not independently verified."
  | "5123 customs import duties" => .same "WTO IDB applied tariff notified for 2026 (HS 2022, member C466) read with research_m/idb5.py --year 2026 (cache customs/cache/idb/C466_2026, 73 requests) for the 22 HS6 of customs/packs/ml.json and compared row by row with the 2025 notification the model uses (research_r/cmp_all_r6.py C466): 50 ... (Reviewer R6; builder B7, B)"
  | "5111 Taxe sur la valeur ajoutée" => .same "Reviewer R7: complete screen of the Journal officiel 2025-26 (89 issues on sgg-mali.ml, to JO 2026-26; every Ordonnance 2025-001 to 033, 2026-001 to 036 and Loi by title): no 2025-26 act amends the CGI provisions of this entry; LF 2026 (Loi 2025-056) amends no CGI article (its annexe fiscale, etat U, not printed in the JO); the 2017 CGI consolidation the model uses is not re-read (reviewer R7; builder B8, B)"
  | "1200 Impôt sur les sociétés" => .same "Reviewer R7: complete screen of the Journal officiel 2025-26 (89 issues on sgg-mali.ml, to JO 2026-26; every Ordonnance 2025-001 to 033, 2026-001 to 036 and Loi by title): no 2025-26 act amends the CGI provisions of this entry; LF 2026 (Loi 2025-056) amends no CGI article (its annexe fiscale, etat U, not printed in the JO); the 2017 CGI consolidation the model uses is not re-read (reviewer R7; builder B8, B)"
  | "1100 Impôt sur les revenus de valeurs mobilières, dividends (10 %)" => .same "Reviewer R7: complete screen of the Journal officiel 2025-26 (89 issues on sgg-mali.ml, to JO 2026-26; every Ordonnance 2025-001 to 033, 2026-001 to 036 and Loi by title): no 2025-26 act amends the CGI provisions of this entry; LF 2026 (Loi 2025-056) amends no CGI article (its annexe fiscale, etat U, not printed in the JO); the 2017 CGI consolidation the model uses is not re-read (reviewer R7; builder B8, B)"
  | "1100 Impôt sur les revenus de valeurs mobilières, interest on deposits and current accounts (9 %)" => .same "Reviewer R7: complete screen of the Journal officiel 2025-26 (89 issues on sgg-mali.ml, to JO 2026-26; every Ordonnance 2025-001 to 033, 2026-001 to 036 and Loi by title): no 2025-26 act amends the CGI provisions of this entry; LF 2026 (Loi 2025-056) amends no CGI article (its annexe fiscale, etat U, not printed in the JO); the 2017 CGI consolidation the model uses is not re-read (reviewer R7; builder B8, B)"
  | "1100 Impôt sur les revenus fonciers (12 % of gross rent)" => .same "Reviewer R7: complete screen of the Journal officiel 2025-26 (89 issues on sgg-mali.ml, to JO 2026-26; every Ordonnance 2025-001 to 033, 2026-001 to 036 and Loi by title): no 2025-26 act amends the CGI provisions of this entry; LF 2026 (Loi 2025-056) amends no CGI article (its annexe fiscale, etat U, not printed in the JO); the 2017 CGI consolidation the model uses is not re-read (reviewer R7; builder B8, B)"
  | "1100 Taxe sur les plus-values de cession réalisées par les particuliers, shares (7 %)" => .same "Reviewer R7: complete screen of the Journal officiel 2025-26 (89 issues on sgg-mali.ml, to JO 2026-26; every Ordonnance 2025-001 to 033, 2026-001 to 036 and Loi by title): no 2025-26 act amends the CGI provisions of this entry; LF 2026 (Loi 2025-056) amends no CGI article (its annexe fiscale, etat U, not printed in the JO); the 2017 CGI consolidation the model uses is not re-read (reviewer R7; builder B8, B)"
  | "3000 Contribution forfaitaire à la charge des employeurs (3,5 %)" => .same "Reviewer R7: complete screen of the Journal officiel 2025-26 (89 issues on sgg-mali.ml, to JO 2026-26; every Ordonnance 2025-001 to 033, 2026-001 to 036 and Loi by title): no 2025-26 act amends the CGI provisions of this entry; LF 2026 (Loi 2025-056) amends no CGI article (its annexe fiscale, etat U, not printed in the JO); the 2017 CGI consolidation the model uses is not re-read (reviewer R7; builder B8, B)"
  | "3000 Taxe de formation professionnelle (2 %)" => .same "Reviewer R7: complete screen of the Journal officiel 2025-26 (89 issues on sgg-mali.ml, to JO 2026-26; every Ordonnance 2025-001 to 033, 2026-001 to 036 and Loi by title): no 2025-26 act amends the CGI provisions of this entry; LF 2026 (Loi 2025-056) amends no CGI article (its annexe fiscale, etat U, not printed in the JO); the 2017 CGI consolidation the model uses is not re-read (reviewer R7; builder B8, B)"
  | "3000 Taxe-emploi jeunes (2 %)" => .same "Reviewer R7: complete screen of the Journal officiel 2025-26 (89 issues on sgg-mali.ml, to JO 2026-26; every Ordonnance 2025-001 to 033, 2026-001 to 036 and Loi by title): no 2025-26 act amends the CGI provisions of this entry; LF 2026 (Loi 2025-056) amends no CGI article (its annexe fiscale, etat U, not printed in the JO); the 2017 CGI consolidation the model uses is not re-read (reviewer R7; builder B8, B)"
  | "5112 Contribution spéciale de Solidarité" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ "; 2026: Reviewer R7: complete screen of the Journal officiel 2025-26 (89 issues on sgg-mali.ml): Ord. 2025-007 of 7.2.2025 is not amended or repealed in 2025-26 and has no end date; LF 2026 (Loi 2025-056) does not touch it (reviewer R7; builder B8, B)" } })
  | "5121 Contribution spéciale sur la consommation des boissons alcoolisées" => .same "Reviewer R7: complete screen of the Journal officiel 2025-26 (89 issues on sgg-mali.ml): Ord. 2025-007 of 7.2.2025 is not amended or repealed in 2025-26 and has no end date; LF 2026 (Loi 2025-056) does not touch it (reviewer R7; builder B8, B)"
  | "5120 Taxe sur l’accès au réseau des télécommunications ouvert au public" => .same "Ordonnance 2025-006 art. 1, ratifiée par Loi 2025-024: CGI art. 253 AE, 7 % en 2026."
  | "5120 Prélèvements spécifiques (Ord. 2025-008: téléphonie, internet, retraits mobile money)" => .same "Ord. 2025-008 arts. 4–7, ratified by Loi 2025-023: top-ups/bills 10 %, withdrawals 1 %. Décret 2025-0077 arts. 3, 13: five-year fund term, renewable and subject to early dissolution; both levies continue in 2026."
  | "5200 Contribution des patentes (traders, tableau A exceptional class, Bamako: fixed duty by turnover + 10 % of rental value)" =>
    .same "patente (CGI arts. 144, 144-A): Ord. 2026-022 (4.9.2026) only allocates the patente to communes, regions and the District (art. 3) and keeps the CGI rates (art. 5: \"Le taux et le tarif des taxes et impots cites au point 1 de l article 3 sont fixes conformement aux dispositions du Code general de ... (Reviewer R8; builder B9, B)"
  | "5200 Taxe sur les véhicules automobiles (vignette, cars by fiscal horsepower)" =>
    .same "vignette (CGI arts. 166, 170) not amended in 2025-26; Ord. 2026-022 does not touch it. (Reviewer R8; builder B9, B)"
  | "2200 INPS / AMO employer contributions (family 8 %, AMO 3,5 %, work accidents 1 %, old age 3,4 %, invalidity-death 2 %)" =>
    .same "The model carries the 2025 calculation forward. No 2026 domestic tariff or employer-specific rate was verified."
  | "4100 Taxe foncière (3 % of annual rental value; owner-occupied home exempt)" =>
    .same "taxe fonciere (CGI arts. 185-E to 185-L): Ord. 2026-022 art. 3 allocates it to local authorities and art. 5 keeps the CGI rate. (Reviewer R8; builder B9, B)"
  | "4400 Droit d'enregistrement sur les mutations d'immeubles à titre onéreux (15 %)" =>
    .same "registration of transfers of immovables (CGI arts. 269-270) not amended in 2025-26. (Reviewer R8; builder B9, B)"
  | "5121 Impôt spécial sur certains produits (ISCP)" =>
    .same "Reviewer R8: Decret n 2025-0732/PT-RM of 29.10.2025 (JO 2025-31 bis of 21.11.2025), read with its annex: ISCP on the turnover excluding taxes (art. 2) at: beer, wine, vermouth, cider and other fermented drinks, spirits (22.03-22.08) 50 %; cigars, cigarillos, cigarettes, homogenised tobacco 45 % (cigarettes of range 3: 30 %); sweetened or flavoured waters 22.02.10 10 %; energy drinks and other 22.02.90 15 %; fruit and vegetable juices 20.09 12 %; coffee 10 %; kola nuts 20 %; cosmetics 10 %; plastic bags 10 %. In force from the decree (29.10.2025; abrogates decree 2022-0555), so for all of 2026. Unmodelled in 2025 (grade C); the alcohol contribution of Ord. 2025-007 is a separate entry (22). | earlier: pass 3 brief: not read. Unlock: Loi de finances 2026 (Journal officiel du Mali) The family is that of ML 2025-FIX-2 (MlGlobal/Iscp.lean, from 29.10.2025, no end date): all of 2026 at the decree 2025-0732 rates (reviewer R8; builder B9, B)"
  | "4400 Droit de timbre (reviewer Z1)" => .same "reviewer RS 2026-11-23: Reviewer RS: Mali CGI (research src ml/r5/cgi_ml.txt, the DGI edition annotated to L.F.2017/2018, arts. 375-408 read). R8's screen of the 89 JO issues of 2025-26 found no stamp article amended except Ord. 2025-015 (art. 425, export intentions); the LF 2019-2025 texts were not read article by article, so the tariff is grade B. Stamp tariff: dimension papier registre 15 000 / normal 7 500 / demi-reliure 3 500 FCFA; proportional 0,60 % on bills and promissory notes (art. 384); receipts by band (art. 397) or 500 F flat (art. 398); transport stamps. Bills with a bank domiciliation pay 100 F fixed (art. 386). (reviewer Z1)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "Reviewer R7: complete screen of the Journal officiel 2025-26 (89 issues on sgg-mali.ml, to JO 2026-26; every Ordonnance 2025-001 to 033, 2026-001 to 036 and Loi by title): no 2025-26 act amends the CGI provisions of the ITS/IRTS, IRF, IRVM and the 1.x PIT parameters; LF 2026 (Loi 2025-056) amends no CGI article (its annexe fiscale, etat U, not printed in the JO); the 2017 CGI consolidation the model uses is not re-read (reviewer R7; builder B8, B)",
    families := familyYear,
    absent := [{ oecd := .wealth, why := "Reviewer R7: complete screen of the Journal officiel 2025-26 (89 issues on sgg-mali.ml, to JO 2026-26; every Ordonnance 2025-001 to 033, 2026-001 to 036 and Loi by title): no 2025-26 act amends the CGI provisions of this entry; LF 2026 (Loi 2025-056) amends no CGI article (its annexe fiscale, etat U, not printed in the JO); the 2017 CGI consolidation the model uses is not re-read; no net wealth tax instituted (reviewer R7; builder B8, B)" }],
    notes := ["ML 2026: kernel 2.10.0 dated model; family statuses in MlGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => MlGlobal.transfersNotes g ++ MlGlobal.Z1Records4.notes26 g ++ MlGlobal.Flows.notes g ++ MlGlobal.PublicNetwork.notes g ++ MlGlobal.cssNotes g ++ MlGlobal.MineProfit.notes g ++ MlGlobal.socialNotes g ++ MlGlobal.alcNotes g ++ MlGlobal.otherNotes g ++ (if g.consumption.isEmpty then [] else ["the art. 195 exemptions and the 5 % point-D products are not applied"]) ++ droppedNotes args g ++ (MlGlobal.iscpNotes g) }

def model : GlobalModel := MlGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (MlGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["5112 Contribution spéciale de Solidarité"].all fun n => (MlGlobal.model.families.filter (·.name == n)).length == 1
section L057D15
open TaxKernel TaxKernel.Global

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- L057 (reviewer D15 2026-12-12): the tax-prefix drop that reviewer D14 removed from the arm "5112 Contribution spéciale de Solidarité" on a static analysis (agentD14/vac6.py) is vacuous for all inputs: every family the arm rewrites keeps all its charges under that drop, so the plan with and without it is the same. -/
theorem dropVacuous1 : ∀ f ∈ MlGlobal.model.families, f.name = "5112 Contribution spéciale de Solidarité" →
    ∀ a g p, ((f.run a g p).filter fun ch => !(["INPS / AMO employer contributions (family 8 %, AMO 3,5 %, work accidents 1 %, old age 3,4 %, invalidity-death 2 %)", "Taxe foncière (3 % of annual rental value; owner-occupied home exempt)", "Droit d'enregistrement sur les mutations d'immeubles à titre onéreux (15 %)", "Contribution des patentes (traders, tableau A exceptional class, Bamako: fixed duty by turnover + 10 % of rental value)", "Taxe sur les véhicules automobiles (vignette, cars by fiscal horsepower)"].any fun t => ch.tax.startsWith t)) = f.run a g p := by
  simp only [MlGlobal.model, GlobalModel.ofCountry, GlobalModel.withCustoms, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals intro hn
  all_goals (try (exfalso; revert hn; decide))
  all_goals (intro a g p; apply List.filter_taxPrefix_vacuous; intro c hc)
  simp only [MlGlobal.css, Except.toOption, Option.getD] at hc
  split at hc
  · rename_i x hx
    split at hx
    · rename_i cs h
      simp only [Option.some.injEq] at hx; subst hx
      rw [MlGlobal.cssAssessment_tax _ _ h c hc]; simp [MlGlobal.cssName]
    · simp at hx
  · simp at hc

end L057D15

end MlGlobal.Y2026

namespace MlGlobal
open TaxKernel TaxKernel.Global

/-- ML with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end MlGlobal
