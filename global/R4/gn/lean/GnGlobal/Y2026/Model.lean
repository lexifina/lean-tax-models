import GnGlobal.Model
import GnGlobal.Y2026.Property

/-!
# GN: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/gn.json` (unchanged rows) by the bulk builder. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/gn_cfg.json`.

| 2025 family | 2026 |
|---|---|
| 5123 customs import duties | same (B): WTO IDB applied tariff notified for 2026 (HS 2022, member C324) read with research_m/idb5.py --year 2026 (cache customs/ |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).

L057 (reviewer D12 2026-12-12): the customs arm's tax-prefix drop is gone: every customs charge carries its rule's name (kernel TariffRule.charges_tax) and no rule name starts with a dropped prefix (#guard below), so it kept every charge (customsFamily_filter_vacuous).
-/

namespace GnGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((GnGlobal.model.families.filter fun f => ["5123 customs import duties"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Impôt sur les plus-values immobilières non professionnelles (15 % final levy)", "Impôt sur les revenus de capitaux mobiliers, dividends to resident individuals (15 %)", "Impôt sur les revenus de capitaux mobiliers, interest (15 %)", "Retenues à la source (non-résidents)", "Impôt sur les sociétés", "CNSS employer contributions (18 % up to 2 500 000 GNF a month)", "Versement forfaitaire sur les salaires (6 %)", "Contribution foncière unique, let property (15 % of annual rental value)", "Contribution foncière unique, owner-occupied housing (5 % of annual rental value)", "Droit d'enregistrement, mutation à titre onéreux d'immeubles (5 %)", "Taxe sur la valeur ajoutée", "Contribution des patentes (fixed duty by turnover class + 15 % of rental value)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5123 customs import duties" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ "; 2026: WTO IDB applied tariff notified for 2026 (HS 2022, member C324) read with research_m/idb5.py --year 2026 (cache customs/cache/idb/C324_2026, 73 requests) for the 22 HS6 of customs/packs/gn.json and compared row by row with the 2025 notification the model uses (research_r/cmp_all_r6.py C324): 50 ... (Reviewer R6; builder B7, B)" } })
  | "1200 Impôt sur les sociétés" =>
    .same "DGI Guinee Precis fiscal 2026 (version du 10.4.2026, \"mise a jour des dispositions fiscales de la loi de finances pour 2026\"; official DGI doctrine stating every CGI tax and ra ...; DGI Guinee Precis fiscal 2026 (version du 10.4.2026, \"mise a jour des dispositions fiscales de la loi de finances pour 2026\"; official DGI doctrine stating every CGI tax and ra ... (Reviewer R8; builder B9, B)"
  | "1100 Impôt sur les revenus de capitaux mobiliers, dividends to resident individuals (15 %)" =>
    .same "DGI Guinee Precis fiscal 2026 (version du 10.4.2026, \"mise a jour des dispositions fiscales de la loi de finances pour 2026\"; official DGI doctrine stating every CGI tax and rate after the LFI 2026 L/2026/010/CNT of 31.3.2026) compared with the 2025 model; from 1.1.2026 to the LFI 2026 Loi L/202 ... (Reviewer R8; builder B9, B)"
  | "1100 Impôt sur les revenus de capitaux mobiliers, interest (15 %)" =>
    .same "DGI Guinee Precis fiscal 2026 (version du 10.4.2026, \"mise a jour des dispositions fiscales de la loi de finances pour 2026\"; official DGI doctrine stating every CGI tax and rate after the LFI 2026 L/2026/010/CNT of 31.3.2026) compared with the 2025 model; from 1.1.2026 to the LFI 2026 Loi L/202 ... (Reviewer R8; builder B9, B)"
  | "1100 Impôt sur les plus-values immobilières non professionnelles (15 % final levy)" =>
    .same "DGI Guinee Precis fiscal 2026 (version du 10.4.2026, \"mise a jour des dispositions fiscales de la loi de finances pour 2026\"; official DGI doctrine stating every CGI tax and rate after the LFI 2026 L/2026/010/CNT of 31.3.2026) compared with the 2025 model; from 1.1.2026 to the LFI 2026 Loi L/202 ... (Reviewer R8; builder B9, B)"
  | "3000 Versement forfaitaire sur les salaires (6 %)" =>
    .same "DGI Guinee Precis fiscal 2026 (version du 10.4.2026, \"mise a jour des dispositions fiscales de la loi de finances pour 2026\"; official DGI doctrine stating every CGI tax and rate after the LFI 2026 L/2026/010/CNT of 31.3.2026) compared with the 2025 model; from 1.1.2026 to the LFI 2026 Loi L/202 ... (Reviewer R8; builder B9, B)"
  | "2200 CNSS employer contributions (18 % up to 2 500 000 GNF a month)" =>
    .same "CNSS Guinee page \"Cotisations sociales employeurs\" as served on 20.11.2026 (world/B07-west-africa-fr-pt/gn/law/w5/gn_cnss_cotisations_employeurs.html, sha256 1570e3bd...; page modified 18.8.2023): ceiling 2 500 000 GNF, floor 550 000, employer 18 %, employee 5 %. (Reviewer R8; builder B9, B)"
  | "4100 Contribution foncière unique, let property (15 % of annual rental value)" =>
    .same "DGI Guinee Precis fiscal 2026 (version du 10.4.2026, \"mise a jour des dispositions fiscales de la loi de finances pour 2026\"; official DGI doctrine stating every CGI tax and rate after the LFI 2026 L/2026/010/CNT of 31.3.2026) compared with the 2025 model; from 1.1.2026 to the LFI 2026 Loi L/202 ... (Reviewer R8; builder B9, B)"
  | "4400 Droit d'enregistrement, mutation à titre onéreux d'immeubles (5 %)" =>
    .same "DGI Guinee Precis fiscal 2026 (version du 10.4.2026, \"mise a jour des dispositions fiscales de la loi de finances pour 2026\"; official DGI doctrine stating every CGI tax and rate after the LFI 2026 L/2026/010/CNT of 31.3.2026) compared with the 2025 model; from 1.1.2026 to the LFI 2026 Loi L/202 ... (Reviewer R8; builder B9, B)"
  | "5121 Droits d'accises (produits fabriqués en Guinée)" =>
    .same "DGI Guinee Precis fiscal 2026 (version du 10.4.2026, \"mise a jour des dispositions fiscales de la loi de finances pour 2026\"; official DGI doctrine stating every CGI tax and rate after the LFI 2026 L/2026/010/CNT of 31.3.2026) compared with the 2025 model; from 1.1.2026 to the LFI 2026 Loi L/202 ... (Reviewer R8; builder B9, B)"
  | "5200 Contribution des patentes (fixed duty by turnover class + 15 % of rental value)" =>
    .same "Reviewer R8: DGI Guinee Precis fiscal 2026 (version du 10.4.2026, \"mise a jour des dispositions fiscales de la loi de finances pour 2026\"; official DGI doctrine stating every CGI tax and rate after the LFI 2026 L/2026/010/CNT of 31.3.2026) compared with the 2025 model; from 1.1.2026 to the LFI 2026 Loi L/2025/041/CNT art. 2 kept every tax as it was (\"Aucune creation, modification ou suppression d imposition ... avant l adoption de la loi de finances initiale pour l exercice 2026\"). LF 2023, LF 2024 and LF 2025 law texts read (OCR) for CGI amendments. LFI 2026 text itself not read (JO host 403); an LFR 2026 was adopted end of October 2026 (not read). Grade B. Contribution des patentes (Precis s. 2.1.3, CGI art. 300 bis): classes 1-3 and the 15 % proportional duty as modelled; the 4th class starts at 1 000 000 000 GNF and turnover below 1 bn is outside the patente (TPU), where the 2025 model charges from 800 000 000. Errata: CGI 2021 art. 300 bis printed \"800 000 000\" for the 4th class but its 5th class and art. 275 (TPU below 1 bn) already put 800 M-1 bn outside the patente; the 2025 value is a misreading of an inconsistent text, not a 2026 change. Industrial establishments 10 % / 5 % proportional duty (not modelled). | earlier: pass 3 brief: not read. Unlock: Loi de finances 2026 (Guinea) The 800 000 000 -> 1 000 000 000 ledger row is a correction of the 2025 model (GN 2025-FIX-1), not a 2026 change. (reviewer R8; builder B9, B)"
  | "5111 Taxe sur la valeur ajoutée" =>
    .same "Reviewer R8: DGI Guinee Precis fiscal 2026 (version du 10.4.2026, \"mise a jour des dispositions fiscales de la loi de finances pour 2026\"; official DGI doctrine stating every CGI tax and rate after the LFI 2026 L/2026/010/CNT of 31.3.2026) compared with the 2025 model; from 1.1.2026 to the LFI 2026 Loi L/2025/041/CNT art. 2 kept every tax as it was (\"Aucune creation, modification ou suppression d imposition ... avant l adoption de la loi de finances initiale pour l exercice 2026\"). LF 2023, LF 2024 and LF 2025 law texts read (OCR) for CGI amendments. LFI 2026 text itself not read (JO host 403); an LFR 2026 was adopted end of October 2026 (not read). Grade B. TVA single rate 18 %, no reduced rate (Precis s. 5.1.4: \"Il n existe pas de taux reduit de TVA en Guinee\"). LFR 2025 (adopted by the CNT in November 2025, promulgation date not read) exempts from VAT the import and sale of new vehicles (transport, tourism, utility, special machines, motorcycles, trailers) and new parts and accessories, and some electrical equipment (transformers, cables, meters, switchboards, fibre-optic equipment, LED lamps), on certificates of origin, imported by approved operators (Minister of Budget, communication to the CNT 2.11.2025 and press conference 3.12.2025). NOT BUILDABLE as a plain rate: the exemption needs a \"new vehicle\" purchase kind and approved-importer condition; the Precis (April 2026) does not list it. | earlier: pass 3 brief: not read. Unlock: Loi de finances 2026 (Guinea) (reviewer R8; builder B9, B)"
  | "4100 Contribution foncière unique, owner-occupied housing (5 % of annual rental value)" => .replace [GnGlobal.Y2026.cfuHome26]
  | "4300 Droits de mutation à titre gratuit (donations, successions) (reviewer F2)" => .same "NEEDS25 (reviewer R23): Restating reviewer R8's reading in machine-readable form for both years: DGI Precis fiscal 2026 (10.4.2026) s. 5.5.1 gives CGI art. 534-III: direct line and spouses, donation or succession, by slice of the net taxable share: 0 % below GNF 100 m, 5 % to 1 000 m, 10 % to 10 000 m, 20 % above; non-relatives 20 % (donations) and 30 % (successions). 2025: R8 read the LF 2023, 2024 and 2025 texts (OCR) and none amends art. 534, and Loi L/2025/041/CNT art. 2 kept every tax from 1.1.2026 to the LFI 2026, so the same scale applied all 2025. The tax is on each heir or donee's net share. Grade B. (reviewer F2)"
  | "4400 Droit de timbre (reviewer Z1)" => .same "reviewer RS 2026-11-23: Reviewer RS: Guinea CGI draft text published by the Budget ministry (research src gn/rs/cgi.txt) art. 599 tariff read and matched to the DGI Precis fiscal 2026 (gn/r8, version 10.4.2026) s. 5.5.2, which states the same art. 599 tariff as amended by LF 2025 art. 16 and completed by arrete 99/5330/MEF. Public contracts and business-to-business contracts: marginal bands 1 / 0.5 / 0.25 / 0.10 % of the contract value excluding VAT; bills 1 % of the value; stamped paper 2 000 GNF per sheet (CGI draft); advertising posters. Other acts are listed by arrete. Public-contract and bill stamps are paid by visa for stamp (art. 600 ter III); other acts by mobile stamps. No stamp on cheques or receipts is stated. Unchanged in 2026 (R8). (reviewer Z1)"
  | _ => .unknown

/-- CNSS Prestations Familiales — Allocations Familiales (Régime Général), tax year 2026.
    Official primary statutes and CNSS authority sources:
    * Loi L/94/006/CTRN du 14 février 1994 portant Code de la Sécurité Sociale (held
      `global/owners/GN/sources/cnss_code_1994.pdf`, published on `https://cnss.gov.gn/wp-content/uploads/2023/08/CODE-CNSS-GUINEE-1994.pdf`,
      SHA-256 `780138664a86c13599a08456240e1c54c5109222aabc471f6647ec6ce17349eb`):
      - Art. 2, 34, 93: establishes the family-benefits branch (employer-funded 6 %) including allocations familiales.
      - Art. 94 al. 1 & 3: "Le droit aux prestations familiales est ouvert à tout travailleur exerçant son activité
        et résidant en République de Guinée et ayant à sa charge un ou plusieurs enfants." / "Cette activité doit
        s'exercer depuis au moins six mois consécutifs chez un ou plusieurs employeurs, un mois de travail comprenant
        dix huit jours ou 120 heures de travail salarié, au moins."
        (Condition: salaried activity — modelled via `a.wages > 0`; residency in Guinea, >= 6 consecutive months, and
        >= 18 days / 120 hours per month — not modelled, assumed met for positive annual wages.)
      - Art. 94 al. 5: CNSS old-age/invalidity/survivor pensioners retain allocations familiales only "pour les enfants
        qui étaient pris en charge au titre des allocations familiales avant la date d'effet de la pension ou de la
        rente" (prior pre-pension coverage and CNSS pension origin are not observable in `HouseholdLine` — not modelled;
        pension-only households with `wages == 0` receive 0).
      - Art. 94 al. 6 & Art. 103: "aucun cumul n'étant admis"; "Les allocations familiales sont versées à la personne
        qui assure la charge effective et permanente de l'enfant." (Modelled: single household-level benefit, not
        doubled for two-earner households.)
      - Art. 97: "Un Décret pris sur proposition du Ministre de tutelle fixe le taux des prestations familiales ainsi
        que les modalités d'application du présent Titre."
      - Art. 99 al. 1: "Des allocations familiales sont attribuées à l'assuré pour chacun des enfants à sa charge dans
        la limite de dix enfants." (Modelled: capped at 10 eligible children.)
      - Art. 101: minimum 18 days / 120 hours salaried work, annual medical check-up, regular school attendance
        (not modelled; assumed met).
    * Décret D/94/089 du 11 octobre 1994 portant Règlement Général de la CNSS (held
      `global/owners/GN/sources/cnss_reglement_1994.pdf`, published on
      `https://cnss.gov.gn/wp-content/uploads/2023/08/Texte-Reglementaire-CNSS-1994-securite-sociale-partie-regelementaire.pdf`,
      SHA-256 `9340168d3218f91de0d6ec2eaea5274484e7a324fa892cd563bc7f6a54ba16cd`):
      - Art. 155–156, 168: >= 6 consecutive months, >= 18 days or 120 hours/month, and monthly pay >= SMIG (not
        modelled; consistent with `GnTax/Basic.lean` not applying the 550,000 GNF monthly plancher because annual wage
        in `HouseholdLine` need not represent 12 full months).
      - Art. 167: "les allocations familiales sont attribuées au travailleur pour chacun de ses enfants à charge, dans
        la limite de 10 enfants, âgé de moins de 16 ans ou de moins de 18 ans pour l'enfant placé en apprentissage ou
        de moins de 20 ans pour l'enfant qui poursuit ses études ou qui est infirme ou atteint d'une maladie incurable."
        (Modelled: unconditional age limit `< 16`; extended limits `< 18` apprentice and `< 20` student/infirm require
        child activity/disability fields absent from `TaxKernel.Child` and are not modelled. Note: CNSS's summary web
        page states "âgés de moins de 17 ans", whereas primary Décret D/94/089 art. 167 specifies `< 16` unconditionally.)
      - Art. 171–172: liquidated monthly, payable quarterly in arrears, to the person with effective permanent care.
    * Official CNSS Guinée Prestations Familiales page (`https://cnss.gov.gn/prestations-familiales/`, archived
      2025-05-08 via `https://cnss.gov.gn/prestations-familiales/`, page
      `lastmod` 2023-08-17 verified unchanged on 2026-04-08 via CNSS sitemap
      `https://cnss.gov.gn/page-sitemap.xml`):
      - "Le nombre d’enfants pris en charge est de 10 au maximum pour un allocataire."
      - "NB : les allocations familiales sont payées mensuellement à raison de 9000 FG par enfant."
      - Tax year in force: 2026 (9,000 GNF/month = 108,000 GNF/year per eligible child; max 1,080,000 GNF/year).
    * Code Général des Impôts (Loi L/2021/032/AN, held `exchange/law/GN/Loi-2021-32.pdf`,
      SHA-256 `30b99dc66d6a421ebff47e84ceb0fa1f765ac3ab3afcac4ec7d4eacf8855d2ae`):
      - Art. 55(1): "Sont exonérés de l’impôt : 1. les allocations familiales servies en application de la
        réglementation en vigueur ;" (exempt from ITS; arts. 57–64 grant no ITS child allowance). -/
def cnssAllocFamMonth : Int := 9000
def cnssAllocFamYear : Int := 12 * cnssAllocFamMonth
def cnssAllocFamMaxChildren : Nat := 10
def cnssAllocFamAgeLimit : Nat := 16

def cnssAllocFam2026 (c : HouseholdLine) : Int :=
  if !(c.adults.any fun a => a.wages > 0) then 0
  else
    let eligible := (c.children.filter fun ch => ch.age < cnssAllocFamAgeLimit).length
    Int.ofNat (min eligible cnssAllocFamMaxChildren) * cnssAllocFamYear

def out2026 (c : HouseholdLine) : Out :=
  let o := GnTax.out c
  let af := cnssAllocFam2026 c
  if af == 0 then o
  else
    { o with
      benefits := o.benefits + af,
      detail := o.detail ++ [Out.d "cnssAllocationsFamiliales" af] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cnssAllocFam2026 { id := "t0", adults := [{ wages := 24000000 }], children := [] } == 0
#guard cnssAllocFam2026 { id := "t1", adults := [{ wages := 24000000 }], children := [{ age := 5 }] } == 108000
#guard cnssAllocFam2026 { id := "t2", adults := [{ wages := 24000000 }], children := [{ age := 5 }, { age := 8 }] } == 216000
#guard cnssAllocFam2026 { id := "t10", adults := [{ wages := 24000000 }], children := List.replicate 10 { age := 6 } } == 1080000
#guard cnssAllocFam2026 { id := "t12", adults := [{ wages := 24000000 }], children := List.replicate 12 { age := 6 } } == 1080000
#guard cnssAllocFam2026 { id := "t15_16", adults := [{ wages := 24000000 }], children := [{ age := 15 }, { age := 16 }] } == 108000
#guard cnssAllocFam2026 { id := "t2earner", adults := [{ wages := 12000000 }, { wages := 12000000 }], married := true, children := [{ age := 4 }, { age := 9 }] } == 216000
#guard cnssAllocFam2026 { id := "tse", adults := [{ selfEmployment := 24000000 }], children := [{ age := 5 }, { age := 8 }] } == 0
#guard cnssAllocFam2026 { id := "tpen", adults := [{ pension := 24000000 }], children := [{ age := 5 }, { age := 8 }] } == 0

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun _ c => (out2026 c).toJson) "Adds 2026 CNSS Allocations Familiales (9,000 GNF/month = 108,000 GNF/year per child age < 16, max 10 children, salaried workers, tax-exempt: Loi L/94/006/CTRN arts. 93-94, 97, 99, 103; Décret D/94/089 art. 167; CNSS Prestations Familiales; CGI art. 55(1)); ITS/IRCM/CNSS employee unchanged per Reviewer R8: DGI Guinee Precis fiscal 2026 (version du 10.4.2026, \"mise a jour des dispositions fiscales de la loi de finances pour 2026\"; official DGI doctrine stating every CGI tax and rate after the LFI 2026 L/2026/010/CNT of 31.3.2026) compared with the 2025 model; from 1.1.2026 to the LFI 2026 Loi L/2025/041/CNT art. 2 kept every tax as it was (\"Aucune creation, modification ou suppression d imposition ... avant l adoption de la loi de finances initiale pour l exercice 2026\"). LF 2023, LF 2024 and LF 2025 law texts read (OCR) for CGI amendments. LFI 2026 text itself not read (JO host 403); an LFR 2026 was adopted end of October 2026 (not read). Grade B. ITS: Precis s. 3.2.1.4 gives the same monthly scale (0-1 M 0 %, 5 %, 8 %, 10 %, 15 %, above 20 M 20 %); IRCM 15 % on dividends and interest (s. 3.4.3, \"uniformement fixe a 15 %\"); CNSS employee 5 % up to 2 500 000 GNF a month (CNSS Guinee page \"Cotisations sociales employeurs\" as served on 20.11.2026, world/B07.../gn/law/w5). | earlier: pass 3 brief: not read. Unlock: Loi de finances 2026 (Guinea) (reviewer R8; builder B9, B)",
    families := familyYear,
    absent := [{ oecd := .wealth, why := "DGI Guinee Precis fiscal 2026 (version du 10.4.2026, \"mise a jour des dispositions fiscales de la loi de finances pour 2026\"; official DGI doctrine stating every CGI tax and rate after the LFI 202 ... (builder B9, apply_same)" }],
    notes := ["GN 2026: kernel 2.10.0 dated model; family statuses in GnGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => GnGlobal.Z1Records0.notes26 g ++ GnGlobal.F2Gifts11.notes26 g ++ [] ++ droppedNotes args g ++ GnGlobal.Y2026.notes26 g }

def model : GlobalModel := GnGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (GnGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["5123 customs import duties"].all fun n => (GnGlobal.model.families.filter (·.name == n)).length == 1
-- provenance: property (L057 reviewer D12: no customs rule's name starts with a prefix the plan dropped, so the drop kept every customs charge: kernel customsFamily_filter_vacuous)
#guard [GnGlobal.tariff].all fun t => !(["Impôt sur les plus-values immobilières non professionnelles (15 % final levy)", "Impôt sur les revenus de capitaux mobiliers, dividends to resident individuals (15 %)", "Impôt sur les revenus de capitaux mobiliers, interest (15 %)", "Retenues à la source (non-résidents)", "Impôt sur les sociétés", "CNSS employer contributions (18 % up to 2 500 000 GNF a month)", "Versement forfaitaire sur les salaires (6 %)", "Contribution foncière unique, let property (15 % of annual rental value)", "Contribution foncière unique, owner-occupied housing (5 % of annual rental value)", "Droit d'enregistrement, mutation à titre onéreux d'immeubles (5 %)", "Taxe sur la valeur ajoutée", "Contribution des patentes (fixed duty by turnover class + 15 % of rental value)"].any fun d => t.name.startsWith d)
end GnGlobal.Y2026

namespace GnGlobal
open TaxKernel TaxKernel.Global

/-- GN with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end GnGlobal
