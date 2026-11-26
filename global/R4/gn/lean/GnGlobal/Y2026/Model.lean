import GnGlobal.Model
import GnGlobal.Y2026.Property

/-!
# GN: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| 5123 customs import duties | same: WTO IDB applied tariff notified for 2026 (HS 2022, member C324) read --year 2026 (cache customs/ |
-/

namespace GnGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((GnGlobal.model.families.filter fun f => ["5123 customs import duties"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Impôt sur les plus-values immobilières non professionnelles (15 % final levy)", "Impôt sur les revenus de capitaux mobiliers, dividends to resident individuals (15 %)", "Impôt sur les revenus de capitaux mobiliers, interest (15 %)", "Retenues à la source (non-résidents)", "Impôt sur les sociétés", "CNSS employer contributions (18 % up to 2 500 000 GNF a month)", "Versement forfaitaire sur les salaires (6 %)", "Contribution foncière unique, let property (15 % of annual rental value)", "Contribution foncière unique, owner-occupied housing (5 % of annual rental value)", "Droit d'enregistrement, mutation à titre onéreux d'immeubles (5 %)", "Taxe sur la valeur ajoutée", "Contribution des patentes (fixed duty by turnover class + 15 % of rental value)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (incomplete)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5123 customs import duties" => .replace ((GnGlobal.model.families.filter (·.name == "5123 customs import duties")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Impôt sur les plus-values immobilières non professionnelles (15 % final levy)", "Impôt sur les revenus de capitaux mobiliers, dividends to resident individuals (15 %)", "Impôt sur les revenus de capitaux mobiliers, interest (15 %)", "Retenues à la source (non-résidents)", "Impôt sur les sociétés", "CNSS employer contributions (18 % up to 2 500 000 GNF a month)", "Versement forfaitaire sur les salaires (6 %)", "Contribution foncière unique, let property (15 % of annual rental value)", "Contribution foncière unique, owner-occupied housing (5 % of annual rental value)", "Droit d'enregistrement, mutation à titre onéreux d'immeubles (5 %)", "Taxe sur la valeur ajoutée", "Contribution des patentes (fixed duty by turnover class + 15 % of rental value)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: WTO IDB applied tariff notified for 2026 (HS 2022, member C324) read --year 2026 (cache customs/cache/idb/C324_2026, 73 requests) for the 22 HS6 of customs/packs/gn.json and compared row by row with the 2025 notification the model uses (research_r/cmp_all_r6.py C324): 50 ..." } })
  | "1200 Impôt sur les sociétés" =>
    .same "DGI Guinee Precis fiscal 2026 (version du 10.4.2026, \"mise a jour des dispositions fiscales de la loi de finances pour 2026\"; official DGI doctrine stating every CGI tax and ra ...; DGI Guinee Precis fiscal 2026 (version du 10.4.2026, \"mise a jour des dispositions fiscales de la loi de finances pour 2026\"; official DGI doctrine stating every CGI tax and ra ..."
  | "1100 Impôt sur les revenus de capitaux mobiliers, dividends to resident individuals (15 %)" =>
    .same "DGI Guinee Precis fiscal 2026 (version du 10.4.2026, \"mise a jour des dispositions fiscales de la loi de finances pour 2026\"; official DGI doctrine stating every CGI tax and rate after the LFI 2026 L/2026/010/CNT of 31.3.2026) compared with the 2025 model; from 1.1.2026 to the LFI 2026 Loi L/202 ..."
  | "1100 Impôt sur les revenus de capitaux mobiliers, interest (15 %)" =>
    .same "DGI Guinee Precis fiscal 2026 (version du 10.4.2026, \"mise a jour des dispositions fiscales de la loi de finances pour 2026\"; official DGI doctrine stating every CGI tax and rate after the LFI 2026 L/2026/010/CNT of 31.3.2026) compared with the 2025 model; from 1.1.2026 to the LFI 2026 Loi L/202 ..."
  | "1100 Impôt sur les plus-values immobilières non professionnelles (15 % final levy)" =>
    .same "DGI Guinee Precis fiscal 2026 (version du 10.4.2026, \"mise a jour des dispositions fiscales de la loi de finances pour 2026\"; official DGI doctrine stating every CGI tax and rate after the LFI 2026 L/2026/010/CNT of 31.3.2026) compared with the 2025 model; from 1.1.2026 to the LFI 2026 Loi L/202 ..."
  | "3000 Versement forfaitaire sur les salaires (6 %)" =>
    .same "DGI Guinee Precis fiscal 2026 (version du 10.4.2026, \"mise a jour des dispositions fiscales de la loi de finances pour 2026\"; official DGI doctrine stating every CGI tax and rate after the LFI 2026 L/2026/010/CNT of 31.3.2026) compared with the 2025 model; from 1.1.2026 to the LFI 2026 Loi L/202 ..."
  | "2200 CNSS employer contributions (18 % up to 2 500 000 GNF a month)" =>
    .same "CNSS Guinee page \"Cotisations sociales employeurs\" as served on 20.11.2026 (sha256 1570e3bd...; page modified 18.8.2023): ceiling 2 500 000 GNF, floor 550 000, employer 18 %, employee 5 %."
  | "4100 Contribution foncière unique, let property (15 % of annual rental value)" =>
    .same "DGI Guinee Precis fiscal 2026 (version du 10.4.2026, \"mise a jour des dispositions fiscales de la loi de finances pour 2026\"; official DGI doctrine stating every CGI tax and rate after the LFI 2026 L/2026/010/CNT of 31.3.2026) compared with the 2025 model; from 1.1.2026 to the LFI 2026 Loi L/202 ..."
  | "4400 Droit d'enregistrement, mutation à titre onéreux d'immeubles (5 %)" =>
    .same "DGI Guinee Precis fiscal 2026 (version du 10.4.2026, \"mise a jour des dispositions fiscales de la loi de finances pour 2026\"; official DGI doctrine stating every CGI tax and rate after the LFI 2026 L/2026/010/CNT of 31.3.2026) compared with the 2025 model; from 1.1.2026 to the LFI 2026 Loi L/202 ..."
  | "5121 Droits d'accises (produits fabriqués en Guinée)" =>
    .same "DGI Guinee Precis fiscal 2026 (version du 10.4.2026, \"mise a jour des dispositions fiscales de la loi de finances pour 2026\"; official DGI doctrine stating every CGI tax and rate after the LFI 2026 L/2026/010/CNT of 31.3.2026) compared with the 2025 model; from 1.1.2026 to the LFI 2026 Loi L/202 ..."
  | "5200 Contribution des patentes (fixed duty by turnover class + 15 % of rental value)" =>
    .same "DGI Guinee Precis fiscal 2026 (version du 10.4.2026, \"mise a jour des dispositions fiscales de la loi de finances pour 2026\"; official DGI doctrine stating every CGI tax and rate after the LFI 2026 L/2026/010/CNT of 31.3.2026) compared with the 2025 model; from 1.1.2026 to the LFI 2026 Loi L/2025/041/CNT art. 2 kept every tax as it was (\"Aucune creation, modification ou suppression d imposition ... avant l adoption de la loi de finances initiale pour l exercice 2026\"). LF 2023, LF 2024 and LF 2025 law texts read (OCR) for CGI amendments. LFI 2026 text itself not read (JO host 403); an LFR 2026 was adopted end of October 2026 (not read). Contribution des patentes (Precis s. 2.1.3, CGI art. 300 bis): classes 1-3 and the 15 % proportional duty as modelled; the 4th class starts at 1 000 000 000 GNF and turnover below 1 bn is outside the patente (TPU), where the 2025 model charges from 800 000 000. Errata: CGI 2021 art. 300 bis printed \"800 000 000\" for the 4th class but its 5th class and art. 275 (TPU below 1 bn) already put 800 M-1 bn outside the patente; the 2025 value is a misreading of an inconsistent text, not a 2026 change. Industrial establishments 10 % / 5 % proportional duty (not modelled). | earlier: not read. Unlock: Loi de finances 2026 (Guinea) The 800 000 000 -> 1 000 000 000 ledger row is a correction of the 2025 model (GN 2025-FIX-1), not a 2026 change."
  | "5111 Taxe sur la valeur ajoutée" =>
    .same "DGI Guinee Precis fiscal 2026 (version du 10.4.2026, \"mise a jour des dispositions fiscales de la loi de finances pour 2026\"; official DGI doctrine stating every CGI tax and rate after the LFI 2026 L/2026/010/CNT of 31.3.2026) compared with the 2025 model; from 1.1.2026 to the LFI 2026 Loi L/2025/041/CNT art. 2 kept every tax as it was (\"Aucune creation, modification ou suppression d imposition ... avant l adoption de la loi de finances initiale pour l exercice 2026\"). LF 2023, LF 2024 and LF 2025 law texts read (OCR) for CGI amendments. LFI 2026 text itself not read (JO host 403); an LFR 2026 was adopted end of October 2026 (not read). TVA single rate 18 %, no reduced rate (Precis s. 5.1.4: \"Il n existe pas de taux reduit de TVA en Guinee\"). LFR 2025 (adopted by the CNT in November 2025, promulgation date not read) exempts from VAT the import and sale of new vehicles (transport, tourism, utility, special machines, motorcycles, trailers) and new parts and accessories, and some electrical equipment (transformers, cables, meters, switchboards, fibre-optic equipment, LED lamps), on certificates of origin, imported by approved operators (Minister of Budget, communication to the CNT 2.11.2025 and press conference 3.12.2025). NOT BUILDABLE as a plain rate: the exemption needs a \"new vehicle\" purchase kind and approved-importer condition; the Precis (April 2026) does not list it. | earlier: not read. Unlock: Loi de finances 2026 (Guinea)"
  | "4100 Contribution foncière unique, owner-occupied housing (5 % of annual rental value)" => .replace [GnGlobal.Y2026.cfuHome26]
  | "4300 Droits de mutation à titre gratuit (donations, successions) (F2)" => .same "Restating's reading in machine-readable form for both years: DGI Precis fiscal 2026 (10.4.2026) s. 5.5.1 gives CGI art. 534-III: direct line and spouses, donation or succession, by slice of the net taxable share: 0 % below GNF 100 m, 5 % to 1 000 m, 10 % to 10 000 m, 20 % above; non-relatives 20 % (donations) and 30 % (successions). 2025: R8 read the LF 2023, 2024 and 2025 texts (OCR) and none amends art. 534, and Loi L/2025/041/CNT art. 2 kept every tax from 1.1.2026 to the LFI 2026, so the same scale applied all 2025. The tax is on each heir or donee's net share."
  | "4400 Droit de timbre (Z1)" => .same "Guinea CGI draft text published by the Budget ministry (research src gn/rs/cgi.txt) art. 599 tariff read and matched to the DGI Precis fiscal 2026 (gn/r8, version 10.4.2026) s. 5.5.2, which states the same art. 599 tariff as amended by LF 2025 art. 16 and completed by arrete 99/5330/MEF. Public contracts and business-to-business contracts: marginal bands 1 / 0.5 / 0.25 / 0.10 % of the contract value excluding VAT; bills 1 % of the value; stamped paper 2 000 GNF per sheet (CGI draft); advertising posters. Other acts are listed by arrete. Public-contract and bill stamps are paid by visa for stamp (art. 600 ter III); other acts by mobile stamps. No stamp on cheques or receipts is stated. Unchanged in 2026 (R8)."
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "DGI Guinee Precis fiscal 2026 (version du 10.4.2026, \"mise a jour des dispositions fiscales de la loi de finances pour 2026\"; official DGI doctrine stating every CGI tax and rate after the LFI 2026 L/2026/010/CNT of 31.3.2026) compared with the 2025 model; from 1.1.2026 to the LFI 2026 Loi L/2025/041/CNT art. 2 kept every tax as it was (\"Aucune creation, modification ou suppression d imposition ... avant l adoption de la loi de finances initiale pour l exercice 2026\"). LF 2023, LF 2024 and LF 2025 law texts read (OCR) for CGI amendments. LFI 2026 text itself not read (JO host 403); an LFR 2026 was adopted end of October 2026 (not read). ITS: Precis s. 3.2.1.4 gives the same monthly scale (0-1 M 0 %, 5 %, 8 %, 10 %, 15 %, above 20 M 20 %); IRCM 15 % on dividends and interest (s. 3.4.3, \"uniformement fixe a 15 %\"); CNSS employee 5 % up to 2 500 000 GNF a month (CNSS Guinee page \"Cotisations sociales employeurs\" as served on 20.11.2026). | earlier: not read. Unlock: Loi de finances 2026 (Guinea)",
    families := familyYear,
    absent := [{ oecd := .wealth, why := "DGI Guinee Precis fiscal 2026 (version du 10.4.2026, \"mise a jour des dispositions fiscales de la loi de finances pour 2026\"; official DGI doctrine stating every CGI tax and rate after the LFI 202 ... (apply_same)" }],
    notes := ["GN 2026: kernel 2.10.0 dated model; family statuses in GnGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => GnGlobal.Z1Records0.notes26 g ++ GnGlobal.F2Gifts11.notes26 g ++ [] ++ droppedNotes args g ++ GnGlobal.Y2026.notes26 g }

def model : GlobalModel := GnGlobal.model.forYear plan

#guard (GnGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end GnGlobal.Y2026

namespace GnGlobal
open TaxKernel TaxKernel.Global

/-- GN with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end GnGlobal
