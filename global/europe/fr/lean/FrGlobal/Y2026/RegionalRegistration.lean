import FrGlobal.Other

/-! Regional registration tax for the documented 2026 period.
CIBS L.421-42: regional tariff times fiscal horsepower; L.421-43: holder's region;
L.421-45: ordinary tariff; L.421-49: regional electric/hydrogen relief is by decision.
Official code: https://www.legifrance.gouv.fr/codes/texte_lc/LEGITEXT000044595989/ .
CGI1724: each tax rounded to nearest euro, half euro upward (held official text read).
Tariffs come from published regional budgets/decisions and the DILA26February2026
notice A18021. The latter supplies Normandie, Grand Est and Hauts-de-France rates
and the Hauts-de-France electric relief; their regional decision PDFs are not held.
The DILA notice is a written administrative source separate from simulator answers.
CIBS L421-49 supplies the statutory half-rate mechanism; Hauts-de-France is limited
to April-December2026 because its earlier electric treatment is not implemented.
Department mapping: https://geo.api.gouv.fr/departements?fields=code,nom,codeRegion .
Coverage is ordinary new passenger cars, March-December2026, in the documented
regions, plus January-March2026 petrol/diesel registrations in Hauts-de-France
at42EUR/CV (DILA A18021: "42 € puis43 € à partir du1eravril"). Older registrations, special tariff categories and other regions are not computed.
The existing region field contains the department code, as declared by the input adapter.
-/
namespace FrGlobal.Y2026.RegionalRegistration
open TaxKernel TaxKernel.Global

def hautsDeFrance (d : String) : Bool := ["02", "59", "60", "62", "80"].contains d

def tariff (d : String) : Option (Int × String) :=
  if ["01", "03", "07", "15", "26", "38", "42", "43", "63", "69", "73", "74"].contains d then some (4300, "Auvergne-Rhône-Alpes 2026 published budget/tariff; https://www.auvergnerhonealpes.fr/media/14524/download?inline=inline")
  else if ["21", "25", "39", "58", "70", "71", "89", "90"].contains d then some (6000, "Bourgogne-Franche-Comté 2026 published budget/tariff; https://www.bourgognefranchecomte.fr/sites/default/files/2026-01/Budget%20primitif%202026.pdf")
  else if ["18", "28", "36", "37", "41", "45"].contains d then some (6000, "Centre-Val de Loire 2026 published budget/tariff; https://www.centre-valdeloire.fr/sites/default/files/media/document/2026-01/Budget_Primitif_2026_Rapport.pdf")
  else if ["44", "49", "53", "72", "85"].contains d then some (5100, "Pays de la Loire 2026 published budget/tariff; https://www.paysdelaloire.fr/sites/default/files/2026-01/Budget%20Primitif%202026.pdf")
  else if ["16", "17", "19", "23", "24", "33", "40", "47", "64", "79", "86", "87"].contains d then some (5800, "Nouvelle-Aquitaine 2026 published budget/tariff; https://www.nouvelle-aquitaine.fr/sites/default/files/2026-01/Rapport_pr%C3%A9sentation_budget_principal_2026.pdf")
  else if ["09", "11", "12", "30", "31", "32", "34", "46", "48", "65", "66", "81", "82"].contains d then some (5950, "Occitanie 2026 published budget/tariff; https://www.laregion.fr/IMG/pdf/2/2/4/rapport_bp_2026.pdf")
  else if ["04", "05", "06", "13", "83", "84"].contains d then some (6000, "Provence-Alpes-Côte d'Azur 2026 published budget/tariff; https://www.maregionsud.fr/fileadmin/user_upload/1-FICHIERS/2-DOCUMENTS/Institution/EMTN/UKEU_AOSHEARMAN-_130007603954-v1_PACA_2026_-_Document_dInformation__final_.pdf")
  else if ["2A", "2B"].contains d then some (5300, "Corse 2026 published budget/tariff; https://www.isula.corsica/attachment/2830992/")
  else if ["22", "29", "35", "56"].contains d then some (6000, "Bretagne deliberation 26_DFE_SBUD_02 of 11 February 2026, regional registration tariff EUR60 per fiscal horsepower; https://data.megalis.bretagne.bzh/OpenData/233500016/Deliberation/2026/1024883/4231e6dde7a8adf857d1381bf7e99ff77f0f13722798db011c353c75d89c058b.pdf")
  else if ["75", "77", "78", "91", "92", "93", "94", "95"].contains d then some (6895, "Ile-de-France CR2023-055 article3: EUR54.95; loi2026-103 article60 III-A/IV: EUR14 surcharge March-December2026 (CIBS L421-54-1); https://data.iledefrance.fr/pages/publication-des-actes-fiche-detail/?q=CR2023-055 ; https://www.assemblee-nationale.fr/dyn/opendata/PRJLANR5L17BTA0218.html (adopted article15, concordance https://www.senat.fr/dossier-legislatif/tc/tc_pjlf2026.html)")
  else if ["14", "27", "50", "61", "76"].contains d then some (6000, "Normandie EUR60/CV; DILA official notice26February2026 (regional decision text not held); https://www.service-public.gouv.fr/particuliers/actualites/A18021")
  else if ["08", "10", "51", "52", "54", "55", "57", "67", "68", "88"].contains d then some (6000, "Grand Est EUR60/CV; DILA official notice26February2026 (regional decision text not held); https://www.service-public.gouv.fr/particuliers/actualites/A18021")
  else if hautsDeFrance d then some (4300, "Hauts-de-France EUR43/CV and50%electric relief from1April2026; DILA official notice26February2026 (regional decision text not held); https://www.service-public.gouv.fr/particuliers/actualites/A18021")
  else none

def ordinary (v : Vehicle) : Bool :=
  v.kind == "car" && v.newReg && v.firstRegYear == 2026 &&
    (3 ≤ v.firstRegMonth || (hautsDeFrance v.region && 1 ≤ v.firstRegMonth &&
      (v.fuel == .petrol || v.fuel == .diesel))) && v.firstRegMonth ≤ 12 && 0 < v.fiscalHp &&
    [VehicleFuel.petrol, .diesel, .electric].contains v.fuel

def family : Family :=
  { name := "5200 Taxe régionale sur les certificats d'immatriculation", covers := [.useOfGoods],
    run := fun _ g _ =>
      if g.year != 2026 then [] else
      g.vehicles.zipIdx.filterMap fun (v, i) =>
        if !ordinary v || (hautsDeFrance v.region && v.firstRegMonth < 4 && v.fuel == .electric) then none else
        match tariff v.region with
        | none => none
        | some (cents, evidence) =>
          let cents := if hautsDeFrance v.region && v.firstRegMonth < 4 then 4200 else cents
          let evidence := if hautsDeFrance v.region && v.firstRegMonth < 4 then
            "Hauts-de-France42EUR/CV January-March2026; DILA published26February2026:42EUR puis43EUR a partir du1eravril; https://www.service-public.gouv.fr/particuliers/actualites/A18021" else evidence
          let cents := if hautsDeFrance v.region && v.fuel == .electric then cents / 2 else cents
          some (charge .useOfGoods "Taxe régionale sur les certificats d'immatriculation"
            v.fiscalHp id (fun hp => (cents * hp + 50) / 100)
            (event := s!"vehicle {i + 1} ({v.source})") (level := .state)
            (statute := "CIBS L.421-42, L.421-43, L.421-45, L.421-49; CGI1724; " ++ evidence)) }

end FrGlobal.Y2026.RegionalRegistration
