import R4Common
import TaxKernel.Keys

/-!
Burkina Faso: CME forfait and declarative regimes, fixed-place activity in zone A (Ouagadougou and Bobo-Dioulasso).
CGI 2026 edition October 2026, arts. 532-536, pp. 215-216:
https://dgi.bf/wp-content/uploads/2026/10/CGI-2026-v2.pdf
Held: global/owners/BF/bf-cgi2026.pdf
SHA256 a8acc390c74bc605540ad493c09e6f9381b5a20148b8804810a164256f7f8c5c.
CGI 2023, same fixed table (law 035-2020 art. 35) and eligibility (law 029-2022 art. 60):
https://dgi.bf/wp-content/uploads/2023/08/Code-general-des-impots-a-jour-avec-la-LF-2023.pdf
Held: global/xbtest/raw/xt5/sources/BF/cgi2024_dgi_official.pdf (actually CGI 2023).
SHA256 9023c813221d7bfbd6ba075143758ff35b4e1970de80e2041da156bacaa6ee46.
Years: 2026 table read; 2025 fixed figures carried from 2023/2026, separately dated 2025 table unread.
Art. 532: regime "perçu au profit des budgets des collectivités territoriales".
Art. 533-2: "les personnes physiques dont le chiffre d'affaires annuel est inférieur à 5 000 000 de francs CFA".
Art. 536: "assise sur la recette annuelle estimée sur la base de la recette journalière";
"activités exercées à demeure"; zone A: "Ouagadougou et Bobo-Dioulasso".
Conditions: natural person and actual annual turnover threshold modelled; qualifying independent activity,
arts. 534/535 CSE/liberal exclusions and effective RSI options use explicit exception inputs.
Ordinary forfait liability requires no confirmation; bfCmeForfaitLiable=false states nonliability
or an exemption. Fixed-place activity is bfCmeFixedPlace; city and
actual gross annual turnover (bfCmeAnnualTurnover) and estimated gross annual receipts
(bfCmeAnnualReceipts) are separate explicit inputs. Daily-to-annual estimation, ambulant
activity and other zones are not modelled. Declarative liability follows the ordinary art. 533-1 rule;
bfCmeDeclarativeLiable=false, bfCmeLiberalProfession, bfCmeLivestockSector and bfCmeRsiOption
express exceptions. For declarative CME, bfCmeAnnualTurnover supplies the applicable annual
turnover; bfCmeDeclarativeBaseTurnover overrides the art. 536 prior closed-year/startup projected
base when it differs from the eligibility turnover. Without that override the caller supplies the
same annual amount for both purposes (including the steady-turnover reported case).
Actual turnover eligibility is art. 533-1.
2026 declarative table read; 2025 declarative fixed rule carried from 2026, independent 2025 edition unread. Net business earnings do
not establish gross receipts. Head 6000 is a provisional composite-tax mapping; 4300 is
estate/gift tax and is inappropriate. Local level mapping: collectivités territoriales; named cities in zone A. Precise beneficiary level unverified.
-/

namespace BfGlobal
open TaxKernel TaxKernel.Global

private def cmeCitation : String :=
  "CGI arts. 532, 533-2, 534, 535, 536; fixed-place CME forfait, zone A; 2026 original table read; 2025 fixed table carried from CGI 2023/2026, separate 2025 table unread"

private def cmeExcluded (a : Lean.Json) : Bool :=
  -- Art. 534: "Contribution du secteur élevage (CSE)" / "profession libérale".
  -- Art. 535: "peut opter ... pour le régime du bénéfice réel simplifié" (effective option).
  ["bfCmeLiberalProfession", "bfCmeLivestockSector", "bfCmeRsiOption"].any fun key =>
    ((a.getObjValAs? Bool key).toOption).getD false

private def cmePerson (i : Nat) (a : Lean.Json) : Option Charge := do
  -- Art. 533-2 ordinary forfait liability; explicit false states an exception.
  let liable := ((a.getObjValAs? Bool "bfCmeForfaitLiable").toOption).getD true
  let fixed ← (a.getObjValAs? Bool "bfCmeFixedPlace").toOption
  let turnover ← (a.getObjValAs? Int "bfCmeAnnualTurnover").toOption
  let receipts ← (a.getObjValAs? Int "bfCmeAnnualReceipts").toOption
  let city ← (a.getObjValAs? String "bfCmeCity").toOption
  -- Art. 533-2: "inférieur à 5 000 000 de francs CFA"; art. 536: zone A named cities.
  if liable && !(cmeExcluded a) && fixed && turnover >= 0 && turnover < 5000000 && receipts >= 0 && receipts < 5000000 &&
      (city == "Ouagadougou" || city == "Bobo-Dioulasso") then
    let due : Int :=
      if receipts <= 1500000 then 10000 -- Art. 536: classe 8, "0 à 1.500.000", zone A "10.000".
      else if receipts <= 3000000 then 20000 -- Art. 536: classe 7, ">1.500.000 à 3.000.000", zone A "20.000".
      else 30000 -- Art. 536: classe 6, ">3.000.000 à 5.000.000", zone A "30.000"; art. 533-2 excludes 5m.
    return charge .other "Contribution des micro-entreprises (forfait, zone A)" receipts
      (fun x => x) (fun _ => due) (event := s!"adult {i + 1}") (level := .local) (statute := cmeCitation)
  else none

def cmeForfait : Family :=
  { name := "6000 Contribution des micro-entreprises (forfait, zone A)", covers := [.other],
    run := fun _ g _ =>
      if g.entity != .household || !(g.year == 2025 || g.year == 2026) then [] else
      let hj := (g.raw.getObjVal? TaxKernel.K.«household».name).toOption.getD g.household.raw
      let people := ((hj.getObjValAs? (Array Lean.Json) "adults").toOption.getD #[]).toList
      (people.take g.household.adults.length).zipIdx.filterMap fun (a, i) => cmePerson i a }

-- CGI 2026 art. 533-1: natural persons "supérieur ou égal à 5 000 000 ... inférieur à 15 000 000".
-- CGI art. 536: prior closed-year turnover, or projected turnover for new activities.
-- Art. 533-1 ordinary declarative liability does not require a confirmation flag.
-- Art. 534: "Contribution du secteur élevage (CSE)" / "profession libérale" are explicit exceptions.
-- Art. 535: "peut opter ... pour le régime du bénéfice réel simplifié"; only an effective option excludes CME.
-- 2025 fixed rule carried from the held 2026 edition; independent 2025 edition unread.
private def cmeDeclarativePerson (i : Nat) (a : Lean.Json) : Option Charge := do
  let liable := ((a.getObjValAs? Bool "bfCmeDeclarativeLiable").toOption).getD true
  let excluded := cmeExcluded a
  let fixed ← (a.getObjValAs? Bool "bfCmeFixedPlace").toOption
  let turnover ← (a.getObjValAs? Int "bfCmeAnnualTurnover").toOption
  -- Art. 536: "chiffre d’affaires annuel du dernier exercice clos" / "prévisionnel".
  -- Default annual-turnover input serves both purposes; a separate base overrides it when different.
  let baseTurnover := ((a.getObjValAs? Int "bfCmeDeclarativeBaseTurnover").toOption).getD turnover
  let city ← (a.getObjValAs? String "bfCmeCity").toOption
  if liable && !excluded && fixed && turnover >= 5000000 && turnover < 15000000 &&
      baseTurnover >= 0 && baseTurnover < 15000000 &&
      (city == "Ouagadougou" || city == "Bobo-Dioulasso") then
    let due : Int :=
      if baseTurnover <= 1500000 then 10000 -- Art. 536 classe 8: "0 à 1 500 000", A "10 000".
      else if baseTurnover <= 3000000 then 20000 -- Classe 7: "Supérieur à 1 500 000 et inférieur ou égal à 3 000 000", A "20 000".
      else if baseTurnover < 5000000 then 30000 -- Classe 6: "Supérieur à 3 000 000 et inférieur 5 000 000", A "30 000".
      else if baseTurnover <= 7000000 then 60000 -- Classe 5: "Supérieur ou égal à 5 000 000 et inférieur ou égal à 7 000 000", A "60 000".
      else if baseTurnover <= 9000000 then 80000 -- Classe 4: "Supérieur à 7 000 000 et inférieur ou égal à 9 000 000", A "80 000".
      else if baseTurnover <= 11000000 then 120000 -- Classe 3: "Supérieur à 9 000 000 et inférieur ou égal à 11 000 000", A "120 000".
      else if baseTurnover <= 13000000 then 160000 -- Classe 2: "Supérieur à 11 000 000 et inférieur ou égal à 13 000 000", A "160 000".
      else 200000 -- Classe 1: "Supérieur à 13 000 000 et inférieur à 15 000 000", A "200 000".
    return charge .other "Contribution des micro-entreprises (déclaratif, zone A)" baseTurnover
      (fun x => x) (fun _ => due) (event := s!"adult {i + 1}") (level := .local)
      (statute := "CGI arts. 532, 533-1, 534, 535, 536; fixed-place declarative CME, zone A; 2026 original pp. 215-216; 2025 fixed rule carried, independent 2025 edition unread")
  else none

def cmeDeclarative : Family :=
  { name := "6000 Contribution des micro-entreprises (déclaratif, zone A)", covers := [.other],
    run := fun _ g _ =>
      if g.entity != .household || !(g.year == 2025 || g.year == 2026) then [] else
      let hj := (g.raw.getObjVal? TaxKernel.K.«household».name).toOption.getD g.household.raw
      let people := ((hj.getObjValAs? (Array Lean.Json) "adults").toOption.getD #[]).toList
      (people.take g.household.adults.length).zipIdx.filterMap fun (a, i) => cmeDeclarativePerson i a }

def cmeForfaitNotes (g : CanonGlobal) : List String :=
  if g.entity == .household && g.household.adults.any (·.selfEmployment != 0) then
    ["CME forfait CGI arts. 533-2/534/535/536: zone A fixed-place activity only, requiring per-adult bfCmeFixedPlace, bfCmeAnnualTurnover, bfCmeAnnualReceipts and bfCmeCity; forfait nonliability or an exemption uses explicit bfCmeForfaitLiable=false, with statutory exclusions/options expressed separately; declarative CME ordinarily applies at the statutory turnover threshold; explicit liberal-profession, livestock, effective-RSI-option or nonliability flags exclude it. The supplied annual turnover also denotes the prior closed-year/startup projected base unless bfCmeDeclarativeBaseTurnover supplies a different base; other zones, ambulant activities, legal persons, daily receipt estimation ordinary IBICA uses explicit per-person bfIbicaTaxableProfit, and BNC is not modelled; 2025 table carried from CGI 2023/2026, separate 2025 table unread"]
  else []

end BfGlobal
