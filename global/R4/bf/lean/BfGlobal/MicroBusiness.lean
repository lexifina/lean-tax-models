import R4Common

/-!
Burkina Faso: CME forfait, fixed-place activity in zone A (Ouagadougou and Bobo-Dioulasso).
CGI 2026 edition October 2026, arts. 532-536, pp. 215-216:
https://dgi.bf/wp-content/uploads/2026/10/CGI-2026-v2.pdf
Held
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
no art. 534 CSE/liberal exclusion, no art. 535 effective RSI option and no exemption are
caller-certified by bfCmeForfaitLiable. Fixed-place activity is bfCmeFixedPlace; city and
actual gross annual turnover (bfCmeAnnualTurnover) and estimated gross annual receipts
(bfCmeAnnualReceipts) are separate explicit inputs. Daily-to-annual estimation, ambulant
activity, declarative regime and other zones are not modelled. Net business earnings do
not establish gross receipts. Head 6000 is a provisional composite-tax mapping; 4300 is
estate/gift tax and is inappropriate. Local level mapping: collectivités territoriales; named cities in zone A. Precise beneficiary level unverified.
-/

namespace BfGlobal
open TaxKernel TaxKernel.Global

private def cmeCitation : String :=
  "CGI arts. 532, 533-2, 534, 535, 536; fixed-place CME forfait, zone A; 2026 original table read; 2025 fixed table carried from CGI 2023/2026, separate 2025 table unread"

private def cmePerson (i : Nat) (a : Lean.Json) : Option Charge := do
  let liable ← (a.getObjValAs? Bool "bfCmeForfaitLiable").toOption
  let fixed ← (a.getObjValAs? Bool "bfCmeFixedPlace").toOption
  let turnover ← (a.getObjValAs? Int "bfCmeAnnualTurnover").toOption
  let receipts ← (a.getObjValAs? Int "bfCmeAnnualReceipts").toOption
  let city ← (a.getObjValAs? String "bfCmeCity").toOption
  -- Art. 533-2: "inférieur à 5 000 000 de francs CFA"; art. 536: zone A named cities.
  if liable && fixed && turnover >= 0 && turnover < 5000000 && receipts >= 0 && receipts < 5000000 &&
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
      let hj := (g.raw.getObjVal? "household").toOption.getD g.household.raw
      let people := ((hj.getObjValAs? (Array Lean.Json) "adults").toOption.getD #[]).toList
      (people.take g.household.adults.length).zipIdx.filterMap fun (a, i) => cmePerson i a }

def cmeForfaitNotes (g : CanonGlobal) : List String :=
  if g.entity == .household && g.household.adults.any (·.selfEmployment != 0) then
    ["CME forfait CGI arts. 533-2/534/535/536: zone A fixed-place activity only, requiring per-adult bfCmeForfaitLiable, bfCmeFixedPlace, bfCmeAnnualTurnover, bfCmeAnnualReceipts and bfCmeCity; other zones, ambulant/declarative regimes, daily receipt estimation and BIC/BNC not modelled; 2025 table carried from CGI 2023/2026, separate 2025 table unread"]
  else []

end BfGlobal
