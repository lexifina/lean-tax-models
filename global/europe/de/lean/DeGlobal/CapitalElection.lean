import TaxKernel.Global2

/-!
# Capital-income assessment application

EStG §32d(6), current official 2026 page (consolidation 15 October 2026):
"Auf Antrag des Steuerpflichtigen ... wenn dies zu einer niedrigeren
Einkommensteuer einschließlich Zuschlagsteuern führt (Günstigerprüfung)."
"Der Antrag kann ... nur einheitlich für sämtliche Kapitalerträge gestellt
werden." Joint assessment includes both spouses' capital income.
https://www.gesetze-im-internet.de/estg/__32d.html
Official ELSTER instructions for the 2025 income-tax return, Anlage KAP:
"Wenn Sie die Günstigerprüfung beantragen möchten, haken Sie bitte das Feld
in der Zeile 4 an." "Für die Günstigerprüfung müssen Sie sämtliche
Kapitalerträge angeben." The 2025 archive copy with mismatched index hash
is excluded as year evidence. Held URLs/version dates/hashes/conditions:
owner CAPITAL_ELECTION26_LAW_READY.json.
Official annual ELSTER instructions for 2022, 2023 and 2024, Anlage KAP
Zeile 4, contain the same application and all-income requirements quoted
above. URLs: https://www.elster.de/eportal/helpGlobal?themaGlobal=help_est_ufa_10_2022
https://www.elster.de/eportal/helpGlobal?themaGlobal=help_est_ufa_10_2023
https://www.elster.de/eportal/helpGlobal?themaGlobal=help_est_ufa_10_2024
Owner ELECTION_HISTORY27_LAW_READY.json records each annual body hash.

The native and legacy 2022–2026 default uses the ordinary existing assessment. --32d6
states an application for all capital income in the assessment; the existing
lower-tax comparison remains unchanged. --no-32d6 and the existing GETTSIM
compatibility setting retain precedence. No figure or calculation for years outside 2022–2026 changes.
Every family receives the same setting as the full PIT, including families
that capture an earlier model for assessment increments.
-/
namespace DeGlobal.CapitalElection
open TaxKernel TaxKernel.Global

def argsFor (year : Nat) (args : List String) : List String :=
  if (year < 2022 || year > 2026) || args.contains "--32d6" ||
      args.contains "--no-32d6" || args.contains "--gettsim-compat" then args
  else args ++ ["--no-32d6"]

def family (f : Family) : Family :=
  { f with run := fun args g prev => f.run (argsFor g.year args) g prev }

def wrap (m : GlobalModel) : GlobalModel :=
  { m with pit := fun args c => m.pit (argsFor c.year args) c, families := m.families.map family, unsupported := fun args g => m.unsupported (argsFor g.year args) g }

def dated (d : DatedModel) : DatedModel :=
  { base := wrap d.base, years := d.years.map wrap }

end DeGlobal.CapitalElection
