import SmGlobal.Model
import TaxKernel.Global2
import SmGlobal.Y2026.Corporate
import SmGlobal.Y2026.PitLine
import SmGlobal.Y2026.Monofase
import SmGlobal.Y2026.Social

/-!
# SM: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: y2026/research/sm.json. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/sm_cfg.json`.

| 2025 family | 2026 |
|---|---|
| IGR persone giuridiche | changed 17 -> 18 % (A) | replace |
| PIT | changed (Legge 141/2025: C1 c. 3, art. 14, art. 16 c. 9 out, art. 16 c. 8 bis / E3 credit in; A/B) | Y2026/PitLine.lean, Y2026/Pit/ |
| others | unknown | |
-/

namespace SmGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 Imposta generale sui redditi (persone giuridiche) (pass 9)" => .replace SmGlobal.Y2026.Corporate.families
  | "1200 Ritenute alla fonte su redditi corrisposti a non residenti (pass 9)" =>
    .same "san-marino-law holds the Consiglio Grande e Generale testo coordinato of Legge 166/2013 \"aggiornato al 22.12.2025\", which was still the current edition when the repo retrieved the testi coordinati on 28.10.2026 (no 2026 amendment consolidated; (Reviewer R7; builder B8, A)"
  | "1200 Ritenuta sui redditi di lavoro autonomo (royalty) (pass 10)" =>
    .same "san-marino-law holds the Consiglio Grande e Generale testo coordinato of Legge 166/2013 \"aggiornato al 22.12.2025\", which was still the current edition when the repo retrieved the testi coordinati on 28.10.2026 (no 2026 amendment consolidated; (Reviewer R7; builder B8, A)"
  | "1100 Plusvalenze patrimoniali (IGR art. 41; reviewer G1)" => .replace [SmGlobal.Capital.familyAt 1000 SmGlobal.Capital.statute26]
  | "4300 Imposta di successione (reviewer F2)" => .same "NEEDS25 (reviewer R22): Imposta di successione (Legge 84/1981, testo coordinato updated to 3.6.2025, read in san-marino-law): the tax is levied on each heir's or legatee's net share, by bands (art. 2: \"per ogni quota netta ... e per i singoli scaglioni\"), with lifetime gifts to the heir counted for the rate and the gift tax paid credited. Tariff: direct line and spouse, and brothers and sisters, a fixed EUR 100; uncles/aunts and nephews/nieces 5 % to EUR 125,000 rising to 30 % above EUR 4,100,000; great-uncles and grand-nephews 8 % to 35 %; other relatives and unrelated persons 10 % to 45 % (bands 125,000 / 250,000 / 500,000 / 1,000,000 / 1,250,000 / 1,750,000 / 2,500,000 / 4,100,000). Minimum tax EUR 100 (Legge 171/2022 art. 23). The declaration of the estate also bears a stamp duty of 0.1 % of the net estate, minimum EUR 15 (DD 61/2021 art. 5). 2025 grade A (text in force); 2026 B: no newer coordinated edition at 16.11.2026. (reviewer F2)"
  | "4400 Imposta di registro e di trascrizione (trasferimenti di immobili)" =>
    .same "the reduced registration tax on transfers of real estate (Legge 85/1981 Tabella A n. 1 par. 1, reduction of art. 18 Legge 223/2020: 2,5 % for deeds of 2025 under Legge 202/2024 art. 1 c. 3) is extended to deeds of 1.1-31.12.2026 by Legge 158/2025 art. 1 c. 3, which also extends it to transfers o ... (Reviewer R20; builder B17, A)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "Legge 166/2013 testo coordinato 22.12.2025 (Legge 141/2025), as read for 2025: art. 148 c. 8 ends the old art. 16 on 31.12.2025 (A): art. 16 c. 9 credit abrogated, art. 16 c. 8 bis credit by Allegato E art. E3 Tabella 1 (A); Allegato C C1 c. 3 deduction abrogated and the art. 14 SMaC spending deduction removed from 2026 (Legge141/2025art54(1)/(2)read:appliesfromtaxperiod2026,olderperiodskeeppriorlaw); E3(2)undocumentedcreditdecreasesproportionally8360to16720,correctedfromfixedbands; documentedSMaCpoint-incomeinterpolationunverified; tariff C1 c. 1, art. 24 c. 4, art. 26 unchanged (A); art. 16 c. 7 bis credits not modelled",
    families := familyYear,
    extra := SmGlobal.Y2026.Monofase.families ++ SmGlobal.Y2026.Social.families,  -- rc 1 Dec 2026: imposta monofase 17 %, Tabella A 2 %, Tabella B 6 %, feminine hygiene 6 % -> 2 % from 1.8.2026 (Y2026/Monofase.lean)
    absent := [],
    notes := ["SM 2026: kernel 2.10.0 dated model; family statuses in SmGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => SmGlobal.F2Gifts11.notes26 g ++ [] ++ SmGlobal.Capital.unsupported args g ++ SmGlobal.Y2026.Monofase.notes g }

def model : GlobalModel := SmGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (SmGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end SmGlobal.Y2026

namespace SmGlobal
open TaxKernel TaxKernel.Global

/-- SM with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end SmGlobal
