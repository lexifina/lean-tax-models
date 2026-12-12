import NlGlobal.Model
import NlGlobal.Y2026.PitLine
import NlGlobal.Y2026.PitGuards
import NlGlobal.Y2026.Other
import NlGlobal.Y2026.Property
import NlGlobal.Y2026.Transfers
import NlGlobal.Y2026.Social
import NlGlobal.Y2026.Consumption

/-!
# Netherlands: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/nl.json` (wetten.overheid.nl, geldig op 2026-01-01). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/nl_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT | changed (A; box 3 B) | 1.x copy + y2026 (nl_patch26.py): IB 2026 text, AKW/Wkb/WML 2026, premies, Zvw |
| 5111 Omzetbelasting | VAT kept (filter), excises dropped C | art. 9, 25a 2026 text |
| 1200 Vpb, bronbelasting, no service WHT | unchanged | 2026 texts |
| 5200 MRB | changed (Y2026/Other.lean) | art. 23, 23b 2026 text (EV 70 %, PHEV full) |
| 4400 overdrachtsbelasting | changed (Y2026/Property.lean) | art. 14 lid 2 8 %, art. 15 p 555 000 |
| 4300 erfbelasting | changed (Y2026/Transfers.lean) | art. 24, 32 2026 text |
| 4100 OZB | unchanged (errata H3 nl 13, builder 5) | Gemeentewet art. 220-220h 2025 = 1.10.2026 |
| 5121 accijns | changed (Y2026/Consumption.lean, errata H3 nl 2) | Wet op de accijns art. 27 from 1.1.2026 |
| 1200 Dividendbelasting | unchanged (errata H3 nl 4) | Wet DB 1965 art. 5 |
-/

namespace NlGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((NlGlobal.model.families.filter fun f => ["5111 Omzetbelasting", "1200 Vennootschapsbelasting", "1200 Bronbelasting (rente, royalty's) (pass 8)", "1200 Geen bronheffing op dienstvergoedingen (lichamen) (pass 9)", "1200 Geen bronheffing op dienstvergoedingen (natuurlijke personen) (pass 10)", "5200 Motorrijtuigenbelasting (pass 10)", "4400 transfer duties", "4300 erfbelasting", "2200/3000 employer contributions"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Accijns", "accijns", "Tabak", "Verbruiksbelasting"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5200 BPM (personenauto)" => .replace [NlGlobal.Y2026.Other.bpmF26]
  | "5200 Motorrijtuigenbelasting (pass 10)" => .replace ((NlGlobal.Y2026.Other.families).map fun f => { f with run := fun a g p => (f.run a g p).filter fun ch => !(["OZB eigenaren (woningen)"].any fun t => ch.tax.startsWith t) })
  | "4400 transfer duties" => .replace ((NlGlobal.Y2026.Property.families).map fun f => { f with run := fun a g p => (f.run a g p).filter fun ch => !(["OZB eigenaren (woningen)"].any fun t => ch.tax.startsWith t) })
  | "4300 erfbelasting" => .replace ((NlGlobal.Y2026.Transfers.families).map fun f => { f with run := fun a g p => (f.run a g p).filter fun ch => !(["OZB eigenaren (woningen)"].any fun t => ch.tax.startsWith t) })
  | "2200/3000 employer contributions" => .replace ((NlGlobal.Y2026.Social.families).map fun f => { f with run := fun a g p => (f.run a g p).filter fun ch => !(["OZB eigenaren (woningen)"].any fun t => ch.tax.startsWith t) })
  | "5111 Omzetbelasting" => .replace ((NlGlobal.model.families.filter (·.name == "5111 Omzetbelasting")).map fun f =>
      { f with run := fun a g p => (((f.run a g p).filter fun ch => !(["Accijns", "accijns", "Excise", "Tabak", "Verbruiksbelasting", "Dividendbelasting", "OZB eigenaren (woningen)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Wet OB 1968 art. 9 (21 % / 9 %) and 25a in the 2026 text (A); art. 11 vrijstellingen not re-read; wetten.overheid.nl consolidated text geldig op 2026-01-01 (y2026/research/nl.json)" }) ++ NlGlobal.Y2026.Consumption.excise26Charges g.consumption })
  | "1200 Vennootschapsbelasting" => .replace ((NlGlobal.model.families.filter (·.name == "1200 Vennootschapsbelasting")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["OZB eigenaren (woningen)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ (if ch.tax.startsWith "Dividendbelasting" then "; 2026: Wet op de dividendbelasting 1965 art. 5 (15 %), version geldend van 01-01-2025 t/m heden read 22.11.2026 (wetten.overheid.nl BWBR0002515; errata H3 nl 4): unchanged" else "; 2026: Wet Vpb 1969 art. 22 (19 % / 25,8 %, 200 000) in the 2026 text (A); wetten.overheid.nl consolidated text geldig op 2026-01-01 (y2026/research/nl.json)") } })
  | "1200 Bronbelasting (rente, royalty's) (pass 8)" => .replace ((NlGlobal.model.families.filter (·.name == "1200 Bronbelasting (rente, royalty's) (pass 8)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["OZB eigenaren (woningen)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Wet bronbelasting 2021: rate = highest Vpb rate (25,8 %), Vpb art. 22 2026 text; act itself not re-read (B); wetten.overheid.nl consolidated text geldig op 2026-01-01 (y2026/research/nl.json)" } })
  | "1200 Geen bronheffing op dienstvergoedingen (lichamen) (pass 9)" => .replace ((NlGlobal.model.families.filter (·.name == "1200 Geen bronheffing op dienstvergoedingen (lichamen) (pass 9)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["OZB eigenaren (woningen)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: no withholding on services in the 2026 Vpb text (B); wetten.overheid.nl consolidated text geldig op 2026-01-01 (y2026/research/nl.json)" } })
  | "1200 Geen bronheffing op dienstvergoedingen (natuurlijke personen) (pass 10)" => .replace ((NlGlobal.model.families.filter (·.name == "1200 Geen bronheffing op dienstvergoedingen (natuurlijke personen) (pass 10)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["OZB eigenaren (woningen)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: Wet IB 2001 art. 7.1, 7.2 2026 text: no withholding (B); wetten.overheid.nl consolidated text geldig op 2026-01-01 (y2026/research/nl.json)" } })
  | "4100 Onroerendezaakbelastingen (eigenaren, woningen) (local rate input, framework pass)" => .same "Gemeentewet art. 220-220h identical in the versions geldend 01-01-2025 and 01-10-2026 t/m heden (wetten.overheid.nl BWBR0005416, read 22.11.2026; errata H3 nl 13); the municipal rate stays an input"
  | "1100 Inkomstenbelasting box 2 (aanmerkelijk belang) (reviewer F2)" => .replace [NlGlobal.F2Gains0.family26]
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "Wet IB 2001 geldig op 2026-01-01 (art. 2.10, 2.10a, 2.12, 2.13, 3.76, 5.2, 5.3, 5.5, 8.10, 8.11, 8.14a, 8.17, 8.18; y2026/research/src/nl/wetib-2.10-2026.html); AKW art. 12 lid 3 (2026-01-01, 2026-07-01), Wkb art. 1-2, WML art. 8 (2026-01-01; y2026/build/b2/nl_s3/law/); premies volksverzekeringen 2026 17,90/0,10/9,65 % to 38 883 (Belastingdienst table 2024-2026); Zvw 4,85 % / 79 409 (Belastingdienst, NLTax.Params); box3 annual projection: bank1.28%/debt2.70% from Belastingdienst2026 provisional publication; WetIB5.2/10.6ter, definitive2026 bank/debt rates not yet published",
    families := familyYear,
    absent := [{ oecd := .wealth, why := "Vermogensbelasting not levied: none in the 2026 texts read (B)" }],
    notes := ["Netherlands 2026: kernel 2.10.0 dated model; family statuses in NlGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => NlGlobal.F2Gains0.notes26 g ++ NlGlobal.Y2026.Other.unsupported args g ++ NlGlobal.Y2026.Consumption.unsupported26 g ++ NlGlobal.Y2026.Property.unsupported args g ++ NlGlobal.Transfers.unsupported args g ++ NlGlobal.Corporate.unsupported args g ++ (if g.entity == .household then ["1100 PIT2026 Box3 annual projection uses published provisional bank1.28% and debt2.70% (Belastingdienst2026; WetIB5.2/10.6ter). Definitive2026 bank/debt rates are not yet published. Proven actual return, when supplied, is compared with this provisional deemed benchmark; this is not a definitive assessment or the authority provisional-notice procedure (grade B)."] else []) ++ droppedNotes args g }

def model : GlobalModel := NlGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard NlGlobal.model.families.all (fun f => !plan.isUnknown f)
#guard model.year == "2026"

end NlGlobal.Y2026

namespace NlGlobal
open TaxKernel TaxKernel.Global

/-- Netherlands with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end NlGlobal
