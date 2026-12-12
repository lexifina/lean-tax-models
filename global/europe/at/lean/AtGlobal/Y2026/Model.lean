import AtGlobal.Model
import AtGlobal.Y2026.Tobacco
import AtGlobal.Y2026.Consumption
import AtGlobal.Y2026.Social
import AtGlobal.Y2026.PitLine
import AtGlobal.Y2026.Other

/-!
# Austria: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/at.json` (austria-law HEAD) and RESEARCH_ERRATA 2026-11-22. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/at_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT | changed (B) | EStG § 33, § 41 (4), § 67 (1) 2026; ASVG HBGL 231; AV bands, GSVG max at 2025 values |
| 5111 USt | changed (B): 4,9 % Anlage 3 from 2026-07-01 flagged (basket food not separable); excises dropped C | UStG § 10 Abs. 1a |
| 1200 KSt, Abzugsteuer | unchanged | KStG § 22, EStG § 27a |
| 2200/3000 employer | changed: KV, PV on the 2026 Höchstbeitragsgrundlage 97 020 € (`Y2026.Social`); FLAF, AV, IESG, UV, WBF, KommSt C | |
| 5200 VersStG | changed (A, builder B1): electric cars the whole year (2025: 9/12), first registration 2026 deductions (`Y2026.Other`) | VersStG § 4, § 6 RIS 22.11.2026 |
| others | unknown | |
-/

namespace AtGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((AtGlobal.model0.families.filter fun f => ["1200 Körperschaftsteuer", "1200 Abzugsteuer / KESt on payments abroad (pass 8)", "1100 Kapitalvermögen, private Grundstücksveräußerungen", "5111 USt, 5121 MinSt TabSt AlkSt"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Arbeitslosenversicherung (Dienstgeber)", "Krankenversicherung (Dienstgeber)", "Pensionsversicherung (Dienstgeber)", "Dienstgeberbeitrag zum FLAF", "Kommunalsteuer", "Grundsteuer (Wien)", "Grunderwerbsteuer", "Motorbezogene Versicherungssteuer", "Normverbrauchsabgabe"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "4300 Schenkung (nicht erhoben)" => .same "ErbStG 1955 § 1 Abs. 1 Z 2: aufgehoben durch VfGH, BGBl. I Nr. 39/2007; RIS Fassung 01.01.2026"
  | "4300 Erbschaft (nicht erhoben)" => .same "ErbStG 1955 § 1 Abs. 1 Z 1: aufgehoben durch VfGH, BGBl. I Nr. 9/2007; RIS Fassung 01.01.2026"
  | "4200 Vermögensteuer (nicht erhoben)" => .same "Vermögensteuergesetz 1954 § 25a, BGBl. Nr. 818/1993 Art. XII: seit 1994 nicht anwendbar"
  | "2200/3000 employer contributions" => .replace AtGlobal.Y2026.Social.families
  | "5111 USt, 5121 MinSt TabSt AlkSt" =>
    .replace AtGlobal.Y2026.Tobacco.families
  | "1200 Körperschaftsteuer" => .replace ((AtGlobal.model0.families.filter (·.name == "1200 Körperschaftsteuer")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Arbeitslosenversicherung (Dienstgeber)", "Krankenversicherung (Dienstgeber)", "Pensionsversicherung (Dienstgeber)", "Dienstgeberbeitrag zum FLAF", "Kommunalsteuer", "Grundsteuer (Wien)", "Grunderwerbsteuer", "Motorbezogene Versicherungssteuer", "Normverbrauchsabgabe"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: KStG § 22 Abs. 1 (23 %) at austria-law HEAD; the 2026 in-force items of § 26c (Z 95-99) touch § 22 Abs. 2, § 24 Abs. 5, § 10a, not the rate (A; RESEARCH_ERRATA 2026-11-22)" } })
  | "1200 Abzugsteuer / KESt on payments abroad (pass 8)" => .replace ((AtGlobal.model0.families.filter (·.name == "1200 Abzugsteuer / KESt on payments abroad (pass 8)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Arbeitslosenversicherung (Dienstgeber)", "Krankenversicherung (Dienstgeber)", "Pensionsversicherung (Dienstgeber)", "Dienstgeberbeitrag zum FLAF", "Kommunalsteuer", "Grundsteuer (Wien)", "Grunderwerbsteuer", "Motorbezogene Versicherungssteuer", "Normverbrauchsabgabe"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: EStG § 27a Abs. 1 Z 2 (27,5 %) at austria-law HEAD; the 2026 items of § 124b touch § 27 Abs. 5-6, not § 27a (A)" } })
  | "1100 Kapitalvermögen, private Grundstücksveräußerungen" => .replace ((AtGlobal.model0.families.filter (·.name == "1100 Kapitalvermögen, private Grundstücksveräußerungen")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Arbeitslosenversicherung (Dienstgeber)", "Krankenversicherung (Dienstgeber)", "Pensionsversicherung (Dienstgeber)", "Dienstgeberbeitrag zum FLAF", "Kommunalsteuer", "Grundsteuer (Wien)", "Grunderwerbsteuer", "Motorbezogene Versicherungssteuer", "Normverbrauchsabgabe"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: EStG 1988 § 27a (27,5 %), § 30a (30 %) untouched 2025-01-01..2026-11-22 in austria-law; § 27 amendments outside (3) (research reviewer H errata, A; builder 5)" } })
  | "5200 Normverbrauchsabgabe (pass 10)" => .same "NoVAG 1991 § 6 in the RIS versions of 1.7.2025 and 30.7.2026: Abs. 1, 2, 4, 7 identical; the new NEFZ x 1,27 option and Abs. 8 (Ukraine) not modelled (errata H3 at 13)"
  | "5200 Motorbezogene Versicherungssteuer (pass 10)" => .replace AtGlobal.Y2026.Other.families
  | "4100 Grundsteuer (Wien)" =>
    .same "RIS OGD BrKons, GrStG 1955 as in force on 2026-11-22: § 18 and § 19 in the version in force since 27.6.2001, § 27 since 1.1.1956; no paragraph of the Act has a version in force from 2025 or later (latest § 28, 23.7.2024). (Reviewer R1; builder B1, A)"
  | "4400 transfer duties" =>
    .same "2026-11-23: RIS consolidated GrEStG 1987 (Gesetzesnummer 10004531) read at three dates, versions in force on 1.1.2025, 1.1.2026 and 22.11.2026: par. 7 Abs. 1 Z 3 reads \"In allen uebrigen Faellen betraegt die Steuer 3,5%\" in all three, so the 3.5 % rate (on the Gegenleistung, 2 % on Einheitswert ... (reviewer RW1; builder Y1, A)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "EStG § 33 Abs. 1, 4, 5, 6, 8, § 41 Abs. 4, § 67 Abs. 1 as at austria-law HEAD (2026 text; RESEARCH_ERRATA at pit, A); ASVG Höchstbeitragsgrundlage 231 a day (A); 1.x copy AtGlobal/Y2026/Pit (yp2026); Kinderabsetzbetrag and FLAG amounts frozen (B); AMPFG § 2a bands, GSVG maximum, § 10 base kept at 2025 values (builder query), so B",
    families := familyYear,
    absent := [{ oecd := .estate, why := "\"There are no inheritance, estate, or gift taxes in Austria\" (PwC individual other taxes 23.7.2026); ErbStG 1955 still inapplicable (§ 34 (1) Z 13) as in 2025. (builder B13)" }, { oecd := .wealth, why := "\"Außerkrafttreten § 25 a. Dieses Gesetz ist auf Sachverhalte nicht mehr anzuwenden, die nach dem 31. Dezember 1993 liegen.\" (Steuerreformgesetz 1993, BGBl. Nr. 818/1993, Art. XII; BGBl. ausgegeben am 30. November 1993, 300. Stück) (builder B13)" }],
    notes := ["Austria 2026: kernel 2.10.0 dated model; family statuses in AtGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => ((AtGlobal.Y2026.Consumption.unsupported args g).filter (fun s => !s.startsWith "5121 Tabaksteuer: 2026 not modelled")) ++ AtGlobal.Y2026.Tobacco.notes26 g ++ (if g.vehicles.any (fun v => v.newReg && !(AtGlobal.Other.p10atNova.any (·.selects g.year v))) then ["5200 Normverbrauchsabgabe: a vehicle no rule reaches: cars without CO2 (§ 6 (6) cylinder-capacity rule not modelled), motorcycles, vans (grade C)"] else []) ++ AtGlobal.Corporate.unsupported args g ++ droppedNotes args g ++ AtGlobal.Y2026.Social.unsupported26 args g ++ AtGlobal.Y2026.Other.unsupported26 g }

def model : GlobalModel :=
  let prior := AtGlobal.Cover.wrapModel 2026 (AtGlobal.model0.forYear plan)
  { prior with route := Social.wbfRoute prior.route }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (AtGlobal.model0.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end AtGlobal.Y2026

namespace AtGlobal
open TaxKernel TaxKernel.Global

/-- Austria with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end AtGlobal
