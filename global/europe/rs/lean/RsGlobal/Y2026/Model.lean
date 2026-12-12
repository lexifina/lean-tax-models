import RsGlobal.Model
import TaxKernel.Global2
import RsGlobal.Y2026.PitLine
import RsGlobal.Y2026.NewlySettled
import RsGlobal.Y2026.Req59NewlySettled

/-!
# Serbia: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/rs.json`. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/rs_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT | changed (B): neoporezivi iznos 34 221 | Sl. glasnik 109/25 (secondary) |
| 2200 employer contributions | same (A): чл. 44 unchanged since 1.1.2023 (reviewer R3 rs 10; builder B4) | |
| others | unknown (VAT, CIT, excise not reached by research) | |
-/

namespace RsGlobal.Y2026
open TaxKernel TaxKernel.Global

/-- The 2026 employer-contribution notes (2026 monthly bases 51 297–732 820 applied in Social.family26). -/
def socialNotes26 (args : List String) (g : CanonGlobal) : List String :=
  RsGlobal.Social.unsupported26 args g


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "2200 employer contributions (gap pass)" => .replace [RsGlobal.Y2026.Req59NewlySettled.employer26]
  | "2300 Доприноси предузетника (self-employed SSC)" => .replace [RsGlobal.Social.selfFamily26]
  | "5111 Porez na dodatu vrednost" =>
    .same "serbia-law per-article change tables (official consolidated register texts): ZPDV latest version in force 2026-01-01 changes čl. 10, 14, 21, 28, 31 (tax debtor, supply rules, base, period); čl. 23 (rates) unchanged since 2018-07-01; čl. 25 (exemptions) and čl. 33 (threshold) next change 2027-01-01. (Reviewer R6; builder B7, A)"
  | "1200 Porez na dobit pravnih lica" =>
    .same "serbia-law per-article change tables (official consolidated register texts): ZPDPL has no version between 2025-01-01 and 2027-01-01, so its 2025 text applies in all of 2026; čl. 39 never changed. Grade A. (Reviewer R6; builder B7, A)"
  | "1200 Porez po odbitku (usluge) (pass 8)" =>
    .same "serbia-law per-article change tables (official consolidated register texts): ZPDPL has no version in force between 2025-01-01 and 2027-01-01 (the withholding articles čl. 40 and 40a change on 2027-01-01, future), so its 2025 text applies in all of 2026. Grade A. (Reviewer R6 rs 5; builder B7, A)"
  | "1200 withholding on payments abroad (pass 6)" =>
    .same "serbia-law per-article change tables (official consolidated register texts): ZPDPL has no version in force between 2025-01-01 and 2027-01-01; čl. 40 and 40a change on 2027-01-01 (future). Grade A. (Reviewer R6; builder B7, A)"
  | "4100 Porez na imovinu (Grad Beograd)" =>
    .same "Zakon o porezima na imovinu (SG RS 26/2001–94/2024, mfin.gov.rs DOCX unchanged in 2025–2026) arts. 11–13; City of Belgrade Odluka o visini stope poreza na imovinu (Sl. list grada Beograda 56/2013–96/2022, verified on sllistbeograd.rs through issue 96/2026 of 2026-11-23: Član 1 unchanged in 2026). (ownrs, A)"
  | "4400 Porez na prenos apsolutnih prava (seller)" =>
    .same "Zakon o porezima na imovinu, Paragraf consolidated text fetched 21.11.2026: amendment list ends at 94/2024 (applied from 2025), no 2025 or 2026 amendment. Čl. 30: 2.5 %, seller pays (čl. 25), contract price not below market value (čl. 27); PwC 7.8.2026: 2.5 %. (Reviewer R19; builder B15, A)"
  | "4300 Porez na nasleđe i poklon" =>
    .same "Zakon o porezima na imovinu, Paragraf consolidated text fetched 21.11.2026: amendment list ends at 94/2024 (applied from 2025), no 2025 or 2026 amendment. Čl. 19 (1.5 % second order, 2.5 % third order and others) and čl. 21 exemptions as in 2025. (Reviewer R19; builder B15, A)"
  | "1100 Porez na kapitalni dobitak (15 %) (reviewer F1)" => .replace [RsGlobal.F1Gains0.family26]
  | "5200 Porez na upotrebu motornih vozila" => .replace [RsGlobal.Other.family26]
  | "5121 Akcize (Zakon o akcizama)" => .replace [RsGlobal.Consumption.exciseFamily26]
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "ZPDG čl. 15a neoporezivi iznos zarade 34 221 dinara a month from 1.1.2026 (Sl. glasnik RS 109/2025, parlament.gov.rs 2172-25-LAT..pdf, A); Zakon o doprinosima čl. 36-37, 41-42, 44 2026 monthly bases 51 297–732 820 RSD (Sl. glasnik RS 112/2025, PIO Fund, A); annual tax (čl. 87-89, 2026 average salary not yet published)",
    families := familyYear,
    absent := [] ++ [{ oecd := .wealth, why := "4200: not levied in 2025 and 2026: NEEDS25 (reviewer R22): Not levied in 2025 and 2026: Deloitte Serbia Highlights 2025 and 2026 (both updated January), Other taxes, same wording; consistent with R19 (Zakon o porezima na imovinu, Paragraf text to 94/2024: property, inheritance/gift and transfer taxes only). (reviewer F1)" }],
    notes := ["Serbia 2026: kernel 2.10.0 dated model; family statuses in RsGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => RsGlobal.F1Gains0.notes26 g ++ socialNotes26 args g ++ RsGlobal.Y2026.Req59NewlySettled.unsupported26 g ++ RsGlobal.Other.unsupported26 args g ++ RsGlobal.Consumption.unsupported args g ++ RsGlobal.Property.unsupported args g ++ RsGlobal.Corporate.unsupported args g ++ RsGlobal.Wealth.unsupported args g ++ RsGlobal.Capital.unsupported args g }

def model : GlobalModel := RsGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (RsGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"
#guard (RsGlobal.Social.family26.run [] { id := "g", year := 2026, household := { id := "g", adults := [{ wages := 360000 }] } } []).map (·.due) == [61560, 31704] -- ZDOSO чл. 36, 40(1): twelve monthly minimum bases (2026 PIO published 51.297 динара).
#guard (RsGlobal.Social.family26.run [] { id := "g", year := 2026, household := { id := "g", adults := [{ wages := 360000 }], raw := Lean.Json.mkObj [("rs_fullTime", Lean.Json.bool true)] } } []).map (·.due) == [61560, 31704]
#guard (RsGlobal.Social.family26.run [] { id := "g", year := 2026, household := { id := "g", adults := [{ wages := 10000000 }] } } []).map (·.due) == [879384, 452880]

end RsGlobal.Y2026

namespace RsGlobal
open TaxKernel TaxKernel.Global

/-- Serbia with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end RsGlobal
