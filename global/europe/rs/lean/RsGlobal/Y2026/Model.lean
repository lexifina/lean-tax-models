import RsGlobal.Model
import TaxKernel.Global2
import RsGlobal.Y2026.PitLine

/-!
# Serbia: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| PIT | changed: neoporezivi iznos 34 221 | Sl. glasnik 109/25 (secondary) |
| 2200 employer contributions | same: чл. 44 unchanged since 1.1.2023 | |
| others | unknown (VAT, CIT, excise not reached by research) | |
-/

namespace RsGlobal.Y2026
open TaxKernel TaxKernel.Global

/-- The 2025 employer-contribution notes for 2026 (the maximum base of 2026 not read either). -/
def socialNotes26 (args : List String) (g : CanonGlobal) : List String :=
  (RsGlobal.Social.unsupported args g).map fun s => s.replace "the 2025 amount was not read" "the 2026 amount was not read"


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "2200 employer contributions (gap)" => .same "Закон о доприносима за обавезно социјално осигурање чл. 44 ст. 2 (employer ПИО 10 %, здравство 5,15 %) last changed 1.1.2023: serbia-law zakon-2004-84-37, 20 versions, the latest in force 1.2.2026; чл. 13 bases change each 1 February: the maximum base is not applied, as in 2025"
  | "5111 Porez na dodatu vrednost" =>
    .same "serbia-law per-article change tables (official consolidated register texts): ZPDV latest version in force 2026-01-01 changes čl. 10, 14, 21, 28, 31 (tax debtor, supply rules, base, period); čl. 23 (rates) unchanged since 2018-07-01; čl. 25 (exemptions) and čl. 33 (threshold) next change 2027-01-01."
  | "1200 Porez na dobit pravnih lica" =>
    .same "serbia-law per-article change tables (official consolidated register texts): ZPDPL has no version between 2025-01-01 and 2027-01-01, so its 2025 text applies in all of 2026; čl. 39 never changed."
  | "1200 Porez po odbitku (usluge) (8)" =>
    .same "serbia-law per-article change tables (official consolidated register texts): ZPDPL has no version in force between 2025-01-01 and 2027-01-01 (the withholding articles čl. 40 and 40a change on 2027-01-01, future), so its 2025 text applies in all of 2026."
  | "1200 withholding on payments abroad (6)" =>
    .same "serbia-law per-article change tables (official consolidated register texts): ZPDPL has no version in force between 2025-01-01 and 2027-01-01; čl. 40 and 40a change on 2027-01-01 (future)."
  | "4400 Porez na prenos apsolutnih prava (seller)" =>
    .same "Zakon o porezima na imovinu, Paragraf consolidated text fetched 21.11.2026: amendment list ends at 94/2024 (applied from 2025), no 2025 or 2026 amendment. Čl. 30: 2.5 %, seller pays (čl. 25), contract price not below market value (čl. 27); PwC 7.8.2026: 2.5 %."
  | "4300 Porez na nasleđe i poklon" =>
    .same "Zakon o porezima na imovinu, Paragraf consolidated text fetched 21.11.2026: amendment list ends at 94/2024 (applied from 2025), no 2025 or 2026 amendment. Čl. 19 (1.5 % second order, 2.5 % third order and others) and čl. 21 exemptions as in 2025."
  | "1100 Porez na kapitalni dobitak (15 %) (F1)" => .replace [RsGlobal.F1Gains0.family26]
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "ZPDG čl. 15a neoporezivi iznos zarade 34 221 dinara a month from 1.1.2026 (Sl. glasnik RS 109/25; secondary Biznis.rs/Kurir, B; errata C2); 2026-only copy RsGlobal/Y2026/Pit, copy check diff=0 before patching, 3 guards; annual tax (čl. 87-89, 2026 average salary not published), contribution rates and bases kept at 2025 (flagged)",
    families := familyYear,
    absent := [] ++ [{ oecd := .wealth, why := "4200: not levied in 2025 and 2026: Not levied in 2025 and 2026: Deloitte Serbia Highlights 2025 and 2026 (both updated January), Other taxes, same wording; consistent with R19 (Zakon o porezima na imovinu, Paragraf text to 94/2024: property, inheritance/gift and transfer taxes only)." }],
    notes := ["Serbia 2026: kernel 2.10.0 dated model; family statuses in RsGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => RsGlobal.F1Gains0.notes26 g ++ socialNotes26 args g }

def model : GlobalModel := RsGlobal.model.forYear plan

#guard (RsGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"
#guard (socialNotes26 [] { id := "g", household := { id := "g", adults := [{ wages := 100000 }] } }).any (fun s => (s.splitOn "the 2026 amount was not read").length == 2)

end RsGlobal.Y2026

namespace RsGlobal
open TaxKernel TaxKernel.Global

/-- Serbia with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end RsGlobal
