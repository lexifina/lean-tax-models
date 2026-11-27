import SzGlobal.Model
import SzGlobal.Y2026.PitLine
import SzGlobal.Y2026.Social
import SzGlobal.Y2026.Consumption

/-!
# SZ: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| 5123 customs import duties | same: WTO IDB applied tariff notified for 2026 (HS 2022, member C748) read --year 2026 (cache customs/ |
| 5121 Excise duties (SACU common excise tariff, Schedule No. 1 Part 2A) | changed: SACU common amounts from 25.2.2026 (Y2026/Consumption.lean) |
| 1200 Corporate income tax | changed: interest WHT 10 % → 15 % from year of assessment 2026 (ITO 1975 s. 27, as amended by Income Tax (Amendment) Act 2023 s. 11; ERS Rates and Thresholds live 2026-11-27) |
-/

namespace SzGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((SzGlobal.model.families.filter fun f => ["5123 customs import duties", "5121 Excise duties (SACU common excise tariff, Schedule No. 1 Part 2A)"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Withholding on payments to non-residents", "Corporate income tax", "Eswatini National Provident Fund, employer contribution (5 % of wages up to E4 000 a month)", "Value Added Tax"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (incomplete)"

/-- 2026 WHT: interest WHT raised from 10 % to 15 % (ITO 1975 s. 27 as amended by Income Tax
(Amendment) Act 2023 s. 11: "by deleting the word 'ten' between 'to' and 'per' and replacing it
with 'fifteen'"; ERS Rates and Thresholds (https://www.ers.org.sz/IncomeTax/RatesandThres, fetched
2026-11-27): "Non-resident tax on interest I Outside SACU 15%"; OECD CIT Stats
TIME_PERIOD=2026 OBS_VALUE=15, TIME_PERIOD=2025 OBS_VALUE=10 — transition after year of assessment 2025.) -/
def whtR26 : Wht :=
  { name := "Withholding on payments to non-residents",
    rules := [{ kind := .royalty, rateBp := 1500, statute := "ITO 1975 (ERS guide): royalties 15 %" },
              { kind := .services, rateBp := 1500, statute := "ITO 1975 (ERS guide): management fees and services contracts 15 %" },
              { kind := .interest, rateBp := 1500, statute := "ITO 1975 s. 27, as amended by Income Tax (Amendment) Act 2023 s. 11 (fifteen per cent); ERS Rates and Thresholds 2026-11-27: Outside SACU 15 %" },
              { kind := .dividend, rateBp := 1500, statute := "Income Tax Order 1975 s. 21 (2) (non-resident shareholders tax 15 %)" }] }

#guard whtR26.amount { kind := .interest, amount := 1000000 } == 150000

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5121 Excise duties (SACU common excise tariff, Schedule No. 1 Part 2A)" => .replace (([SzGlobal.Y2026.excise26]).map fun f => { f with run := fun a g p => (f.run a g p).filter fun ch => !(["Withholding on payments to non-residents", "Corporate income tax", "Eswatini National Provident Fund, employer contribution (5 % of wages up to E4 000 a month)", "Value Added Tax"].any fun t => ch.tax.startsWith t) })
  | "5123 customs import duties" => .replace ((SzGlobal.model.families.filter (·.name == "5123 customs import duties")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Withholding on payments to non-residents", "Corporate income tax", "Eswatini National Provident Fund, employer contribution (5 % of wages up to E4 000 a month)", "Value Added Tax"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ (if (["Stamp duty on transfer deeds of immovable property (0,35 % up to E7 000, 0,85 % of the whole value above)", "Transfer duty on acquisitions of fixed property (2 % to E40 000, 4 % to E60 000, 6 % above)"].any fun t => ch.tax.startsWith t) then "; 2026: carried forward, 2026 unverified (Y26, 2026-11-26)" else "; 2026: WTO IDB applied tariff notified for 2026 (HS 2022, member C748) read --year 2026 (cache customs/cache/idb/C748_2026, 112 requests) for the 22 HS6 of customs/packs/sz.json and compared row by row with the 2025 notification the model uses (research_r/cmp_all_r6.py C748): 89 ...") } })
  | "5111 Value Added Tax" =>
    .same "PwC Eswatini (Last reviewed 17.11.2026) corporate and individual other taxes: VAT standard rate 15 %."
  | "1200 Corporate income tax" =>
    .replace [{ SzGlobal.corporate with
        run := fun _ g _ => if g.entity != .company then [] else
          [R4.citCharge SzGlobal.citR SzGlobal.minT g.company
            "Income Tax Act 2023 (in force 1 July 2024): company rate 25 %; ITO 1975 s. 27 amended by Act 2023 s. 11: interest WHT 15 % from year of assessment 2026 (ERS Rates 2026-11-27)" (step := 1)] ++
          whtR26.charges g.company }]
  | "2200 Eswatini National Provident Fund, employer contribution (5 % of wages up to E4 000 a month)" =>
    .replace SzGlobal.Y2026.Social.families
  | "4400 Stamp duty on transfer deeds of immovable property (0,35 % up to E7 000, 0,85 % of the whole value above)" => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"
  | "4400 Transfer duty on acquisitions of fixed property (2 % to E40 000, 4 % to E60 000, 6 % above)" => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "Year of assessment 2026/27: ENPF (Statutory Contributions) Regulations 2025 (LN 5 of 2025) reg. 2 (1) (b)-(c): employee 5 % on wages up to E4,300 a month in 2026 and E4,600 in 2027 (six months each, annual cap E53,400); Third Schedule rates 20-33 %, rebate E8,200 (E10,900 over 60), dividends and interest 10 %: unchanged (PwC Eswatini, last reviewed 17.11.2026); 2026-only copy SzGlobal/Y2026/Pit (pit, B)",
    families := familyYear,
    absent := [{ oecd := .payroll, why := "PwC Eswatini (Last reviewed 17.11.2026) corporate other taxes, Payroll taxes: only PAYE withholding is described; no training or payroll levy (not levied in 2026, as in 2025; the 1982 Act needs an ..." }],
    notes := ["SZ 2026: kernel 2.10.0 dated model; family statuses in SzGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => (if g.consumption.any (fun s => s.good == .beer || s.good == .wine || s.good == .spirits || s.good == .cigarettes) then ["5121 Eswatini 2026 excise: the SACU common amounts from 25.2.2026 (Namibia GN 111 of 2026); Eswatini's own adopting notice for 2026 not read"] else []) ++ droppedNotes args g }

def model : GlobalModel := SzGlobal.model.forYear plan

#guard (SzGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end SzGlobal.Y2026

namespace SzGlobal
open TaxKernel TaxKernel.Global

/-- SZ with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end SzGlobal
