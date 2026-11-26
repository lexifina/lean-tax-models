import NgGlobal.Model
import NgGlobal.Y2026.Corporate
import NgGlobal.Y2026.Pit
import NgGlobal.Y2026.Other

/-!
# Nigeria: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

117 Vol. 112, in force 2026-01-01).

| 2025 family | 2026 |
|---|---|
| 1200 Tertiary education tax | repealed (NTA s. 196 (5)) |
| all other families | unknown (incomplete) |
| 1200 Companies income tax | changed: NTA s. 56 0 % / 30 %, development levy 4 % (s. 59) | `Y2026.Corporate` |
| PIT (1.x) | changed: NTA s. 30, s. 58 Fourth Schedule, s. 162 (1) (t); CRA and minimum tax gone | `Y2026.Pit` |
| 4400 Stamp duty on conveyances | changed: NTA s. 130, Ninth Schedule item 15 (1.5 %, exempt to N10 m) | `Y2026.Other` |
| 5111 VAT, 1100 dividend WHT | same: NTA s. 147; s. 198 (b) |
| 1200 CIT |'s family + the Withholding Regulations 2024 charges (NTA s. 198 (b), B) | `Y2026.Other` |
-/

namespace NgGlobal.Y2026
open TaxKernel TaxKernel.Global


def interestBase26 : Family :=
  R4.finalWhtFamily .interest "Withholding tax on interest received by individuals (10 %, final)" 1000
    "FIRS public notice on withholding tax, 10 June 2015, section 3 item 1, read: interest, rents and dividends, individuals 10%. Nigeria Tax Act 2025, Gazette print copy, section 198(b), read: subsidiary regulations continue except inconsistent provisions. Current 2026 interest rate and final treatment: carried forward, 2026 unverified; Deduction of Tax at Source Regulations 2024 not read."

def interestWht26 : Family :=
  { interestBase26 with run := fun a g p =>
      interestBase26.run a { g with incomes := g.incomes ++
        (if g.household.interest > 0 then [{ kind := .interest, amount := g.household.interest }] else []) } p }

def interestCheck26 : CanonGlobal :=
  { id := "interest-check", household := { id := "interest-check" }, incomes := [{ kind := .interest, amount := 1000000 }] }
#guard ((interestWht26.run [] interestCheck26 []).map (·.due)) == [100000]
#guard ((interestWht26.run [] { interestCheck26 with incomes := [] } []).map (·.due)) == []

#guard ((interestWht26.run [] { interestCheck26 with incomes := [], household := { id := "interest-check", interest := 1000000 } } []).map (·.due)) == [100000]
#guard ((interestWht26.run [] { interestCheck26 with household := { id := "interest-check", interest := 2000000 } } []).map (·.due)) == [100000, 200000]

set_option linter.unusedVariables false in
def retainedPoliceCharge : Family :=
  { name := "6000 retained Police Trust Fund charge", covers := [.other],
    run := fun a g p =>
      ((NgGlobal.F3Company5.family25.run a { g with year := 2025 } p).filter fun ch => ch.tax == "Police Trust Fund levy (0.005 % of net profit)").map fun ch =>
        { ch with statute := "Nigeria Police Trust Fund (Amendment) Act2025 No5, Gazette No147 Vol113 published6August2026 ppA69-A70, read officialNASSscan: section2 substitutes twelve for six in PrincipalAct2019 section2(2); commencement/assent16July2025. Duration extension read; no six-year termination assumed on2026 key. Company rate0.005% and originalprofitbase: carried forward, 2026 unverified; PrincipalAct2019 section4 and later2026 enactments unread. NTA196(4),(6) concern NITDA/NASENI." } }

def policeCheck26 : CanonGlobal :=
  { id := "police-check", entity := .company, household := { id := "police-check" }, company := { profit := 1000000, turnover := 5000000 } }
#guard ((retainedPoliceCharge.run [] policeCheck26 []).map (·.due)) == [50]
#guard ((retainedPoliceCharge.run [] { policeCheck26 with company := {} } []).map (·.due)) == []

def familyYear (n : String) : FamilyYear :=
  match n with
  | "3000 Industrial Training Fund contribution (1 % of total annual payroll)" =>
    .same "ITF Act (1 % of payroll) neither repealed (NTA 2025 s. 195) nor amended (s. 196); other 2025-26 acts not checked"
  | "2200 Employees' Compensation Fund (NSITF), employer contribution (1 % of monthly payroll)" =>
    .same "Employees' Compensation Act not in the NTA 2025 s. 195 / 196 lists; other 2025-26 acts not checked"
  | "2200 National Health Insurance Authority contribution (employer)" =>
    .same "NHIA FAQ (nhia.gov.ng/faq, fetched 2026-11-22): employer 10 % of basic salary / 3.25 % consolidated, as in 2025; NHIA Act 2022 not in the NTA 2025 s. 195 / 196 lists (research entry 10)"
  | "5111 Value Added Tax" =>
    .same "Nigeria Tax Act 2025 s. 147: VAT 'at the rate of 7.5%' on all taxable supplies from 2026-01-01 (VAT Act Cap. V1 repealed, s. 195 (j)); the 2025 family applies the standard rate only, as before (read s. 147 in the gazette print)"
  | "1100 Withholding tax on dividends received by individuals (10 %, final)" =>
    .replace [NgGlobal.divWht, interestWht26]
  | "1200 Companies income tax" => .replace [Other.corporate]
  | "4400 Stamp duty on conveyances or transfers on sale of any property (75 kobo per N50 of the consideration, on the vendee)" => .replace [Other.stampConveyance]
  | "1200 Tertiary education tax (3 % of assessable profit)" => .repealed "TETFund Act ss. 1-3 (3) deleted by the Nigeria Tax Act 2025 s. 196 (5) from 2026-01-01; replaced by the development levy of 4 % of assessable profits (NTA s. 59 (1)), not modelled for 2026 (incomplete)"
  | "5123 customs import duties" =>
    .same "WTO IDB 2026 MFN applied rates equal to IDB 2025 on all 50 national lines of the 22 pack headings (C566) (research errata 2026-11-22, B; the 2025 tariff rules reused for 2026 events)"
  | "6000 Sector levies on company profit (NITDA, NASENI, Police Trust Fund) (F3)" => .replace [NgGlobal.F3Company5.family26, retainedPoliceCharge]
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => (Pit.k26.computeWith args c).toJson) Pit.evidence,
    families := familyYear,
    absent := [],
    notes := ["Police Trust Fund duration: Act5/2025 section2 extends PrincipalAct section2(2) from six to twelve years, commencement16July2025, officialNASSgazette read. Companyrate/base and subsequent2026 changes: carried forward, 2026 unverified", "Nigeria 2026: kernel 2.10.0 dated model; family statuses in NgGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => NgGlobal.F3Company5.notes26 g ++ [] ++ Corporate.unsupported g }

def model : GlobalModel := NgGlobal.model.forYear plan

#guard (NgGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end NgGlobal.Y2026

namespace NgGlobal
open TaxKernel TaxKernel.Global

/-- Nigeria with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end NgGlobal
