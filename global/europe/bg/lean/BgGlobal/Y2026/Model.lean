import BgGlobal.Model
import BgGlobal.Y2026.Consumption
import BgGlobal.Y2026.PitLine
import BgGlobal.Y2026.Social

/-!
# Bulgaria: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| currency | EUR from 2026 (2025 key BGN) | model currency := EUR |
| ДДС | unchanged | Y2026/Consumption.lean |
| excise | EUR amounts (B); cigarettes changed | Y2026/Consumption.lean |
| CIT | unchanged | |
| PIT | C: research has no EUR amounts | |
| others | unknown | |
-/

namespace BgGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "4300 Данък при придобиване по дарение" => .same "ЗМДТ чл. 44–49; чл. 46(1) в евро след въвеждането му (ДВ 70/2024); ставката на общината е вход за 2026 г."
  | "1200 Корпоративен данък" =>
    .same "ЗКПО чл. 20: 10 % (TEDB CIT situation 2026, secondary B); a rate, no BGN amount: the same in EUR"
  | "5111 Данък върху добавената стойност" => .replace BgGlobal.Y2026.Consumption.families
  | "2200/3000 employer contributions" => .replace BgGlobal.Y2026.Social.families
  | "1100 Данък върху капиталовите печалби" =>
    .same "ЗДДФЛ чл. 33 (10 %) untouched by the 2026 budget laws; ДВ 113/2025 § 9 (from 1.1.2026) extends the § 1 т. 11 а) ДР exemption to SME growth markets (exemption not applied, as in 2025) (B)"
  | "1200 Данък при източника (технически услуги) (8)" =>
    .same "The texts of all 87 laws listed from 15.12.2025 to 2.11.2026 were screened: no other law amends ЗКПО (the § 10 header of ДВ 113/2025 lists 2025 amendments 26 and 97 only). чл. 200 rates are not touched."
  | "1200 withholding on payments abroad (6)" =>
    .same "ЗКПО чл. 194-195, 200 (dividends 5 %, interest and royalties 10 %): the 87 laws of 15.12.2025-2.11.2026 screened, ЗКПО touched only by ДВ 113/2025 § 10 (growth-market exemption, чл. 195 (6); not applied, market not an input) and ДВ 55/2026 (a minister name) (A)"
  | "4100 Данък върху недвижимите имоти (local rate input, framework pass)" =>
    .same "TEDB tax 1761: Sofia 1.875 per mille of the tax value on 1.1.2025 and on 1.1.2026; PwC 2.8.2026: municipal rates 0.01-0.45 %."
  | "4400 Данък при придобиване на имущество (София) (F1)" => .same "Sofia 3,0 % unchanged: TEDB tax 739 identical on 1.1.2026"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "2026 in EUR (euro from 1.1.2026, 1,95583): ЗДДФЛ чл. 22в / ЗДБРБ 2026 (ДВ 69/2026, act 167157) ПЗР § 3 child relief 3 067,75 / 6 135,50 / 9 203,25 EUR; чл. 61 child allowance (limits 388,58/439,71 EUR to 31.7.2026, 415/466 EUR from 1.8.2026; amounts 25,57 / 56,25 / 84,37 / 89,48 EUR) and school grants 153,39 EUR; ЗБДОО 2026 (ДВ 68/2026, act 167156) чл. 9 max insurable 2 111,64 EUR to 31.7.2026, 2 300 EUR from 1.8.2026; self-insured minimum 550,66 then 620,20 EUR; minimum wage 620,20 EUR",
    families := familyYear,
    absent := [{ oecd := .other, why := "TEDB lists the same other direct and other indirect taxes on 2026-07-01 as on 2025-07-01 (none added or removed; taxIds 58, 739, 1761, 4503, 743), so the 2025 heading-6000 reading (and its grade) ..." }, { oecd := .wealth, why := "\"There are no net wealth/worth taxes in Bulgaria\" (PwC 2.8.2026)." }],
    notes := ["Bulgaria 2026: kernel 2.10.0 dated model; family statuses in BgGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => BgGlobal.Wealth.unsupported args g ++ BgGlobal.F1Property9.notes26 g ++ BgGlobal.Y2026.Consumption.unsupported args g ++ BgGlobal.Corporate.unsupported args g ++ BgGlobal.Y2026.Social.unsupported args g ++ (BgGlobal.Capital.unsupported args g).map (fun s => if s.startsWith "1100 gains on shares traded" then "1100 gains on shares traded on EU/EEA regulated markets and, from 1. 1. 2026, SME growth markets are exempt (ЗДДФЛ § 1 т. 11 а) ДР, ДВ 113/2025 § 9; not applied)" else s) }

def model : GlobalModel := { BgGlobal.model.forYear plan with currency := "EUR" }

-- 2026: no dated EUR vehicle tariff bounds or local ordinance held; no 2025 BGN rate is carried over.
#guard (BgGlobal.model.families.filter plan.isUnknown).map (·.name) == [BgGlobal.Other.carName]
#guard model.year == "2026"

end BgGlobal.Y2026

namespace BgGlobal
open TaxKernel TaxKernel.Global

/-- Bulgaria with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end BgGlobal
