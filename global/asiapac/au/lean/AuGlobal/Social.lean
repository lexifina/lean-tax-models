import AuGlobal.Pit

/-!
# Australia 2025 (NSW): payroll tax (3000); no social security contributions
Payroll Tax Act 2007 (NSW), current version as captured by copy of 14 February 2025 and 13 October 2025
(legislation.nsw.gov.au `view/whole/html/inforce/current/act-2007-021`;
): s. 8 (amount per Schedules 1 and 2); Schedule 1 cl. 1: "R is ... (g) 5.45% on and from 1 July
2022" and the threshold amount "(f) for the financial year commencing on 1 July 2020 and subsequent financial years--
$1,200,000"; the same text in both captures, so 2024-25 and 2025-26 are alike: 5.45 % of taxable wages above $1.2 m a
year (deducted in full; non-group employer). Session 12 (year in force): no split.
Superannuation guarantee (11.5 % to 30 June 2025, 12 % from 1 July 2025) is paid to private funds: non-tax; Australia
levies no social security contributions.
-/

namespace AuGlobal.Social
open TaxKernel TaxKernel.Global

def nswPayroll : Family :=
  { name := "3000 payroll taxes", covers := [.payroll],
    run := fun _ g _ => if g.entity != .company then [] else
      [charge .payroll "Payroll tax (NSW, 5.45 %)" g.company.payroll (fun b => pos (b - 1200000)) (fun b => divR .down (545 * b) BP) (level := .state) (bearer := .entity) (statute := "Payroll Tax Act 2007 (NSW) s. 8, Sch. 1 cl. 1 (R 5.45 % from 1 July 2022; threshold $1,200,000 from 2020-21)")] }

/-- VictoriaPayrollTaxAct2007 authorised038/039, sections3A/8/10/17,
Part4 and Schedule1clauses1-5. Financial year1July2024..30June2025,
matching the Australian2025income-year key. Official dated primary text:
https://content.legislation.vic.gov.au/sites/default/files/2024-12/07-26aa039-authorised.pdf
Non-group employer liable throughout the year. TW is Victorian wages after
final statutory exemptions; IW is interstate taxable wages. Regional share
uses qualifying regional employees under3A, supplied as an annual fact.
The900000deduction phases out at45% above3000000Australian wages.
Both surcharges use0.5% above10million plus0.5% above100million,
apportioned by TW/(TW+IW). WholeAUD down-rounding only at final charge. -/
def vic2025 (g : CanonGlobal) : List Charge :=
  let exempt := pos ((g.raw.getObjValAs? Int "auVicExemptWages").toOption.getD 0)
  let tw := pos (g.company.payroll - exempt)
  let iw := pos ((g.raw.getObjValAs? Int "auVicInterstateWages").toOption.getD 0)
  let total := tw + iw
  let share := (g.raw.getObjValAs? Int "auVicRegionalWageShareBp").toOption.getD 0
  let rate := if share >= 8500 && share <= 10000 then 12125 else 48500
  let denominator := 20 * max 1 total
  let ndNumerator := pos (tw * (18000000 - 9 * pos (total - 3000000)))
  let taxableNumerator := pos (tw * denominator - ndNumerator)
  let core := if total <= 900000 then 0
    else divR .down (taxableNumerator * rate) (denominator * 1000000)
  let base := if total <= 900000 then 0 else divR .down taxableNumerator denominator
  let extra := divR .down (tw * (pos (total - 10000000) + pos (total - 100000000))) (200 * max 1 total)
  [charge .payroll "Payroll tax (Victoria)" tw (fun _ => base) (fun _ => core)
     (level := .state) (bearer := .entity)
     (statute := "PayrollTaxAct2007(Vic)3A/8;Sch1clauses1-5:FY2024-25,4.85%/1.2125%,900000deduction phased45%above3000000,interstateapportionment"),
   charge .payroll "Mental health and wellbeing surcharge (Victoria)" tw id (fun _ => extra)
     (level := .state) (bearer := .entity)
     (statute := "PayrollTaxAct2007(Vic)Sch1clauses1A/5:S,0.5%above10million plus0.5%above100million Australianwages,Victorianapportionment"),
   charge .payroll "COVID-19 debt temporary payroll surcharge (Victoria)" tw id (fun _ => extra)
     (level := .state) (bearer := .entity)
     (statute := "PayrollTaxAct2007(Vic)Sch1clause1B:T equalsS for financialyears commencing1July2023..before1July2033")]

def fam0 : Family :=
  { nswPayroll with run := fun args g prev =>
    if g.year == 2025 && g.entity == .company &&
        (g.raw.getObjValAs? Bool "auPayrollVictoria").toOption.getD false then vic2025 g
    else nswPayroll.run args g prev }

def families : List Family := [fam0]

def absent : List Absent :=
  [{ oecd := .sscEmployer, why := "Australia levies no social security contributions; the superannuation guarantee goes to private funds (non-tax)" }]

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if g.year == 2025 && g.entity == .company &&
      (g.raw.getObjValAs? Bool "auPayrollVictoria").toOption.getD false then
    ["Victoria payroll covers financialyear2024-25, non-group employer liable all365days. company.payroll is Victorian wages including super/fringe benefits; auVicExemptWages is the final legally exempt portion (Part4/Sch2, e.g.qualifyingcharitablework, definedhealthprovider, training orparentalleave). auVicInterstateWages is interstate taxablewages; no interstate tax itself is added. auVicRegionalWageShareBp is the annual qualifyingregionalemployee share, threshold85% under3A(2)(b)/(3). Grouping, changesofstatus, monthlyprovisionalpayments, disputedexemptions and partialyears remainunrepresented. FinalwholeAUD down-rounding is an interfaceapproximation."]
  else []

#guard (fam0.run [] { id := "t", entity := .company, household := { id := "t" }, company := { payroll := 2200000 } } []).map (·.due) == [54500]

end AuGlobal.Social
