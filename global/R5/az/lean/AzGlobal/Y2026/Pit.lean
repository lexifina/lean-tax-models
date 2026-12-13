import AzTax.Basic
import TaxKernel.Keys
import TaxKernel.WellFormed

/-! # Azerbaijan 2026: income tax on wages in the non-oil private sector (Tax Code art. 101.1-1 as replaced in 2025)

Law 297-VIIQD of 9 December 2025 replaces Tax Code art. 101.1-1 (azerbaijan-law `code/46948/madde-101.md` at
885cfb86c102; research `y2026/research/az.json` pit): for 2026 the monthly wage of an employee of a non-oil, non-state
employer is taxed "2500 manatadək | 3 faiz | 2500 manatdan 8000 manatadək | 75 manat + ... 10 faizi", and 625 manat +
14 % above 8 000 (2025: 0 % to 8 000, 14 % above). 2027 (5 %) and 2028+ (7 %) on the first 2 500 are out of the 2026
model. Table 1 (state and oil-gas sector, art. 101.1) and the other rates are not touched by the law. The employee social,
unemployment and medical insurance premiums were not re-read for 2026: the 2025 rates are kept and flagged. Builder 3.

Tax Code art. 102.5 (held official e-qanun copy `owners/AZ/sources/mecelle_2000_46948_madde-102.md`, SHA256
`802e6fe74a7ef3edcdd7c340b8bb6a20fa3efcea3760c95ea216281541adbb26`, azerbaijan-law HEAD `7a8578b47e18d746c527dde9ec5aa7374ef40bc4`,
in force in 2026; amount set at 50 manat by Law 509-IVQD of 21.12.2012):
"102.5. Qohumluq dərəcəsindən asılı olmayaraq himayəsində azı üç nəfər, o cümlədən gündüz təhsil alan 23 yaşınadək
şagirdlər və tələbələr olan ər və ya arvaddan birinin vergi tutulmalı olan aylıq gəliri 50 manat məbləğində azaldılır."
"Bu qayda uşaqların 18 yaşa, tələbələrin və şagirdlərin 23 yaşa çatdığı ilin sonunadək, habelə uşaqların və
himayədəkilərin öldüyü hallarda ölüm ilinin sonunadək saxlanılır."
Under art. 102.7, art. 102.5 is not capped with 102.1-1..102.4 and stacks with the art. 102.1.6 main-workplace exemption.
Under art. 102.8, it applies to employment income at the main workplace. -/

namespace AzGlobal.Y2026.Pit
open TaxKernel

/-- art. 101.1-1.1 (2026): 3 % to 2 500, 10 % to 8 000, 14 % above. -/
def table2 : Schedule := Schedule.ofList [(0, 300), (2500, 1000), (8000, 1400)]

-- provenance: property (well-formedness of the parameter record)
theorem table2_valid : TaxKernel.Schedule.wf table2 = true := by decide
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard table2.ticks 2500 = 75 * BP
#guard table2.ticks 8000 = 625 * BP

def monthTax (pub : Bool) (m : Int) : Int :=
  if pub then AzTax.r AzTax.table1 (m - AzTax.smallExempt m) else AzTax.r table2 (m - AzTax.smallExempt m)

/- 1 000 manat a month, private sector: 2026 24 after the 200 main-workplace exemption; 2025 0. 10 000 a month: 2026 625 + 280 = 905; 2025 280. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard monthTax false 1000 = 24 ∧ AzTax.monthTax false 1000 = 0
#guard monthTax false 10000 = 905 ∧ AzTax.monthTax false 10000 = 280
#guard monthTax false 8000 = 625 ∧ AzTax.monthTax false 8000 = 0
/- The state sector is unchanged. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard monthTax true 2501 = AzTax.monthTax true 2501

/-- Tax Code art. 102.5 (2026): monthly taxable employment income reduction of 50 AZN (600 AZN/year)
for one spouse ("ər və ya arvaddan birinin") supporting at least three qualifying dependants
(children through the year they turn 18, and full-time pupils/students through the year they turn 23). -/
def dependantDeductionMonth : Int := 50
def dependantDeductionYear : Int := 12 * dependantDeductionMonth

def isStudentChildJson (j : Lean.Json) : Bool :=
  match j.getObjVal? TaxKernel.K.«fullTimeStudent».name with
  | .ok (.bool true) => true
  | _ => match j.getObjVal? TaxKernel.K.«student».name with
    | .ok (.bool true) => true
    | _ => match j.getObjVal? TaxKernel.K.«inEducation».name with
      | .ok (.bool true) => true
      | _ => false

def childQualifies26 (ch : Child) (j? : Option Lean.Json) : Bool :=
  ch.age ≤ 18 || (ch.age ≤ 23 && (j?.map isStudentChildJson |>.getD false))

def qualifyingDependants26 (c : HouseholdLine) : Nat :=
  let rawChildren : Array Lean.Json :=
    match c.raw.getObjVal? TaxKernel.K.«children».name with
    | .ok (.arr arr) => arr
    | _ => #[]
  let rec go (i : Nat) (acc : Nat) : List Child → Nat
    | [] => acc
    | ch :: rest =>
      let acc' := if childQualifies26 ch rawChildren[i]? then acc + 1 else acc
      go (i + 1) acc' rest
  go 0 0 c.children

def dependantDeductionEligible26 (c : HouseholdLine) : Bool :=
  c.married && qualifyingDependants26 c ≥ 3

/-- Annual wage tax for 2026 applying Tax Code art. 102.1.6 (2 400 AZN/yr when annual wage ≤ 30 000 AZN)
and an optional art. 102.5 dependant deduction (`depDed`, 600 AZN/yr for one qualifying spouse)
before applying the art. 101.1 (public) or art. 101.1-1 (2026 private non-oil) schedule. -/
def annualWageTax26 (pub : Bool) (depDed : Int) (w : Int) : Int :=
  let w := pos w
  let base0 := if w ≤ 30000 then pos (w - 2400) else w
  let base := pos (base0 - pos depDed)
  divR .halfUp (AzTax.annualTicks (if pub then AzTax.table1 else table2) base) BP

/-- Law 725-IQ art. 15-10.1.2-1 (Law 297-VIIQD, from 1.1.2026): non-oil private sector medical 2 % to 2 500 manat a month,
0,5 % above (builder 6, reviewer M2 az 2; the state and oil-gas sector keeps 15-10.1.2). -/
def medical26 : Schedule := Schedule.ofList [(0, 200), (2500, 50)]

-- provenance: property (well-formedness of the parameter record)
theorem medical26_valid : TaxKernel.Schedule.wf medical26 = true := by decide
def monthSoc26 (pub : Bool) (m : Int) : Int :=
  (if pub then AzTax.r AzTax.socPublic m else AzTax.r AzTax.socPrivate m) + AzTax.r AzTax.unemp m + AzTax.r (if pub then AzTax.medical else medical26) m
/-- Held official Tax Code art.124.1 (24 August 2026 edition, read 26 November):
10% applies to an individual's private dwelling let to a natural person, excluding
hotels and accommodation in hotel-type premises. The household declares
rentTenant="individual" and rentPropertyKind="privateDwelling" for this scope.
Other or missing facts retain the 2025 14% calculation with an explicit qualification. -/
def privateDwellingRent26 (c : HouseholdLine) : Bool :=
  (c.str? "rentTenant") == some "individual" && (c.str? "rentPropertyKind") == some "privateDwelling"

def rentRate26 (c : HouseholdLine) : Int :=
  if privateDwellingRent26 c then 1000 else AzTax.nonEntRate
-- 3 000 a month, non-oil private: medical 2026 50 + 2.5 = 52.5 -> 53 (2025 60); public sector unchanged
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard monthSoc26 false 3000 + 7 = AzTax.monthSoc false 3000
#guard monthSoc26 false 2500 = AzTax.monthSoc false 2500
#guard monthSoc26 true 9000 = AzTax.monthSoc true 9000

def out26 (c : HouseholdLine) : Out :=
  let pub := (c.str? "sector") == some "public"
  let depEligible := dependantDeductionEligible26 c
  let rows := c.adults.map fun a =>
    let wageTax := annualWageTax26 pub 0 a.wages
    let wageTaxWithDep := annualWageTax26 pub dependantDeductionYear a.wages
    let depSave := pos (wageTax - wageTaxWithDep)
    let soc := AzTax.annualEmployeeSocial pub (if pub then AzTax.medical else medical26) a.wages
    (wageTax + AzTax.pct AzTax.entRate (pos a.selfEmployment), soc, depSave)
  -- Art. 102.5 grants the 50 AZN/month reduction to one spouse ("ər və ya arvaddan birinin");
  -- apply it once to the spouse whose employment income yields the largest tax reduction.
  let depSaving :=
    if depEligible then
      rows.foldl (fun acc r => max acc r.2.2) 0
    else
      0
  let earnTax := sumInts (rows.map (·.1)) - depSaving
  let soc := sumInts (rows.map (·.2.1))
  let divTax := AzTax.pct AzTax.divRate (pos c.dividends)
  let intTax := AzTax.pct AzTax.intRate (pos (c.interest - AzTax.depositExemptYear))
  let rentTax := AzTax.pct (rentRate26 c) (pos c.rentalIncome)
  let cgTax := AzTax.pct AzTax.nonEntRate (pos c.capitalGains)
  Out.make c "AZ" "AZN" (earnTax + divTax + intTax + rentTax + cgTax) (employeeSocial := soc)
    (detail := [Out.d "earningsTax" earnTax, Out.d "dependantDeductionTaxSaving" depSaving,
      Out.d "employeePremiums" soc, Out.d "dividendTax" divTax,
      Out.d "interestTax" intTax, Out.d "rentTax" rentTax, Out.d "capitalGainsTax" cgTax,
      Out.dStr "sector" (if pub then "public (state or oil-gas): TC 101.1 table 1, 250-IQ 14.3.2" else "private non-oil (default): TC 101.1-1 table 2 as replaced by Law 297-VIIQD (2026: 3/10/14 %), 250-IQ 14.4")])
    (unsupported := ["wages assumed paid evenly over 12 months at one main workplace (the tables are monthly; 101.1-2 taxes each workplace separately)",
       "self-employed: 20 % on the given profit (101.3); exemptions 102.1.30 and the social premium on entrepreneurs (250-IQ 14.5.1, a share of the minimum wage, not read) not modelled",
       "interest assumed manat deposits at one bank (102.1.22-3: 2 400 a year exempt); 18-month deposits (102.1.22-4) not modelled",
       "capital gains taxed as non-entrepreneurial income at 14 % (101.2); 102.1.27 (50 % of gains on shares held 3+ years) not modelled",
       "pensions assumed state pensions: exempt (102.1.4)",
       "art. 102.5 dependant deduction (50 AZN/month for one spouse with >=3 dependants): models children age <=18 and children age 19-23 flagged fullTimeStudent/student/inEducation; non-child adult dependants, art. 102.6 state-care exclusions, and mid-year birth/exit proration not modelled",
       "2026: employee social (250-IQ 14.4 employee column, unchanged) and unemployment premiums at the 2025 rates; medical 2 % to 2 500 a month in the non-oil private sector (725-IQ 15-10.1.2-1); held official art.124.1 rent10% only with household rentTenant=individual and rentPropertyKind=privateDwelling (natural-person landlord and tenant, excluding hotel/hotel-type accommodation); other or missing facts use14% carried forward, 2026 unverified for scope/market valuation; 297-VIIQD commencement retained from existing2026 key, primary commencement instrument unread"])

def k26 : Country :=
  { AzTax.country with
    name := "Azerbaijan 2026 (income tax + employee premiums)", year := "2026", compute := out26
    computeWith := fun _ c => out26 c }

def evidence : String :=
  "Builder 6 (reviewer M2 az 0, 2): employee medical 2 % band to 2 500 a month in the non-oil private sector (Law 725-IQ art. 15-10.1.2-1) and residential letting to individuals 10 % (art. 124.1), both from Law 297-VIIQD (A). Tax Code art. 101.1-1 as replaced by Law 297-VIIQD (9.12.2025), azerbaijan-law code/46948/madde-101.md @ 885cfb86c102: 2026 private non-oil wages 3 % to AZN 2 500 a month, 75 + 10 % to 8 000, 625 + 14 % above; art. 102.5 dependant deduction (50 AZN/month for one spouse with >=3 qualifying dependants, held official madde-102.md); employee premiums (social, unemployment, medical) not re-read for 2026 (2025 rates kept)"

/- 12 000 a year in the private sector: 2026 tax 12 x 24 = 288 after the main-workplace exemption (2025: 0); premiums unchanged 12 x 111. -/
def h1 : HouseholdLine := { id := "z", adults := [{ wages := 12000 }] }
/- builder 6: 36 000 a year (3 000 a month): premiums 12 x 7.5 lower in 2026 (annual whole-AZN output); rent 10 000: 1 000 in 2026, 1 400 in 2025 -/
def h2 : HouseholdLine := { id := "z", adults := [{ wages := 36000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] h2).employeeSocial + 90 = (AzTax.country.computeWith [] h2).employeeSocial
def h3 : HouseholdLine :=
  { id := "z"
    adults := [{ wages := 0 }]
    rentalIncome := 10000
    raw := Lean.Json.mkObj [("rentTenant", Lean.Json.str "individual"), ("rentPropertyKind", Lean.Json.str "privateDwelling")] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] h3).incomeTax = 1000 ∧ (AzTax.country.computeWith [] h3).incomeTax = 1400
#guard (k26.computeWith [] h1).incomeTax = 288 ∧ (AzTax.country.computeWith [] h1).incomeTax = 0
#guard (k26.computeWith [] h1).employeeSocial = 12 * 111

/- Art. 102.5 checks (2026): married with >=3 qualifying dependants reduces one spouse's taxable employment income by 600 AZN/year. -/
def hDepPriv2 : HouseholdLine :=
  { id := "d2", year := 2026, married := true, adults := [{ wages := 30000 }, { wages := 0 }],
    children := [{ age := 5 }, { age := 8 }] }
def hDepPriv3 : HouseholdLine :=
  { id := "d3", year := 2026, married := true, adults := [{ wages := 30000 }, { wages := 0 }],
    children := [{ age := 5 }, { age := 8 }, { age := 12 }] }
def hDepPub3 : HouseholdLine :=
  { id := "d3p", year := 2026, married := true, adults := [{ wages := 30000 }, { wages := 0 }],
    children := [{ age := 5 }, { age := 8 }, { age := 12 }],
    raw := Lean.Json.mkObj [("sector", Lean.Json.str "public")] }
def hDepUnm3 : HouseholdLine :=
  { id := "d3u", year := 2026, married := false, adults := [{ wages := 30000 }],
    children := [{ age := 5 }, { age := 8 }, { age := 12 }] }
def hDepAge18 : HouseholdLine :=
  { id := "d18", year := 2026, married := true, adults := [{ wages := 30000 }, { wages := 0 }],
    children := [{ age := 5 }, { age := 8 }, { age := 18 }] }
def hDepAge19 : HouseholdLine :=
  { id := "d19", year := 2026, married := true, adults := [{ wages := 30000 }, { wages := 0 }],
    children := [{ age := 5 }, { age := 8 }, { age := 19 }] }
def hDepDualA : HouseholdLine :=
  { id := "dda", year := 2026, married := true, adults := [{ wages := 40000 }, { wages := 20000 }],
    children := [{ age := 5 }, { age := 8 }, { age := 12 }] }
def hDepDualB : HouseholdLine :=
  { id := "ddb", year := 2026, married := true, adults := [{ wages := 20000 }, { wages := 40000 }],
    children := [{ age := 5 }, { age := 8 }, { age := 12 }] }
def hDepSeOnly : HouseholdLine :=
  { id := "dse", year := 2026, married := true, adults := [{ wages := 0, selfEmployment := 30000 }, { wages := 0 }],
    children := [{ age := 5 }, { age := 8 }, { age := 12 }] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] hDepPriv2).incomeTax = 828
#guard (k26.computeWith [] hDepPriv3).incomeTax = 810
#guard (k26.computeWith [] hDepPub3).incomeTax = 3780
#guard (k26.computeWith [] hDepUnm3).incomeTax = 828
#guard (k26.computeWith [] hDepAge18).incomeTax = 810
#guard (k26.computeWith [] hDepAge19).incomeTax = 828
#guard (k26.computeWith [] hDepDualA).incomeTax = (k26.computeWith [] hDepDualB).incomeTax
-- 40 000 (1 900 -> 1 840 after 600 at 10%) + 20 000 (17 600 * 3% = 528) = 2 368
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] hDepDualA).incomeTax = 2368
-- Art. 102.8: applies only to wages, not self-employment income (20% * 30 000 = 6 000)
#guard (k26.computeWith [] hDepSeOnly).incomeTax = 6000

end AzGlobal.Y2026.Pit

-- B6 statute tests: begin (manat, 2026 annual wages of the private non-oil sector; expected values by arithmetic from the anchored values (AzGlobal/Anchors.lean) and the quoted Tax Code articles; not the model's output)
/- Tax Code art. 101.1-1 (2026, private non-oil): 3 % to 2 500 a month, 10 % to 8 000, 14 % above (annual: 30 000 / 96 000);
   art. 102.1.6: 2 400 a year off when the annual wage is at most 30 000; art. 102.5: 50 a month (600 a year) off for one
   spouse supporting at least three dependants.
   30 000: 3 % x 27 600 = 828; with the dependant deduction: 3 % x 27 000 = 810
   120 000: 900 + 6 600 + 14 % x 24 000 = 10 860; with the deduction: 900 + 6 600 + 14 % x 23 400 = 10 776 -/
-- provenance: statute (Tax Code art. 102.5 50 AZN a month, via anchor anchor_AzGlobal_Y2026_Pit_dependantDeductionMonth; art. 101.1-1, 102.1.6, via anchor anchor_AzGlobal_Y2026_Pit_annualWageTax26)
#guard AzGlobal.Y2026.Pit.annualWageTax26 false AzGlobal.Y2026.Pit.dependantDeductionYear 30000 == 810
#guard AzGlobal.Y2026.Pit.annualWageTax26 false 0 30000 == 828
#guard AzGlobal.Y2026.Pit.annualWageTax26 false AzGlobal.Y2026.Pit.dependantDeductionYear 120000 == 10776
#guard AzGlobal.Y2026.Pit.annualWageTax26 false 0 120000 == 10860
#guard AzGlobal.Y2026.Pit.annualWageTax26 false 0 30001 == 900
-- B6 statute tests: end

-- O3b literal pins: begin (hand arithmetic from the statute; not model output)
-- provenance: statute (250-IQ art. 14.3.2 "3 faizi" to 200 manat/month, 10 % above; 765-VQ art. 9.0.2 "işçinin əməkhaqqının 0,5 faizi"; 725-IQ art. 15-10.1.2 2 % to 2500/month, 0,5 % above; 2026)
-- w = 123412/yr: social 0.03*2400 + 0.10*121012 = 12173.2; unemployment 617.06; medical 0.02*30000 + 0.005*93412 = 1067.06; sum 13857.32 -> 13857
#guard AzTax.annualEmployeeSocial false AzGlobal.Y2026.Pit.medical26 123412 == 13857
-- provenance: statute (250-IQ art. 14.3.2 public sector 3 % flat; 765-VQ 9.0.2 0,5 %; 725-IQ 15-10.1.2 2 % to 8000/month, 0,5 % above, schedule as in AzTax.medical)
-- w = 123412: 3702.36 + 617.06 + (0.02*96000 + 0.005*27412 = 2057.06) = 6376.48 -> 6376
#guard AzTax.annualEmployeeSocial true AzTax.medical 123412 == 6376
-- provenance: statute (Tax Code art. 122.1 "5 faiz", 123.1 "10 faiz", 102.1.22-3 deposit interest exempt "200 manatadək" per month, 124.1 "14 faiz"; 2026)
-- 0.05*123457 = 6172.85 -> 6173; 0.10*(54321-2400) = 5192.1 -> 5192; 0.14*77777 = 10888.78 -> 10889; total 22254
#guard (AzGlobal.Y2026.Pit.k26.computeWith [] { id := "o3bcap", year := 2026, adults := [{ wages := 0 }], dividends := 123457, interest := 54321, rentalIncome := 77777 }).incomeTax = 22254
-- provenance: statute (Tax Code art. 102.1.6 "illik gəliri 30000 manatadək olduqda, 2400 manat"; 2026)
-- 0.03*(29917-2400) = 825.51 -> 826 (with 2401: 825.48 -> 825)
#guard AzGlobal.Y2026.Pit.annualWageTax26 false 0 29917 == 826
-- O3b literal pins: end
