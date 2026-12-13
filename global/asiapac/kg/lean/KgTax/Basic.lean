import TaxKernel.World
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Kyrgyzstan: income tax (Tax Code of 18 January 2022 No. 3) and the employee's state social insurance contribution,
tax year 2025 (access B)

Statutes read (files in `kg/law/`): the official editions of the Tax Code from cbd.minjust.gov.kg (`GetEdition`) in
force during 2025: edition of 12.02.2025 (Law No. 37) and of 29.10.2025 (Laws 37, 137, 185, 243); the articles used
have the same words in both (and in Global law's current text `kyrgyzstan/national/acts/nalogovyy-kodeks-...`):
* art. 197(1): "Ставка подоходного налога устанавливается в размере 10 процентов".
* art. 187(1): base = annual gross income less exempt income and deductions; art. 187(2): if the monthly salary does
  not exceed the district average monthly wage (published by the National Statistical Committee), the base is that
  average wage (not for state-funded employers and the other art. 187(4) cases).
* art. 194: standard deductions: personal "6,5 расчетного показателя за каждый месяц", dependants "одного расчетного
  показателя на каждого иждивенца за каждый месяц", and the state social insurance contributions.
* art. 191: dividends of a resident citizen from a resident company (191 part 6 item 4), bank-deposit and account
  interest (part 7 item 1) and statutory pensions (part 3) are not taxed.
* Law No. 136 of 23.07.2024 art. 7 (Global law `kyrgyzstan/national/acts/zakon/2024/07-23-n136`, in force 1 August
  2024 by its art. 10(1)(2)), restating art. 2-2 of the Law on social insurance tariffs: employees "в размере 10
  процентов" (Pension Fund 8 % + State accumulative pension fund 2 %); working pensioners 8 %.
* 2026 Tariffs Law art. 2-2(2)(b), Law 243 art. 11(1), effective 1 January 2026 by art. 17:
  "для работников-пенсионеров товариществ собственников жилья ... в размере 2 процентов".
  Both year keys use stated pensioner status, not age. Official tax-authority text, versions and hashes:
  `owners/KG/sources/cycle2_sources.json`; full conditions in `owners/KG/FIXES.md`.
расчетный показатель (RP): 100 KGS, applied by default (Law No. 6 of 24.01.2004 ст. 1; unchanged to 2025/2026;
Cabinet of Ministers KR official page gov.kg, retrieved 2026-11-26, SHA256
48b206d664b61033a695b147aabcc110621454f3a87773f93e77c5cac4e4dedd:
"в 1-кратном размере расчетного показателя (100 сомов)"; Tax Code art. 194(1)-(2) applied.
Art. 187(2) district average monthly wage (National Statistical Committee; www.stat.kg did not answer): not reached.
An input field `"rp"` (som) overrides the 100 KGS default; `"avgMonthlyWage"` (som) enables the minimum base.
-/

namespace KgTax
open TaxKernel

def pct (bp x : Int) : Int := divR .halfUp (x * bp) 10000

def rate : Int := 1000             -- art. 197(1)
def sched : Schedule := Schedule.flat rate

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide
def socRate : Int := 1000          -- tariff law art. 2-2(2)(a) as restated by Law 136
def socPensionerRate : Int := 800  -- art. 2-2(2)(b)
/-- Personal deduction in tenths of an RP a month (art. 194(1): 6.5). -/
def personalTenths : Int := 65

/-- Tariffs Law art. 2-2(2)(a)-(b): pensioner status is a fact, not an age proxy.
The homeowners-association pensioner tariff starts in 2026 (Law 243 art. 11(1), art. 17).
Both flags are stated on the adult; missing flags mean the ordinary employee category. -/
def employeeRate (c : HouseholdLine) (i : Nat) : Int :=
  let adult := (TaxKernel.K.«adults».arr c.raw)[i]?.getD Lean.Json.null
  if TaxKernel.K.«statePensioner».bool adult then
    if c.year ≥ 2026 && TaxKernel.K.«homeownersAssociationEmployee».bool adult then 200 else socPensionerRate
  else socRate

/-- Adult indices whose positive under-16 wages lack the art. 11(3) hiring qualification.
This records an uncomputed class; it is not an additional input or a zero-rate exemption. -/
def uncomputedEmployeeAdults (c : HouseholdLine) : List Nat :=
  (c.adults.zipIdx.filter fun (a, i) => a.age < 16 && a.wages > 0 &&
    !(boolField ((TaxKernel.K.«adults».arr c.raw)[i]?.getD Lean.Json.null) "employmentUnderLabourCode")).map (·.2)

def out (c : HouseholdLine) : Out :=
  let uncomputed := uncomputedEmployeeAdults c
  let rp? := some (c.int? "rp" |>.getD 100)  -- расчетный показатель: 100 KGS (Law No. 6 of 24.01.2004 ст. 1; unchanged; Cabinet KR gov.kg 2022: "в 1-кратном размере расчетного показателя (100 сомов)", SHA256 48b206d664b61033a695b147aabcc110621454f3a87773f93e77c5cac4e4dedd)
  let avg? := c.int? "avgMonthlyWage"
  -- Law No. 8 of 24 Jan 2004 art. 13(4) (inserted by Law No. 243 of 29 Oct 2025 art. 11(9)(б), in force 1 Jan 2026 by art. 17):
  -- monthly SSC base capped at 20x prior-year republic average monthly wage (240x annual).
  -- Official 2026 STI schedule (KG_STI_annual_base_2026_adj21.pdf): "Кыргызская Республика: 36 047" KGS/month (240 * 36047 = 8,651,280 KGS/yr).
  let repAvg? : Option Int := match c.int? "kgRepublicAvgMonthlyWage" with
    | some r => some r
    | none => if c.year ≥ 2026 then some 36047 else none
  let personalDed : Int := match rp? with
    | some rp => divR .halfUp (12 * personalTenths * rp) 10
    | none => 0
  let depDed : Int := match rp? with
    | some rp => 12 * (c.childrenUnder 18 : Int) * rp
    | none => 0
  let prep := (c.adults.zip (List.range c.adults.length)).map fun (a, i) =>
    let w := pos a.wages
    -- Art. 191(2)(4), effective 2024-01-01 by Law 78 art. 18(1)(7): employment income before age 16.
    -- Art. 187(4)(4): homeowners-association wages are outside the district minimum-base rule.
    -- Both provisions remain in the 2026 text. Official sources and year review: owners/KG/FIXES.md.
    let adult := (TaxKernel.K.«adults».arr c.raw)[i]?.getD Lean.Json.null
    let exemptWages := a.age < 16
    let wBase := if exemptWages then 0 else if TaxKernel.K.«homeownersAssociationEmployee».bool adult then w else
      match avg? with
      | some avgW => if w > 0 then max w (12 * avgW) else 0
      | none => w
    -- Tariffs Law art. 11(3), unchanged in 2025/2026: lawful under-16 employment is exempt.
    -- If that hiring qualification is missing, this class is uncomputed and identified below.
    -- The ordinary employee tariff remains applicable from age 16.
    let socW := match repAvg? with
      | some r => if r > 0 then min w (240 * r) else w
      | none => w
    let soc := if exemptWages then 0 else pct (employeeRate c i) socW
    -- Art. 194(3) excludes contributions on income exempt from PIT from the deduction.
    let deductibleSoc := if exemptWages then 0 else soc
    -- 2 Dec 2026: Tax Code art. 187(2): where the month's wage does not exceed the average monthly wage, «налоговая база
    -- принимается равной среднемесячной заработной плате»: the base itself is the average wage, with no deduction.
    let floorApplies := match avg? with
      | some avgW => !exemptWages && !(TaxKernel.K.«homeownersAssociationEmployee».bool adult) && w > 0 && w ≤ 12 * avgW
      | none => false
    -- Tax Code (No. 3 of 18 Jan 2022) arts. 185(3), 414(1), 416(1)-(2), 416(4)(1), 417(2) (ed45757, 2026):
    -- patent tax in lieu of 10% PIT; 8,000,000 KGS 12-month cap (except trading); 15% reduction for 365-day non-trading patent.
    let patMo := TaxKernel.K.«kgPatentMonthlyTax».int adult
    let patTrading := TaxKernel.K.«kgPatentTrading».bool adult
    let patEligible := patMo > 0 && (pos a.selfEmployment ≤ 8000000 || patTrading)
    let seForPit := if patEligible then 0 else pos a.selfEmployment
    let patAnnual := if patEligible then
      let raw := 12 * patMo
      if TaxKernel.K.«kgPatentAnnualDiscount».bool adult && !patTrading then divR .halfUp (85 * raw) 100 else raw
    else 0
    let preDepBase := if floorApplies then 0 else pos (wBase + seForPit - deductibleSoc - personalDed)
    let grossEarn := w + pos a.selfEmployment
    (i, wBase, seForPit, deductibleSoc, soc, floorApplies, patAnnual, preDepBase, grossEarn)
  -- Tax Code of the Kyrgyz Republic (No. 3 of 18 Jan 2022) arts. 184(3), 193(1)-(2), 194(2) (ed36891 2025 & ed45757 2026):
  -- a dependant is a close relative without income supported by the taxpayer's income; each resident taxpayer has the right
  -- to 1 RP/month per dependant. Assign dependants to the supporting adult with the highest pre-dependent taxable base
  -- (tie-breaking by gross earnings, then index) rather than hardcoding adult 0.
  let depIdx : Nat := (prep.foldl (fun best r =>
    let (bi, bBase, bGross) := best
    let (i, _, _, _, _, _, _, preDepBase, grossEarn) := r
    if preDepBase > bBase || (preDepBase == bBase && grossEarn > bGross) then (i, preDepBase, grossEarn) else (bi, bBase, bGross)
  ) (0, (-1 : Int), (-1 : Int))).1
  let rows := prep.map fun (i, wBase, seForPit, deductibleSoc, soc, floorApplies, patAnnual, _, _) =>
    let ded := personalDed + if i == depIdx then depDed else 0
    let base := if floorApplies then wBase + seForPit else pos (wBase + seForPit - deductibleSoc - ded)
    (sched.tax Rule.unitHalfUp base + patAnnual, soc, base)
  let earnTax := sumInts (rows.map (·.1))
  let soc := sumInts (rows.map (·.2.1))
  let rentTax := pct rate (pos c.rentalIncome)
  let cgTax := pct rate (pos c.capitalGains)
  Out.make c "KG" "KGS" (earnTax + rentTax + cgTax) (employeeSocial := soc)
    (detail := [Out.d "taxableIncome" (sumInts (rows.map (·.2.2))), Out.d "earningsTax" earnTax,
      Out.d "socialContribution" soc, Out.d "rentTax" rentTax, Out.d "capitalGainsTax" cgTax,
      Out.dStr "note" "10 % (TC art. 197(1)); social contributions deducted (art. 194(3)); dividends, deposit interest, pensions exempt (art. 191)"] ++
      (if uncomputed.isEmpty then [] else
        [Out.dBool "employeeSocialIncomplete" true,
         ("employeeSocialComputedAdults", Lean.Json.arr
           ((c.adults.zipIdx.filter fun (a, i) => a.wages > 0 && !(uncomputed.contains i)).map
             fun (_, i) => Lean.Json.str s!"adult {i + 1}").toArray)]))
    (unsupported := (if !uncomputed.isEmpty then
        ["employee contributions on under-16 wages not computed: Tariffs Law art. 11(3) requires hiring under the Labour Code; adult employmentUnderLabourCode was not stated"] else []) ++
      (if avg?.isNone then ["art. 187(2) minimum base (district average monthly wage, National Statistical Committee) not applied: 2025 values not reached"] else []) ++
      ["dependants: children under 18 assigned to the supporting adult with the highest pre-dependent taxable base (TC arts. 184(3), 194(2))",
       "ordinary employee category unless adult statePensioner is true; pensioners at homeowners associations use the adult homeownersAssociationEmployee fact (2 % from 2026); disability and other special contribution categories not modelled",
       "self-employment and rent at 10 % on the given amounts; patent and other special regimes not modelled",
       "capital gains at 10 %; listed securities exempt (art. 191) not modelled"])

def country : Country := { code := "KG", name := "Kyrgyzstan (income tax + social contribution)", currency := "KGS", year := "2025", compute := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (out { id := "k", adults := [{ wages := 360000 }] }).incomeTax = 31620  -- rp=100 default: soc=36000, ded=7800, base=316200, tax=31620
#guard (out { id := "k", year := 2025, adults := [{ wages := 10000 }, { wages := 0 }], married := true, children := [{ age := 10 }] }).incomeTax = 0
#guard (out { id := "k", year := 2025, adults := [{ wages := 0 }, { wages := 10000 }], married := true, children := [{ age := 10 }] }).incomeTax = 0
#guard (out { id := "k", year := 2025, adults := [{ wages := 10000000 }] }).employeeSocial = 1000000  -- 2025: no art. 13(4) cap
#guard (out { id := "k", year := 2026, adults := [{ wages := 10000000 }] }).employeeSocial = 865128   -- 2026: art. 13(4) cap 240 * 36047 = 8651280

private def hl (s : String) : HouseholdLine :=
  match Lean.Json.parse s with
  | .ok j => (match parseCanon j with | .ok c => c | .error _ => default)
  | .error _ => default
-- provenance: statute (Tax Code art. 197(1) 10 %, art. 194(1) 6.5 RP/month, art. 194(2) 1 RP/month per dependant under 18, art. 191(2)(4) under 16, art. 187(2) average-wage base; Tariffs Law art. 2-2(2) 10 %, 8 % pensioners, 2 % HOA pensioners from 2026; RP 100 som)
-- wages 1234567: soc halfUp(123456.7) = 123457; personal 12*6.5*100 = 7800; children 10 and 18: one dependant 1200;
-- base 1234567-123457-7800-1200 = 1102110 -> 110211. Age 16, no children: base 1103310 -> 110331 (no under-16 note: 5 notes)
#guard (out (hl "{\"id\": \"k\", \"adults\": [{\"age\": 40, \"wages\": 1234567}], \"children\": [{\"age\": 10}, {\"age\": 18}]}")).incomeTax = 110211
#guard (out (hl "{\"id\": \"k\", \"adults\": [{\"age\": 16, \"wages\": 1234567}]}")).incomeTax = 110331
#guard (out (hl "{\"id\": \"k\", \"adults\": [{\"age\": 16, \"wages\": 1234567}]}")).unsupported.length = 5
-- pensioner 8 %: halfUp(98765.36) = 98765; 2026 HOA pensioner 2 %: halfUp(24691.34) = 24691
#guard (out (hl "{\"id\": \"k\", \"adults\": [{\"age\": 70, \"wages\": 1234567, \"statePensioner\": true}]}")).employeeSocial = 98765
#guard (out (hl "{\"id\": \"k\", \"year\": 2026, \"adults\": [{\"age\": 70, \"wages\": 1234567, \"statePensioner\": true, \"homeownersAssociationEmployee\": true}]}")).employeeSocial = 24691
-- avgMonthlyWage 123457: 12*123457 = 1481484 >= wages -> base 1481484 -> 148148;
-- avgMonthlyWage 100000: 1200000 < 1234567 -> ordinary base 1103310 -> 110331
#guard (out (hl "{\"id\": \"k\", \"avgMonthlyWage\": 123457, \"adults\": [{\"age\": 40, \"wages\": 1234567}]}")).incomeTax = 148148
#guard (out (hl "{\"id\": \"k\", \"avgMonthlyWage\": 100000, \"adults\": [{\"age\": 40, \"wages\": 1234567}]}")).incomeTax = 110331
-- provenance: statute (Tax Code arts. 414(1), 416(1)-(2), 417(2) ed45757 as cited above: patent in lieu of PIT up to 8 000 000 som, 15 % reduction; figures as cited by the model, not re-read in this job)
-- patent 1234/month: 12*1234 = 14808; reduced halfUp(0.85*14808 = 12586.8) = 12587; self-employment 8000001 over the cap:
-- 8000001-7800 = 7992201 -> halfUp(799220.1) = 799220
#guard (out (hl "{\"id\": \"k\", \"adults\": [{\"age\": 40, \"wages\": 0, \"selfEmployment\": 8000000, \"kgPatentMonthlyTax\": 1234}]}")).incomeTax = 14808
#guard (out (hl "{\"id\": \"k\", \"adults\": [{\"age\": 40, \"wages\": 0, \"selfEmployment\": 8000000, \"kgPatentMonthlyTax\": 1234, \"kgPatentAnnualDiscount\": true}]}")).incomeTax = 12587
#guard (out (hl "{\"id\": \"k\", \"adults\": [{\"age\": 40, \"wages\": 0, \"selfEmployment\": 8000001, \"kgPatentMonthlyTax\": 1234}]}")).incomeTax = 799220

end KgTax
