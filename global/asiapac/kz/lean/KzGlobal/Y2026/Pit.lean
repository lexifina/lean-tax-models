import KzTax.Basic
import KzGlobal.Interest
import TaxKernel.WellFormed

/-! # Kazakhstan 2026: individual income tax (Tax Code 2025, in force 1 January 2026)

Research `y2026/research/kz.json` pit and errata 2026-11-22 (A unless said): art. 363 (1) 10 % to 8 500 MRP of the
year's taxable income, 15 % above; art. 363 (3) dividends 5 % to 230 000 MRP, 15 % above; art. 403 basic deduction
30 MRP a month, at most 360 MRP a year (replaces the 14 MRP standard deduction); MRP 4 325, MZP 85 000 (budget law
No. 239-VIII art. 7). Not read for 2026 and kept from 2025, flagged: OPV 10 % (cap 50 MZP) and VOSMS 2 % (cap 10 MZP);
the dividend exemptions (none applied); the tax on rent and gains (10 %, the first band). The large-family deduction of
the 2017 code (art. 347) was not found in the 2025 code's art. 404 as read: not applied, flagged. Builder 3. -/

namespace KzGlobal.Y2026.Pit
open TaxKernel

def mrp : Int := 4325
/-- art. 363 (1): 10 % to 8 500 MRP, 15 % above. -/
def sched : Schedule := Schedule.ofList [(0, 1000), (8500 * mrp, 1500)]

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide
/-- art. 363 (4): the taxable income of an individual entrepreneur on the general regime, 10 % to 230 000 MRP, 15 % above. -/
def ipSched : Schedule := Schedule.ofList [(0, 1000), (230000 * mrp, 1500)]

-- provenance: property (well-formedness of the parameter record)
theorem ipSched_valid : TaxKernel.Schedule.wf ipSched = true := by decide
/-- art. 403: 30 MRP a month, at most 360 MRP a year. -/
def basicYear : Int := min (12 * 30 * mrp) (360 * mrp)
/-- art. 363 (3): dividends 5 % to 230 000 MRP, 15 % above. -/
def divSched : Schedule := Schedule.ofList [(0, 500), (230000 * mrp, 1500)]

-- provenance: property (well-formedness of the parameter record)
theorem divSched_valid : TaxKernel.Schedule.wf divSched = true := by decide

/-- Law on OSMS (405-V) art. 28 п. 5-2 as added by Law No. 206-VIII of 14 July 2025, in force 1 January 2026: the
monthly income taken for the employee's contributions "не должен превышать 20-кратный минимальный размер заработной
платы" (10 MZP until 2025); confirmed on gov.kz (Committee press note "Повышение верхнего предела базы взносов для
работников и работодателей": 20 MZP for workers, 40 MZP for employers from 1 January 2026). model review, 2 Dec 2026,
X-a579b004, X-5b32e2c3, X-353c85b5. -/
def vosmsCapYear26 : Int := 12 * 20 * KzTax.mzp

def adultRow (a : Adult) (ownMedical : Int := 0) (ownPension : Int := 0) (rawAdult : Lean.Json := .null) (retirementRules : Bool := true) : Int × Int × Int :=
  let w := pos a.wages
  -- Social Code art.248(3)(1): persons at art.207(1) retirement age are exempt.
  let opv := if !retirementRules || KzTax.OwnSocial.retirementAge? a rawAdult == some false then
    KzTax.pct KzTax.opvRate (min w KzTax.opvCapYear) else 0
  -- OSMS arts.26(1)(7),28(7)(1): “получатели пенсионных выплат”.
  let vosms := if retirementRules && a.pension > 0 then 0 else KzTax.pct KzTax.vosmsRate (min w vosmsCapYear26)
  -- TC2026 art.439(1): employee income minus art.400 exclusions and art.401 deductions;
  -- the former TC2017 art.356(1-1) 90 % employee-income reduction is absent.
  -- TC2025arts401(2)(2),402(1): own OPV is a self-assessed social-payment deduction.
  let base := pos (w + pos a.selfEmployment - opv - vosms - ownMedical - ownPension - basicYear)
  -- TC2025 art.441: employee PIT uses “нарастающим итогом с 1 января календарного года”
  -- minus prior periods' computed PIT. The final annual cumulative amount retains annual rounding.
  -- art. 363 (1) and (4): wages run on the 8 500 MRP scale, the entrepreneur's income on its own 230 000 MRP scale;
  -- the wage deductions come off the wages first and what they leave unused comes off the entrepreneur's income.
  let wageNet := w - opv - vosms - basicYear
  let wageBase := min base (pos wageNet)
  let ipBase := base - wageBase
  (sched.tax Rule.unitHalfUp wageBase + ipSched.tax Rule.unitHalfUp ipBase, opv + vosms, base)

def out26 (c : HouseholdLine) : Out :=
  let large := c.childrenUnder 18 ≥ 4
  let rows := c.adults.zipIdx.map fun (a, i) => adultRow a (KzTax.OwnSocial.medicalFor c a i) (KzTax.OwnSocial.pensionFor c a i) (KzTax.OwnSocial.adultRaw c i)
  let earnTax := sumInts (rows.map (·.1))
  let soc := sumInts (rows.map (·.2.1))
  -- (30 Nov 2026): ст. 370 подп. 15) (Russian text): dividends from a CFC's financial profit "ранее обложенные
  -- индивидуальным подоходным налогом согласно статье 399" are not income (the Kazakh text cites ст. 339, business losses)
  let divExcl := min (pos c.dividends) (pos ((c.int? "kzDividendsTaxedArt399").getD 0))
  let divTax := divSched.tax Rule.unitHalfUp (pos c.dividends - divExcl)
  let rentTax := KzTax.pct KzTax.rate (pos c.rentalIncome)
  let cgTax := KzTax.pct KzTax.rate (pos c.capitalGains)
  KzGlobal.Interest.add c <|
  Out.make c "KZ" "KZT" (earnTax + divTax + rentTax + cgTax) (employeeSocial := soc)
    (detail := [Out.d "taxableIncome" (sumInts (rows.map (·.2.2))), Out.d "earningsTax" earnTax,
      Out.d "opvAndVosms" soc, Out.d "dividendTax" divTax, Out.d "rentTax" rentTax, Out.d "capitalGainsTax" cgTax,
      Out.dStr "note" "2026: 10 % to 8 500 MRP, 15 % above (Tax Code 2025 art. 363); base less OPV 10 %, VOSMS 2 % and the basic deduction 30 MRP a month (art. 403); dividends 5 % / 15 %; MRP 4 325, MZP 85 000 (budget law 2026 art. 7)"])
    (unsupported := KzTax.OwnSocial.employeeNotes c ++ KzTax.OwnSocial.notes c ++ (if large then ["2026: large-family deduction not found in Tax Code 2025 art. 404 as read: not applied"] else []) ++
      (if divExcl > 0 then [s!"art. 370 (15): {divExcl} of dividends from a CFC's profit already taxed under art. 399 excluded (Russian text; the Kazakh text cites art. 339)"] else []) ++
      ["retirement-age OPV and pension-recipient medical exemptions modelled; deduction at a second employer not modelled",
       "self-employment taxed on the scale on the given profit; ordinary IP medical payment deducted; private practice (9 %), special regimes not modelled; own pension requires independently declared contribution income",
       "interest assumed bank-deposit interest: excluded",
       "pensions assumed age pensions: excluded",
       "2026: OPV and VOSMS rates and caps not re-read (2025 kept); dividend exemptions not read (none applied); rent and gains taxed at 10 % (first band, not aggregated)"])

def k26 : Country :=
  { KzTax.country with
    name := "Kazakhstan 2026 (IIT + OPV + VOSMS)", year := "2026", compute := out26
    computeWith := fun _ c => out26 c }

def evidence : String :=
  "Tax Code 2025 (in force 2026-01-01) art. 363 (1) 10 % to 8 500 MRP, 15 % above; art. 363 (3) dividends 5 % / 15 % above 230 000 MRP; art. 403 basic deduction 30 MRP a month (max 360 MRP); MRP 4 325, MZP 85 000 (budget law No. 239-VIII art. 7) (research kz.json pit, errata 2026-11-22, A); OPV, VOSMS, dividend exemptions and the large-family deduction not read (B)"

/- 300 000 a month: base 3 600 000 - 432 000 - 1 557 000 = 1 611 000, tax 161 100 (2025 monthly-period sum: 250 740). -/
def h1 : HouseholdLine := { id := "k", adults := [{ wages := 3600000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] h1).incomeTax = 161100 ∧ (KzTax.country.computeWith [] h1).incomeTax = 250740
/- 50 m a year: VOSMS 2 % of 20 MZP a month = 408 000 (OSMS art. 28 п. 5-2), base 43 035 000; 3 676 250 + 15 % x 6 272 500 = 4 617 125 (2025 monthly-period sum: 4 413 540). -/
def h2 : HouseholdLine := { id := "k", adults := [{ wages := 50000000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] h2).incomeTax = 4617125 ∧ (KzTax.country.computeWith [] h2).incomeTax = 4413540
/- Band edge: 8 500 MRP = 36 762 500 taxed at 10 %; one tenge more at 15 %. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sched.tax Rule.unitHalfUp 36762500 = 3676250 ∧ sched.tax Rule.unitHalfUp 36762510 = 3676252
/- Dividends 1 m: 50 000 in 2026 (2025: exempt within 30 000 MRP). -/
def h3 : HouseholdLine := { id := "k", adults := [{ age := 40 }], dividends := 1000000 }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] h3).incomeTax = 50000 ∧ (KzTax.country.computeWith [] h3).incomeTax = 0
/- 1 m of dividends, 600 000 of them previously taxed under art. 399: 5 % x 400 000 = 20 000. -/
def h4 : HouseholdLine := { h3 with raw := Lean.Json.mkObj [("kzDividendsTaxedArt399", Lean.toJson (600000 : Int))] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] h4).incomeTax = 20000
/- OPV and VOSMS unchanged. -/
#guard (k26.computeWith [] h1).employeeSocial = (KzTax.country.computeWith [] h1).employeeSocial

end KzGlobal.Y2026.Pit

-- B5 statute tests: begin (tenge, 2026; expected values by arithmetic from the anchored amounts (Anchors.lean) and the quoted provisions; not the model's output)
-- provenance: statute (Tax Code 2025 art. 403: basic deduction 30 MRP a month, at most 360 MRP a year, MRP 2026 = 4 325 tenge, via anchor anchor_KzGlobal_Y2026_Pit_basicYear; Law on OSMS art. 28 p. 5-2 (Law 206-VIII, from 1.1.2026): employee VOSMS 2 % on income "не должен превышать 20-кратный минимальный размер заработной платы" (MZP 85 000), via anchor anchor_KzGlobal_Y2026_Pit_vosmsCapYear26; Social Code art. 249 OPV 10 % to 50 MZP; art. 363 (1) 10 %): annual wages 6 000 000 / 20 400 000 / 20 400 001 / 30 000 000 tenge at age 40
#guard (KzGlobal.Y2026.Pit.adultRow { age := 40, wages := 6000000 }).2.1 == 720000
#guard (KzGlobal.Y2026.Pit.adultRow { age := 40, wages := 6000000 }).2.2 == 3723000
#guard (KzGlobal.Y2026.Pit.adultRow { age := 40, wages := 6000000 }).1 == 372300
#guard (KzGlobal.Y2026.Pit.adultRow { age := 40, wages := 20400000 }).2.1 == 2448000
#guard (KzGlobal.Y2026.Pit.adultRow { age := 40, wages := 20400000 }).2.2 == 16395000
#guard (KzGlobal.Y2026.Pit.adultRow { age := 40, wages := 20400000 }).1 == 1639500
#guard (KzGlobal.Y2026.Pit.adultRow { age := 40, wages := 20400001 }).2.1 == 2448000
#guard (KzGlobal.Y2026.Pit.adultRow { age := 40, wages := 20400001 }).2.2 == 16395001
#guard (KzGlobal.Y2026.Pit.adultRow { age := 40, wages := 20400001 }).1 == 1639500
#guard (KzGlobal.Y2026.Pit.adultRow { age := 40, wages := 30000000 }).2.1 == 3408000
#guard (KzGlobal.Y2026.Pit.adultRow { age := 40, wages := 30000000 }).2.2 == 25035000
#guard (KzGlobal.Y2026.Pit.adultRow { age := 40, wages := 30000000 }).1 == 2503500
-- B5 statute tests: end
