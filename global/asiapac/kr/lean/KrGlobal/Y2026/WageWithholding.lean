import KrGlobal.Y2026.PitLine
import KrTax.WithholdingData
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Korea 2026: monthly wage withholding by the 근로소득 간이세액표 when the line asks for it (30 Nov 2026)

소득세법 §134 ①: the payer withholds on each month's wages "근로소득 간이세액표에 따라"; 시행령 §189 ①: the table is
별표 2 (`KrTax.whtRows`, the 646 printed rows 770-10,000천원 x 공제대상가족 1-11, machine-extracted from the law.go.kr
PDF of 별표 2 attached to 대통령령 제36129호, flSeq 163134577, read 30 Nov 2026; header "<개정 2024. 2. 29.>"), with its
notes: 2. 본인 and 배우자 each count as one; 3. per child aged 8-20 among them 20,830 / 45,830 / +33,330원 less from March 2026 (12,500 / 29,160 / +25,000 before), not below 0;
4. above 11: the 11 amount less (10 amount - 11 amount) x the excess; 6. above 10,000천원 the printed formulas on the
10,000천원 row. 시행령 §194 ①: 80 % or 120 % on the employee's request. 지방세법 §103조의13 ①: 개인지방소득세
특별징수 10 % of it, cut to the 10 won. §86 소액부징수 is inside the printed table (nil below 1,000원).

A line asks for it with household key `withholdingPeriod` ("month", "payslip": one month; "year": twelve months).
For such a line this family books "Withholding: ..." charges for each adult with wages and removes the annual tax
(every 1100 charge before it): the line's 1100 is the withholding, not the tax. Inputs: monthly pay = wages / 12 (all
taxable) or household `krMonthlyPay` (adult 1); 공제대상가족 = self + spouse (married, spouse's wages up to 5,000,000) +
children aged 20 or less (counted for adult 1), or household `withholdingFamily` (adult 1); `withholdingRatePct`
80/100/120. New keys: `withholdingPeriod`, `krMonthlyPay`, `withholdingFamily`, `withholdingRatePct`. Lines without
`withholdingPeriod`: unchanged. Tax year 2026 only. `withholdingMonth` (1-12, default 3) picks the note 3 version for a month;
a year is two months under the earlier note 3 and ten under the amended one (별표 2 <개정 2026. 2. 27.>, flSeq 164357181).
-/

namespace KrGlobal.Y2026.WageWithholding
open TaxKernel TaxKernel.Global Lean

def period? (g : CanonGlobal) : Option String :=
  let v := (match g.household.raw.getObjVal? TaxKernel.K.«withholdingPeriod».name with
    | .ok (.str s) => s
    | _ => match g.raw.getObjVal? TaxKernel.K.«withholdingPeriod».name with | .ok (.str s) => s | _ => "").toLower
  if ["year", "month", "payslip"].contains v then some v else none

/-- The printed 10,000천원 row (note 6 base). -/
def t10 : List Int := [1507400, 1431570, 1200840, 1170840, 1140840, 1110840, 1080840, 1050840, 1020840, 990840, 960840]

/-- The table amount for monthly pay `w` (won) and `n` (1..11) 공제대상가족, before notes 3-4. -/
def cell (w : Int) (n : Nat) : Int :=
  let k := (max 1 (min 11 n)) - 1
  if w < 770000 then 0
  else if w < 10000000 then
    match KrTax.whtRows.find? (fun r => decide (r.1 * 1000 ≤ w ∧ w < r.2.1 * 1000)) with
    | some r => r.2.2.getD k 0
    | none => 0
  else if w == 10000000 then t10.getD k 0
  else
    let b := t10.getD k 0
    let x := w - 10000000
    let add :=
      if w ≤ 14000000 then x * 98 * 35 / 10000 + 25000
      else if w ≤ 28000000 then 1397000 + (w - 14000000) * 98 * 38 / 10000
      else if w ≤ 30000000 then 6610600 + (w - 28000000) * 98 * 40 / 10000
      else if w ≤ 45000000 then 7394600 + (w - 30000000) * 40 / 100
      else if w ≤ 87000000 then 13394600 + (w - 45000000) * 42 / 100
      else 31034600 + (w - 87000000) * 45 / 100
    (b + add) / 10 * 10

/-- Notes 3 and 4: `n` 공제대상가족 of whom `k` are children aged 8-20. Note 3 as amended by 대통령령 제36129호
(2026. 2. 27., 별표 2 <개정 2026. 2. 27.>, law.go.kr flSeq 164357181; 부칙 §15: withholding from 2026-03-01): 20,830 / 45,830 /
45,830 + 33,330 per further child (`new`); before: 12,500 / 29,160 / 29,160 + 25,000. The table cells are unchanged (the
two PDFs compared row by row, 30 Nov 2026). -/
def monthly (w : Int) (n k : Nat) (new : Bool := true) : Int :=
  let base := if n ≤ 11 then cell w n else pos (cell w 11 - (cell w 10 - cell w 11) * ((n : Int) - 11))
  let kid : Int :=
    if k = 0 then 0
    else if new then (if k = 1 then 20830 else if k = 2 then 45830 else 45830 + 33330 * ((k : Int) - 2))
    else (if k = 1 then 12500 else if k = 2 then 29160 else 29160 + 25000 * ((k : Int) - 2))
  pos (base - kid)

def charges (_args : List String) (g : CanonGlobal) (prev : List Charge) : List Charge :=
  match period? g with
  | none => []
  | some p =>
    if g.entity != .household then [] else
    let c := g.household
    let months : Int := if p == "year" then 12 else 1
    let pct := let v := TaxKernel.K.«withholdingRatePct».int c.raw 100; if v == 80 || v == 120 then v else 100
    let annual := (prev.filter (fun ch => ch.oecd == .pit && ch.due != 0)).map fun ch =>
      flatCharge ch.oecd ch.tax (-ch.due) (event := ch.event) (level := ch.level) (bearer := ch.bearer)
        (statute := "withholdingPeriod: the line asks for the withholding of the period, so the annual tax is not the 1100 of this line (소득세법 §134 ①: monthly withholding by the 간이세액표)")
    let n := c.adults.length
    annual ++ (List.range n).flatMap fun i =>
      let a := c.adults.getD i default
      if a.wages ≤ 0 then [] else
      let w := if i == 0 && TaxKernel.K.«krMonthlyPay».int c.raw > 0 then TaxKernel.K.«krMonthlyPay».int c.raw else a.wages / 12
      let spouse := c.married && n == 2 && (c.adults.getD (1 - i) default).wages ≤ 5000000
      let kids := if i == 0 then c.children.filter (·.age ≤ 20) else []
      let fam := if i == 0 && TaxKernel.K.«withholdingFamily».int c.raw > 0 then (TaxKernel.K.«withholdingFamily».nat c.raw)
        else 1 + (if spouse then 1 else 0) + kids.length
      let k8 := (kids.filter (fun ch => 8 ≤ ch.age)).length
      let mon := TaxKernel.K.«withholdingMonth».int c.raw 3
      let mOf := fun (new : Bool) => monthly w fam k8 new * pct / 100 / 10 * 10
      let locOf := fun (m : Int) => m / 10 / 10 * 10
      -- a year: January and February under the earlier note 3, March to December under the amended one
      let natTotal := if p == "year" then 2 * mOf false + 10 * mOf true else mOf (!(mon == 1 || mon == 2))
      let locTotal := if p == "year" then 2 * locOf (mOf false) + 10 * locOf (mOf true) else locOf (mOf (!(mon == 1 || mon == 2)))
      let m := mOf true
      [flatCharge .pit "Withholding: 근로소득세 간이세액 (소득세법 §134 ①, 시행령 §189 ① 별표 2)" natTotal
         (event := s!"adult {i + 1} ({p})") (base := w * months)
         (statute := s!"월급여액 {w}원, 공제대상가족 {fam}, 8-20세 자녀 {k8}, {pct} % (시행령 §194 ①): monthly {m}원 from March 2026" ++ (if k8 > 0 then s!", {mOf false}원 in January-February" else "")),
       flatCharge .pit "Withholding: 개인지방소득세 특별징수 (지방세법 §103조의13 ①)" locTotal
         (event := s!"adult {i + 1} ({p})") (level := .local) (base := natTotal)
         (statute := s!"10 % of the 소득세 withheld, cut to the 10 won: monthly {locOf m}원")]

def family : Family :=
  { name := "1100 wage withholding of the period (withholdingPeriod, opusB)", covers := [], run := charges }

def unsupported (g : CanonGlobal) : List String :=
  match period? g with
  | none => []
  | some p => [s!"withholdingPeriod {p}: 1100 is the monthly wage withholding by the 근로소득 간이세액표 (x12 for year), not the annual tax; 비과세 pay, 학자금 and other dependants (parents) not inputs; note 3 child amounts of 별표 2 <개정 2026. 2. 27.> from March 2026, the earlier ones for January-February"]

-- NTS table: 1,500,000원 a month, single (1): 8,920원 + local 890원 = 9,810원; a year 117,720원
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard monthly 1500000 1 0 == 8920
#guard cell 10000000 1 == 1507400 && cell 9990000 1 == 1503990
-- 12,000,000원, 1: 1,507,400 + 2,000,000 x 0.98 x 0.35 + 25,000 = 2,218,400
#guard cell 12000000 1 == 2218400
#guard monthly 500000 1 0 == 0
-- official worked example: NTS 근로소득 간이세액표 2026, https://www.nts.go.kr/nts/cm/cntnts/cntntsView.do?mi=6583&cntntsId=7862
#guard monthly 3500000 4 2 == 3510 && cell 3500000 1 == 127220
-- note 3: 3,000,000원, 3 persons, one child 8-20: table less 20,830 (12,500 in January-February)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard monthly 3000000 3 1 == pos (cell 3000000 3 - 20830) && monthly 3000000 3 1 false == pos (cell 3000000 3 - 12500)

private def lineOf (s : String) : CanonGlobal :=
  match Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
private def krWh (p : String) : CanonGlobal := lineOf ("{\"id\":\"k\",\"year\":2026,\"schema\":\"global/2.0\",\"household\":{\"id\":\"k\",\"year\":2026,\"adults\":[{\"age\":35,\"wages\":18000000}]" ++ p ++ "}}")
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (charges [] (krWh ",\"withholdingPeriod\":\"year\"") []).map (·.due) == [107040, 10680]
#guard (charges [] (krWh ",\"withholdingPeriod\":\"month\"") []).map (·.due) == [8920, 890]
#guard (charges [] (krWh "") []).isEmpty

end KrGlobal.Y2026.WageWithholding
