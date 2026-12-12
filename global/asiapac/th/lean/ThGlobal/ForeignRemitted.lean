import ThGlobal.HouseholdConcepts
import ThTax.Basic
import ThGlobal.Y2026.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Foreign-source assessable income of a resident brought into Thailand

Thai Revenue Code s. 41 para 2 (RD consolidated ss. 38-64, https://www.rd.go.th/5937.html, updated 17-11-2026):
"ผู้อยู่ในประเทศไทยมีเงินได้พึงประเมินตามมาตรา 40 ในปีภาษีที่ล่วงมาแล้วเนื่องจากหน้าที่งานหรือกิจการที่ทำในต่างประเทศ
หรือเนื่องจากทรัพย์สินที่อยู่ในต่างประเทศ ต้องเสียภาษีเงินได้ตามบทบัญญัติในส่วนนี้เมื่อนำเงินได้พึงประเมินนั้นเข้ามาในประเทศไทย"

Revenue Department Order P.161/2566 (https://www.rd.go.th/fileadmin/user_upload/kormor/newlaw/dn161A.pdf),
Clause 1 and Clause 3 ("คำสั่งนี้ให้เริ่มใช้บังคับสำหรับเงินได้พึงประเมินที่นำเข้ามาในประเทศไทยตั้งแต่วันที่ 1 มกราคม พ.ศ. 2567 เป็นต้นไป"):
in force for assessable income brought into Thailand from 1 January 2024 onwards (both 2025 and 2026 tax years).
Revenue Department Order P.162/2566 (https://www.rd.go.th/fileadmin/user_upload/kormor/newlaw/dn162A.pdf)
excludes income that arose before 1 January 2024 (not separately flagged in the input schema).

Under Revenue Code s. 57 ฉ and s. 47(2), remitted foreign assessable income is attributed to its recipient adult
(`person` index) and joins s. 48(1) progressive net income (never s. 48(3)(a) separate domestic interest tax);
non-s. 40(1) amounts also join the s. 48(2) 0.5 % minimum-tax basis. A foreign record not brought in (`remitted`
absent/false and `remittedAmount` ≤ 0) is not taxed. Pre-2024 origin exclusion (P.162/2566), foreign-source
expense deductions for s. 40(1)/(3)/(5)-(8), and treaty foreign tax credits are not modelled.
-/

namespace ThGlobal.ForeignRemitted
open TaxKernel TaxKernel.Global Lean ThGlobal.HouseholdConcepts

def remittedAmountOf (x : Income) (r : Json) : Int :=
  if !x.foreign then 0
  else if TaxKernel.K.«remittedAmount».int r > 0 then min (TaxKernel.K.«remittedAmount».int r) (max x.amount 0)
  else if r.getObjValD TaxKernel.K.«remitted».name == Json.bool true then max x.amount 0 else 0

def isNonEmp40_1 (k : IncomeKind) : Bool :=
  k != .wages && k != .pension

def rewrite (g : CanonGlobal) : CanonGlobal :=
  if g.entity == .company then g
  else
    let h := hhJ g
    let adults := (TaxKernel.K.«adults».arr h).toList
    let n := adults.length
    if n == 0 || g.incomes.isEmpty then g
    else
      let raws := (TaxKernel.K.«incomes».arr g.raw).toList
      let items := g.incomes.zipIdx.map fun (x, k) =>
        let amt := remittedAmountOf x (raws.getD k Json.null)
        let idx := if x.person < n then x.person else 0
        (idx, amt, if isNonEmp40_1 x.kind then amt else 0)
      let totalAll := isum (items.map fun (_, a, _) => a)
      if totalAll == 0 then g
      else
        let adults' := adults.zipIdx.map fun (a, i) =>
          let tot := isum (items.filter (fun (idx, _, _) => idx == i) |>.map fun (_, amt, _) => amt)
          let nonEmp := isum (items.filter (fun (idx, _, _) => idx == i) |>.map fun (_, _, ne) => ne)
          TaxKernel.K.«thForeignRemittedNonEmp».addInt (addI a TaxKernel.K.«thForeignRemitted».name tot) nonEmp
        withHh g (h.setObjVal! TaxKernel.K.«adults».name (Json.arr adults'.toArray))

def wrap (m : GlobalModel) : GlobalModel :=
  { m with route := fun g => m.route (rewrite g),
           families := m.families.map fun f => { f with run := fun args g prev => f.run args (rewrite g) prev } }

def dated (d : DatedModel) : DatedModel :=
  { d with
    base := if (d.base.year.toNat?.getD 2025) ≥ 2024 then wrap d.base else d.base,
    years := d.years.map fun m => if (m.year.toNat?.getD 2026) ≥ 2024 then wrap m else m }

-- Unit checks: Revenue Code s. 41 para 2 + P.161/2566 (both 2025 and 2026)
private def testPit (year : Nat) (j : Json) : Int × Int :=
  match parseGlobal j with
  | .ok g =>
    let g' := rewrite g
    let o := if year == 2025 then ThTax.out g'.household else ThGlobal.Y2026.Pit.out26 g'.household
    let ti := match o.detail.find? (fun p => p.1 == "taxableIncome") with
      | some (_, v) => match v.getInt? with | .ok n => n | .error _ => -1
      | none => -1
    (o.incomeTax, ti)
  | .error _ => (-1, -1)

private def mkCase (year : Nat) (adults : List Json) (incomes : List Json) (extraHh : List (String × Json) := []) : Json :=
  let hh := Json.mkObj ([("adults", Json.arr adults.toArray)] ++ extraHh)
  Json.mkObj [
    ("id", Json.str "t"), ("country", Json.str "TH"), ("entity", Json.str "household"), ("kind", Json.str "household"),
    ("schema", Json.str "global/2.0"), ("year", toJson year),
    ("household", hh), ("incomes", Json.arr incomes.toArray)
  ]

-- 2026: wages 1,000,000 + remitted foreign dividend 2,000,000 -> PIT 613,850, taxable 2,829,500
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard testPit 2026 (mkCase 2026 [Json.mkObj [("age", 45), ("wages", 1000000)]]
  [Json.mkObj [("amount", 2000000), ("foreign", true), ("kind", "dividend"), ("person", 0), ("remitted", true)]])
  == (613850, 2829500)

-- 2025: wages 1,000,000 + remitted foreign dividend 2,000,000 -> PIT 614,300, taxable 2,831,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard testPit 2025 (mkCase 2025 [Json.mkObj [("age", 45), ("wages", 1000000)]]
  [Json.mkObj [("amount", 2000000), ("foreign", true), ("kind", "dividend"), ("person", 0), ("remitted", true)]])
  == (614300, 2831000)

-- Unremitted foreign dividend is NOT taxed (both 2025 and 2026)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard testPit 2026 (mkCase 2026 [Json.mkObj [("age", 45), ("wages", 1000000)]]
  [Json.mkObj [("amount", 2000000), ("foreign", true), ("kind", "dividend"), ("person", 0)]])
  == (80900, 829500)
#guard testPit 2025 (mkCase 2025 [Json.mkObj [("age", 45), ("wages", 1000000)]]
  [Json.mkObj [("amount", 2000000), ("foreign", true), ("kind", "dividend"), ("person", 0)]])
  == (81200, 831000)

-- Partial remittance (remittedAmount 500,000 out of 2,000,000): taxable 1,329,500 -> PIT 197,375 (2026)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard testPit 2026 (mkCase 2026 [Json.mkObj [("age", 45), ("wages", 1000000)]]
  [Json.mkObj [("amount", 2000000), ("foreign", true), ("kind", "dividend"), ("person", 0), ("remittedAmount", 500000)]])
  == (197375, 1329500)

-- s. 48(3)(a) separate interest election does NOT apply to remitted foreign dividends
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard testPit 2026 (mkCase 2026 [Json.mkObj [("age", 45), ("wages", 1000000)]]
  [Json.mkObj [("amount", 2000000), ("foreign", true), ("kind", "dividend"), ("person", 0), ("remitted", true)]]
  [("thInterestSeparateElection", Json.bool true)])
  == (613850, 2829500)

-- Two-adult married household: person 1 receives remitted foreign dividend 2,000,000 (s. 57 ฉ / s. 47(2))
-- Adult 0: wages 1,000,000, no spouse allowance (adult 1 has income), taxable 829,500 -> PIT 80,900
-- Adult 1: remitted foreign dividend 2,000,000, personal 60,000, taxable 1,940,000 -> PIT 350,000
-- Total: PIT 430,900, taxable 2,769,500
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard testPit 2026 (mkCase 2026
  [Json.mkObj [("age", 45), ("wages", 1000000)], Json.mkObj [("age", 42), ("wages", 0)]]
  [Json.mkObj [("amount", 2000000), ("foreign", true), ("kind", "dividend"), ("person", 1), ("remitted", true)]]
  [("married", Json.bool true)])
  == (430900, 2769500)

end ThGlobal.ForeignRemitted
