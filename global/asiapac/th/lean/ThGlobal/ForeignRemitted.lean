import ThGlobal.HouseholdConcepts

/-!
# Foreign-source income of a resident brought into Thailand

ประมวลรัษฎากร มาตรา 41 วรรคสอง (rd.go.th): "ผู้อยู่ในประเทศไทยมีเงินได้พึงประเมินตามมาตรา 40 ในปีภาษีที่ล่วงมาแล้วเนื่องจากหน้าที่งานหรือ
กิจการที่ทำในต่างประเทศ หรือเนื่องจากทรัพย์สินที่อยู่ในต่างประเทศ ต้องเสียภาษีตามบทบัญญัติในส่วนนี้เมื่อนำเงินได้พึงประเมินนั้นเข้ามาใน
ประเทศไทย": a resident is taxed on foreign-source assessable income when it is brought into Thailand.

An `incomes[]` record with `foreign` true and `remitted` true (or a positive `remittedAmount`: that part) is such
income: it joins the income assessed at the scale (added to the household's `interest`, which the income tax line
includes under section 48 (1)), for the 2026 key and later. A foreign record not brought in is not taxed. The
departmental orders on income earned before 2024 and a credit for foreign tax under a treaty are not applied.
-/

namespace ThGlobal.ForeignRemitted
open TaxKernel TaxKernel.Global Lean ThGlobal.HouseholdConcepts

def remitted (g : CanonGlobal) : Int :=
  let raws := (arrField g.raw "incomes").toList
  isum (g.incomes.zipIdx.map fun (x, k) =>
    let r := raws.getD k Json.null
    if !x.foreign then 0
    else if intField r "remittedAmount" > 0 then min (intField r "remittedAmount") (max x.amount 0)
    else if r.getObjValD "remitted" == Json.bool true then max x.amount 0 else 0)

def rewrite (g : CanonGlobal) : CanonGlobal :=
  let total := remitted g
  if total == 0 then g else withHh g (addI (hhJ g) "interest" total)

def wrap (m : GlobalModel) : GlobalModel :=
  { m with route := fun g => m.route (rewrite g),
           families := m.families.map fun f => { f with run := fun args g prev => f.run args (rewrite g) prev } }

def dated (d : DatedModel) : DatedModel :=
  { d with years := d.years.map fun m => if (m.year.toNat?.getD 2026) ≥ 2026 then wrap m else m }

end ThGlobal.ForeignRemitted
