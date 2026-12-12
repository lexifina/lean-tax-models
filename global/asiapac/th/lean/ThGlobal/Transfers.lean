import ThGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Thailand 2025: inheritance tax and tax on gifts (4300)
(B.) Inheritance Tax Act B.E. 2558: 10 % of the inheritance above 100 m baht, 5 % for ascendants and descendants; spouses
exempt. Revenue Code s. 42 (27), (28), s. 48 (6), (7) (as amended by Revenue Code Amendment Act No. 40 B.E. 2558; rd.go.th
s. 38-64, read 22.11.2026, `y2026/research/src/th/rd_5937_h6.txt`): gifts from ascendants, descendants **or the spouse** are
exempt up to 20 m baht in the tax year (s. 42 (27)), gifts from others up to 10 m (s. 42 (28)); the excess is taxed at 5 %
separately (s. 48 (6), (7)). 2025 fix (builder 6, FIXES_2025 th 13; FINDINGS TH 2025-FIX-1): the model exempted gifts from
a spouse in full and cited the repealed s. 42 (10), 48 (1/1).
-/

namespace ThGlobal.Transfers
open TaxKernel TaxKernel.Global

def inh : InheritanceTax :=
  { name := "Inheritance tax", exemptRelations := [.spouse, .charity],
    classOf := fun r => if r == .child || r == .grandchild || r == .parent then 0 else 1,
    classes := [{ allowance := 100000000, sched := Schedule.flat 500 }, { allowance := 100000000, sched := Schedule.flat 1000 }] }

-- provenance: property (well-formedness of the parameter record)
theorem inh_valid : TaxKernel.Global.InheritanceTax.wf inh = true := by decide
def gift : InheritanceTax :=
  { name := "Income tax on gifts (5 %)", exemptRelations := [.charity],
    classOf := fun r => if r == .child || r == .grandchild || r == .parent || r == .spouse then 0 else 1,
    classes := [{ allowance := 20000000, sched := Schedule.flat 500 }, { allowance := 10000000, sched := Schedule.flat 500 }] }

-- provenance: property (well-formedness of the parameter record)
theorem gift_valid : TaxKernel.Global.InheritanceTax.wf gift = true := by decide
/- RevenueCode42(27),(28): "ยี่สิบล้านบาทตลอดปีภาษีนั้น" / "สิบล้านบาทตลอดปีภาษีนั้น".
Both2025/2026: one annual allowance per recipient and statutory receipt class.
Sections48(6),(7): existing5% separate election. RD5937 updated17November2026;
scope/qualification conditions: owners/TH/TH17_SOURCE_REVIEW.md. -/
def annualGiftCharges (ts : List Transfer) : List Charge :=
  ts.zipIdx.map fun (t, i) =>
    let prior := isum ((ts.take i |>.filter fun p => p.person == t.person &&
      gift.classOf p.relation == gift.classOf t.relation &&
      !(gift.exemptRelations.contains p.relation)).map (fun p => pos p.statutoryValue))
    let exempt := gift.exemptRelations.contains t.relation
    let current := pos t.statutoryValue
    charge .estate gift.name t.statutoryValue
      (fun _ => if exempt then 0 else gift.taxableOf t (prior + current) - gift.taxableOf t prior)
      (fun _ => if exempt then 0 else pos (gift.taxOn t (prior + current) - gift.taxOn t prior))
      (event := s!"gift {i + 1}") (statute := "Revenue Code s. 42 (27), (28), s. 48 (6), (7)")

/- Inheritance Tax Act B.E.2558 ss.2,3(1):
"มรดกที่เจ้ามรดกตายก่อนวันที่พระราชบัญญัตินี้ใช้บังคับ".
Gazette5August2015;180-day commencement1February2016. Both2025/2026 receipt years.
Exact Gregorian death date; owners/TH/TH19_SOURCE_REVIEW.md records conditions and sources. -/
def deathBeforeCommencement (j : Lean.Json) : Bool :=
  match (TaxKernel.K.«thDecedentDeathDate».str j).splitOn "-" with
  | [ys, ms, ds] =>
      if !(ys.length == 4 && ms.length == 2 && ds.length == 2 &&
        (ys.toList ++ ms.toList ++ ds.toList).all Char.isDigit) then false else
      match ys.toNat?, ms.toNat?, ds.toNat? with
      | some y, some m, some d =>
          let leap := y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)
          let days := if m == 2 then (if leap then 29 else 28)
            else if [4, 6, 9, 11].contains m then 30 else 31
          decide (0 < y ∧ 1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧ d ≤ days ∧
            (y < 2016 ∨ (y = 2016 ∧ m = 1)))
      | _, _, _ => false
  | _ => false

def inheritanceCharges (g : CanonGlobal) : List Charge :=
  ((g.transfers.zipIdx.filter fun (t, _) => t.kind == .inheritance).zipIdx).map fun ((t, rawIndex), i) =>
    let raw := ((TaxKernel.K.«transfers».arr g.raw)[rawIndex]?).getD Lean.Json.null
    let outside := deathBeforeCommencement raw
    charge .estate inh.name t.statutoryValue
      (fun v => if outside || inh.exemptRelations.contains t.relation then 0 else inh.taxableOf t (inh.priorWithin t + v))
      (fun _ => if outside then 0 else inh.tax t)
      (event := s!"inheritance {i + 1}")
      (statute := if outside then "Inheritance Tax Act B.E. 2558 ss. 2, 3 (1)"
        else "Inheritance Tax Act B.E. 2558 s. 16")

def inhF : Family :=
  { name := "4300 inheritance tax, gift tax", covers := [.estate],
    run := fun _ g _ => inheritanceCharges g
      ++ (if g.entity == .household then annualGiftCharges (g.transfers.filter (·.kind == .gift))
        else gift.charges (g.transfers.filter (·.kind == .gift)) "Revenue Code s. 42 (27), (28), s. 48 (6), (7)") }

def families : List Family := [inhF]

def absent : List Absent :=
  [{ oecd := .wealth, why := "No net wealth tax; grade B" }]

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if g.transfers.any (fun t => t.kind == .gift) then ["gifts: household current-year receipts grouped per person and statutory class; qualifying maintenance or gift conditions and separate 5% election assumed; prior-record reconciliation, property-donor taxes and charitable-purpose conditions unresolved; company receipt treatment unresolved"] else []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (inhF.run [] { id := "t", household := { id := "t" }, transfers := [{ kind := .inheritance, value := 120000000, relation := .child }] } []).map (·.due) == [1000000]

-- a 30 m baht gift from the spouse: 5 % of the 10 m above the s. 42 (27) slice
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (inhF.run [] { id := "t", household := { id := "t" }, transfers := [{ kind := .gift, value := 30000000, relation := .spouse }] } []).map (·.due) == [500000]
#guard (inhF.run [] { id := "t", household := { id := "t" }, transfers := [{ kind := .gift, value := 30000000, relation := .parent }] } []).map (·.due) == [500000]

end ThGlobal.Transfers
