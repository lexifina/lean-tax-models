import CaGlobal.Y2026.Social

/-! # Canada 2026: Ontario company CPP and EI
CRA annual tables fetched 26 November 2026 (CPP page updated 9 November 2026).
Canada Pension Plan s. 9(1), (1.1), (1.2), Schedule 1 and Schedule 2;
Employment Insurance Act s. 68. These are full-year Ontario employees aged 18–64.
CPP table: "2026 | $74,600 | $3,500 | $71,100 | 5.95 | $4,230.45".
CPP2 table: "2026 | $85,000 | 4% | $416".
EI table (outside Quebec): "2026 | $68,900 | 1.63 | $1,123.07 | $1,572.30".
Source URLs and hashes are in Y26C/LAW2026.jsonl. Equal annual wages per employee
remain an input convention; other provinces, partial years, exempt employment,
pension elections and reduced EI premium plans are not represented here.
-/
namespace CaGlobal.Y2026.CompanySocial
open TaxKernel TaxKernel.Global AmerCommon CaGlobal

def amounts (payroll : Int) (employees : Nat) : Int × Int :=
  if employees == 0 then (0, 0) else
  let n : Int := Int.ofNat employees
  let w := pos payroll
  let first := pos (min w (74600 * n) - 3500 * n)
  let second := pos (min w (85000 * n) - 74600 * n)
  (divR .down (595 * first + 400 * second) BP,
   divR .down (163 * 14 * min w (68900 * n)) (10 * BP))

def family : Family :=
  { name := "2200 retained company contributions", covers := [.sscEmployer],
    run := fun _ g _ =>
      if g.entity != .company || g.company.employees == 0 then [] else
      let a := amounts g.company.payroll g.company.employees
      [flatCharge .sscEmployer "CPP employer contribution" a.1 (event := "payroll") (level := .social)
        (statute := "Canada Pension Plan s. 9(1), (1.1), (1.2); CRA 2026: 5.95% above $3,500 to $74,600 and CPP2 4% above $74,600 to $85,000 per employee; Ontario company equal full-year wages"),
       flatCharge .sscEmployer "EI employer premium" a.2 (event := "payroll") (level := .social)
        (statute := "Employment Insurance Act s. 68; CRA 2026 outside Quebec: employer 1.4 times 1.63% to $68,900 per employee; equal full-year wages")] }

def unsupported (g : CanonGlobal) : List String :=
  if g.entity != .company || g.company.payroll <= 0 then [] else
  if g.company.employees == 0 then
    ["2026 company CPP/EI requires an employee count and per-employee earnings; not computed without employee count"]
  else
    ["2026 company CPP/EI: equal annual earnings per employee, all full-year ordinarily insured adults aged 18–64 in Ontario. Unequal wages, other provinces including Quebec, pension elections, partial years, exempt employment and reduced EI premium plans are not represented; WSIB is not computed for companies."]

end CaGlobal.Y2026.CompanySocial
