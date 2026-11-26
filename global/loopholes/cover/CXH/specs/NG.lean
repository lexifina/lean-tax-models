namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## NG: Personal Income Tax Act (Cap. P8 LFN 2004) for 2025; Nigeria Tax Act, 2025 (2025 No. 7) from 1 Jan 2026 -/

def ngNmw (h : Json) : Int :=
  if has h "ngMinWageMonthly" then 12 * num h "ngMinWageMonthly" else 840000

def rules25 : List Rule := [
  { key := "childInvestmentIncome", who := .child, name := "Income of an unmarried infant child under a parent's settlement",
    statute := "Personal Income Tax Act Cap. P8 LFN 2004 s. 16, Second Schedule Part II paras. 4 (1)-(2), 8 (settlement income paid to or for the benefit of an unmarried infant child exceeding N500 is treated as the settlor parent's income); s. 70 (1)-(2), (7); Deduction of Tax at Source (Withholding) Regulations 2024 reg. 3 (a), First Schedule (10 % final WHT on interest)",
    taxable := fun c _ => let x := num c "childInvestmentIncome"; if num c "age" < 18 && x > 500 then x else 0,
    acts := [.add "interest" .pit] },
  { key := "childInvestmentIncome", who := .child, name := "The child's own tax on investment income",
    statute := "Personal Income Tax Act Cap. P8 LFN 2004 s. 16, Second Schedule Part II para. 4 (2), s. 70 (1)-(2), (7) (an adult child, or an infant child with settlement income up to N500, is taxed on their own return)",
    taxable := fun c _ => let x := num c "childInvestmentIncome"; if num c "age" < 18 && x > 500 then 0 else x,
    acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "The child's own tax on employment income",
    statute := "Personal Income Tax Act Cap. P8 LFN 2004 ss. 3 (1) (b), 10 (employment income is taxed on the employee, the child included)",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] } ]

def rules26 : List Rule := [
  { key := "childInvestmentIncome", who := .child, name := "Income of an unmarried infant child under a parent's settlement",
    statute := "Nigeria Tax Act, 2025 s. 16, Fifth Schedule Part II paras. 5 (1)-(2), 9 (settlement income paid to or for an unmarried infant child exceeding the National Minimum Wage is treated as the settlor parent's Chapter Two income); ss. 4 (1) (b), 28 (2) (a) (iii), (b) (iv), 58 and Fourth Schedule; Nigeria Tax Administration Act, 2025 s. 51 (5)",
    taxable := fun c h => let x := num c "childInvestmentIncome"; if num c "age" < 18 && x > ngNmw h then x else 0,
    acts := [.add "selfEmployment" .pit] },
  { key := "childInvestmentIncome", who := .child, name := "The child's own Chapter Two tax on investment income",
    statute := "Nigeria Tax Act, 2025 s. 16, Fifth Schedule Part II para. 5 (2), ss. 28 (2) (a) (iii), 58 and Fourth Schedule (an adult child, or an infant child with settlement income not exceeding the National Minimum Wage, is taxed on their own return)",
    taxable := fun c h => let x := num c "childInvestmentIncome"; if num c "age" < 18 && x > ngNmw h then 0 else x,
    acts := [.ownPit "selfEmployment"] },
  { key := "childEarnings", who := .child, name := "The child's own tax on employment income",
    statute := "Nigeria Tax Act, 2025 ss. 3 (b), 4 (2) (a), 13 (employment income is taxed on the employee, the child included)",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] } ]

def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__
