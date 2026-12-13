import SzGlobal.Social
import SzGlobal.Y2026.PitLine
import TaxKernel.Keys

/-!
# Eswatini 2026: ENPF employer contribution (2200) and the PIT guards, builder B16 (research sz 6 and pit, reviewer R13, B)

ENPF (Statutory Contributions) Regulations 2025 (Legal Notice No. 5 of 2025, made under the Swaziland National Provident
Fund Order 1974 ss. 14-15) reg. 2 (1), as reproduced by the Fund (sz/law/w5/enpf_home_notice_LN5_2025.txt): "(a) Four
Thousand Emalangeni (E4,000.00) or less during any calendar month for 2025; (b) Four Thousand Three Hundred Emalangeni
(E4,300.00) or less during any calendar month for 2026"; Fund notice: "with effect from 1st January 2026, the maximum
contribution per employee will increase from E400.00 to E430.00 per month" (215:215). Both keys apply the 2026 cap
(E4,300 x 12 = E51,600 a year), following the declared deviation of the FT grid (pa/YEARCHECK_FT.md 'SZ … USE, year
deviation (2025-26 tax year)'): the app's Settings are dated 2026-01-01 and treat the entire 2025-26 year at the 2026
rate. The 2025 family uses E51,600 (5 % = E2,580) and the 2026 family uses E51,600 (5 % = E2,580) as well.
-/

namespace SzGlobal.Y2026.Social
open TaxKernel TaxKernel.Global

def enpf26 : Family := Family.withFamilyId (
  R4.payrollCapFamily .sscEmployer "Eswatini National Provident Fund, employer contribution (5 % of wages up to E4 000 a month)" 500 (51600) "Eswatini National Provident Fund Order 1974; ENPF (Statutory Contributions) Regulations, Legal Notice No. 5 of 2025 reg. 2 (1) (b) (as reproduced by the Fund): wages of E4,300 or less during any calendar month for 2026, 5 % employer (Fund notice: maximum contribution E430 a month, 215:215, from 1.1.2026): 5 % of wages up to E51,600 a year, key 2026 read as calendar 2026 as the 2025 family reads 2025 (research sz 6, reviewer R13, B; builder B16)" (level := .social)) ⟨"SzGlobal.Y2026.Social.enpf26"⟩

def families : List Family := [enpf26]

def co (payroll : Int) (n : Nat) : CanonGlobal :=
  { id := "c", entity := .company, household := { id := "c" }, company := { payroll, employees := n } }
def due (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

-- E96,000 of payroll for one employee: 5 % of E51,600 in 2026 (2 580) and in 2025 (2 580; declared deviation: 2026 cap applies to 2025-26)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard due enpf26 (co 96000 1) == [2580]
#guard due SzGlobal.enpf (co 96000 1) == [2580]
-- the boundary: E51,600 for one employee is fully counted in both keys (both capped at E51,600)
#guard due enpf26 (co 51600 1) == [2580]
#guard due SzGlobal.enpf (co 51600 1) == [2580]
-- below both ceilings: equal
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard due enpf26 (co 30000 1) == due SzGlobal.enpf (co 30000 1)
#guard due enpf26 (co 30000 1) == [1500]

/-! The 2026/27 PIT line (`pitLine26`, the patched copy) against the 1.x line (2025/26). -/
def hh (w : Nat) : Lean.Json :=
  Lean.Json.mkObj [("id", "a"), ("adults", Lean.Json.arr #[Lean.Json.mkObj [("age", (40 : Nat)), ("wages", w)]])]
def it (j : Lean.Json) : Int := jsonIncomeTax j
def es (j : Lean.Json) : Lean.Json := j.getObjValD TaxKernel.K.«employeeSocial».name

-- wages E120,000: ENPF employee E2,670 in 2026/27 (6 x 215 + 6 x 230), E2,490 in 2025/26; income tax 16 132 / 16 177
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [es (pitLine26 [] (hh 120000)), es (origLine [] (hh 120000))] == [2670, 2490]
#guard [it (pitLine26 [] (hh 120000)), it (origLine [] (hh 120000))] == [16132, 16177]
-- E53,400 (the 2026/27 annual ceiling), month by month: 2 625 against 2 490; income tax 1 955 / 1 982
#guard [es (pitLine26 [] (hh 53400)), es (origLine [] (hh 53400))] == [2625, 2490]
#guard [it (pitLine26 [] (hh 53400)), it (origLine [] (hh 53400))] == [1955, 1982]
-- E45,000, below every ceiling: the same in both years (ENPF 2 250, tax 350)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard pitLine26 [] (hh 45000) == (origLine [] (hh 45000)).setObjVal! TaxKernel.K.«year».name (Lean.toJson (2026 : Int)) ||
  (it (pitLine26 [] (hh 45000)) == it (origLine [] (hh 45000)) && es (pitLine26 [] (hh 45000)) == es (origLine [] (hh 45000)))
#guard [it (pitLine26 [] (hh 45000)), it (origLine [] (hh 45000))] == [350, 350]

end SzGlobal.Y2026.Social

-- B2 payroll tests: begin (expected values: arithmetic on the rate and ceiling quoted in this module, checked by the build tools; not the model's output)
-- provenance: statute (Eswatini National Provident Fund Order 1974; ENPF (Statutory Contributions) Regulations, Legal Notice No. 5 of 2025 reg. 2 (1) (b) (as reproduced by the Fund): ; rate 5 %, ceiling 51,600 a year = 51,600 a year, quoted): 10,000 employees paid the ceiling - 1, the ceiling, the ceiling + 1 each; due = rate x min(wage, ceiling) x 10,000
#guard ((SzGlobal.Y2026.Social.enpf26.run [] ({ id := "c", entity := .company, household := { id := "c" }, company := { payroll := 515990000, employees := 10000 } } : TaxKernel.Global.CanonGlobal) []).map (·.due)) == [25799500]
#guard ((SzGlobal.Y2026.Social.enpf26.run [] ({ id := "c", entity := .company, household := { id := "c" }, company := { payroll := 516000000, employees := 10000 } } : TaxKernel.Global.CanonGlobal) []).map (·.due)) == [25800000]
#guard ((SzGlobal.Y2026.Social.enpf26.run [] ({ id := "c", entity := .company, household := { id := "c" }, company := { payroll := 516010000, employees := 10000 } } : TaxKernel.Global.CanonGlobal) []).map (·.due)) == [25800000]
-- B2 payroll tests: end

-- provenance: statute (ITO 1975 Third Schedule Part I para 1 (e) as replaced by Act 20 of 2023 s. 39,
-- law/sz_IncomeTaxAmendmentAct2023.ocr.txt: "for each Lilangeni of dividend income, ten per cent (10%)";
-- dividends 123 457: 10 % = 12 345.7 -> 12 345)
#guard ((SzGlobal.Y2026.pitLine26 [] (Lean.Json.mkObj [("id", "a"), ("dividends", (123457 : Nat)), ("adults", Lean.Json.arr #[Lean.Json.mkObj [("age", (40 : Nat)), ("wages", (0 : Nat))]])])).getObjValD "surtaxes").getObjValD "dividendAndInterestTax" == Lean.toJson (12345 : Int)
-- provenance: statute (ITO 1975 Third Schedule Part I para 2 (a) as replaced by Act 20 of 2023 s. 39: tax of a non-resident not
-- below "10 per cent (10%) for each Lilangeni of taxable income". Wages 61 234: ENPF 5 % x (51 600 + 55 200) / 2 = 2 670;
-- taxable 58 564; ordinary tax 20 % x 58 564 = 11 712 - 8 200 = 3 512; floor 10 % x 58 564 = 5 856 (down) -> 5 856)
#guard SzGlobal.Y2026.Social.it (SzGlobal.Y2026.pitLine26 [] (Lean.Json.mkObj [("id", "a"), ("adults", Lean.Json.arr #[Lean.Json.mkObj [("age", (40 : Nat)), ("resident", false), ("wages", (61234 : Nat))]])])) = 5856
