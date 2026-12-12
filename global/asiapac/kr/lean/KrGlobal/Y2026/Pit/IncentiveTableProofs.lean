import KrGlobal.Y2026.Pit.Incentive
import KrGlobal.TableAnchors

/-!
# 2026 path: the 장려금 산정표 the model reads, against the statute's formulas

The 2026 model (`KrTax26`) reads its own copies of 조세특례제한법 시행령 [별표 11] 근로장려금 산정표 and [별표 11의2]
자녀장려금 산정표 (`KrGlobal/Y2026/Pit/IncentiveData.lean`, machine-extracted from the law.go.kr PDFs of 대통령령
제36127호). STA §100의5⑤ and §100의29② make the banded tables the law; §100의5① and §100의29① give the formulas
(`eitcFormula`, `ctcFormula`). The tables follow one rule (the 1.x proof `KrTax/IncentiveProofs.lean`, FINDINGS F3): a
cell is the formula's larger value at the two ends of its row `[이상, 미만)`, rounded up to 1,000 won, nil ("-") under
15,000 won. Every cell of the 2026 copies is checked here, so a wrong amount, a wrong row edge or a wrong formula
parameter breaks the build. The cells that legitimately differ are listed with the reason.
-/

namespace KrTax26
open TaxKernel

set_option maxRecDepth 200000

/-- The table's rule for a row `[lo, hi)` of a continuous piecewise-linear formula `f` (exact fractions). -/
def ruleOf (f : Int → Int × Int) (lo hi : Int) : Int :=
  let a := f lo
  let b := f hi
  let v := if a.1 * b.2 ≥ b.1 * a.2 then a else b
  if v.1 < 15000 * v.2 then 0 else ceilDiv v.1 (1000 * v.2) * 1000

def eitcCell (r : Int × Int × Int × Int × Int) (k : Nat) : Int :=
  if k = 0 then r.2.2.1 else if k = 1 then r.2.2.2.1 else r.2.2.2.2

def eitcCellOk (k : Nat) (r : Int × Int × Int × Int × Int) : Bool :=
  eitcCell r k == -1 || eitcCell r k == ruleOf (eitcFormula k) r.1 r.2.1

def ctcCellOk (k : Nat) (r : Int × Int × Int × Int) : Bool :=
  let c := if k = 1 then r.2.2.1 else r.2.2.2
  c == -1 || c == ruleOf (ctcFormula k) r.1 r.2.1

def contiguous : List (Int × Int) → Bool
  | a :: b :: rest => a.2 == b.1 && contiguous (b :: rest)
  | _ => true

/-- The 홑벌이 exceptions (F3): below 4,000,000 won the row prints the 단독가구 amount; at the two rows the table splits
at 21,770,000 and 21,881,900 won the 홑벌이 cell repeats the rule's amount for the whole 100,000-won row. -/
def eitcOneEarnerException (r : Int × Int × Int × Int × Int) : Bool :=
  (decide (r.2.1 ≤ 4000000) && eitcCell r 1 == eitcCell r 0) ||
  ((r.1 == 21770000 || r.1 == 21881900) &&
    eitcCell r 1 == ruleOf (eitcFormula 1) (r.1 / 100000 * 100000) (r.1 / 100000 * 100000 + 100000))

-- source: official-example (published table: 조세특례제한법 시행령 [별표 11] 근로장려금 산정표 <개정 2025. 2. 28.>, law.go.kr
-- PDF of 대통령령 제36127호, checked against the §100의5① formula)
-- provenance: statute (official table vs the statutory formula, 조세특례제한법 §100의5① and ⑤, 시행령 [별표 11] (대통령령 제36127호), law/pdf/eitc_36127.pdf)
/-- 근로장려금산정표 as the 2026 model reads it: 447 contiguous rows from 40,000 won; 단독 and 맞벌이 cells all follow
the rule; of the 홑벌이 cells, exactly 42 do not, and each of them is one of F3's listed exceptions. -/
theorem eitcRows_from_formula :
    eitcRows.length = 447 ∧ (eitcRows.head?.map (·.1)) = some 40000 ∧
    contiguous (eitcRows.map fun r => (r.1, r.2.1)) = true ∧
    eitcRows.all (fun r => eitcCellOk 0 r && eitcCellOk 2 r) = true ∧
    (eitcRows.filter (fun r => !eitcCellOk 1 r)).length = 42 ∧
    (eitcRows.filter (fun r => !eitcCellOk 1 r)).all eitcOneEarnerException = true := by
  decide +kernel

-- source: official-example (published table: 조세특례제한법 시행령 [별표 11의2] 자녀장려금 산정표 <개정 2024. 2. 29.>, same
-- PDF, checked against the §100의29① formula)
-- provenance: statute (official table vs the statutory formula, 조세특례제한법 §100의29① and ②, 시행령 [별표 11의2] (대통령령 제36127호), law/pdf/ctc_36127.pdf)
/-- 자녀장려금산정표 as the 2026 model reads it: contiguous rows, every 홑벌이 and 맞벌이 cell follows the rule. -/
theorem ctcRows_from_formula :
    contiguous (ctcRows.map fun r => (r.1, r.2.1)) = true ∧
    ctcRows.all (fun r => ctcCellOk 1 r && ctcCellOk 2 r) = true := by
  decide +kernel

-- source: official-example (published tables; expected rows parsed from the law.go.kr PDFs only by
-- the build tools into KrGlobal/TableAnchors.lean: law/pdf/eitc_36127.pdf sha256
-- f34953f7f23e6212de3b13dbe18703c4a4e4d2a1b5797d317d6f3c35395c8139, ctc_36127.pdf 9e1cfaf01f15f3bcd805cb0a67af4323be20ae4612bf464c3c6243efc7b1b16b,
-- eitc_33264.pdf a720e4deb55306afc406ea00d1e4a2c4942b6308d334833744a7d8988df907e2, ctc_33264.pdf 4666d0582d48b8dce31357fd40286578ea088b0002129f74f3a20c620fbae3b2)
-- provenance: statute (expected table parsed from the official source law/pdf/eitc_36127.pdf ([별표 11], 대통령령 제36127호), sha256 f34953f7f23e6212de3b13dbe18703c4a4e4d2a1b5797d317d6f3c35395c8139; parser the build tools)
/-- The four 산정표 the 2026 model reads are the official tables, row for row: 별표 11 (447 rows) and 별표 11의2 (100 rows)
of 대통령령 제36127호, and the 2023 versions of 대통령령 제33264호 (386 and 40 rows; used for the 2022/2023 years only). -/
theorem eitcRows_matches_source : eitcRows = KrTableAnchors.expectedEitc36127 := by decide
-- provenance: statute (expected table parsed from the official source law/pdf/ctc_36127.pdf ([별표 11의2], 대통령령 제36127호), sha256 9e1cfaf01f15f3bcd805cb0a67af4323be20ae4612bf464c3c6243efc7b1b16b; parser the build tools)
theorem ctcRows_matches_source : ctcRows = KrTableAnchors.expectedCtc36127 := by decide
-- provenance: statute (expected table parsed from the official source law/pdf/eitc_33264.pdf ([별표 11], 대통령령 제33264호), sha256 a720e4deb55306afc406ea00d1e4a2c4942b6308d334833744a7d8988df907e2; parser the build tools)
theorem eitcRows2023_matches_source : eitcRows2023 = KrTableAnchors.expectedEitc33264 := by decide
-- provenance: statute (expected table parsed from the official source law/pdf/ctc_33264.pdf ([별표 11의2], 대통령령 제33264호), sha256 4666d0582d48b8dce31357fd40286578ea088b0002129f74f3a20c620fbae3b2; parser the build tools)
theorem ctcRows2023_matches_source : ctcRows2023 = KrTableAnchors.expectedCtc33264 := by decide

end KrTax26
