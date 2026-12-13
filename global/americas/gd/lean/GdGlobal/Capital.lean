import GdGlobal.Pit

/-!
# GD capital and rental receipts: explicit non-computation, 2025 and 2026

Held official Income Tax Act Cap. 149 (2010 Continuous Revised Edition, published 2016),
https://laws.gov.gd/index.php/chapters/i-144-155/1240-cap149-income-tax-act/download,
SHA-256 6c0ddb7be452ece394912123d37858d80cc9049036779f1aaef9f1ad7abd80d5:
s. 8 charges a resident's Part V amounts "accrued directly or indirectly from all sources in Grenada"
unless exempt under Part IV; s. 29(1)(c),(d) includes "rentals and royalties" and
"interest other than interest exempted in section 25(1)(aa)". Section 25(1)(aa) exempts
interest on deposits to a resident or ordinarily resident individual. Asset/source and
exemption facts are needed for other receipts and disposal gains.

The legacy PIT reads wages and self-employment; its capital aggregate fields are unused.
The former stacked family therefore emitted a zero-valued charge and an inaccurate note.
This family now emits no charge and reports uncomputed classifications on both year keys.
The 2026 plan has a separate unsupported hook because it does not retain 2025 notes.
-/

namespace GdGlobal.Capital
open TaxKernel TaxKernel.Global AmerCommon GdGlobal

def capF : Family := { name := "1100 capital and other receipts (uncomputed)", covers := [], run := fun _ _ _ => [] }

def families : List Family := [capF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (g.entity != .company &&
    (g.household.interest != 0 || g.household.dividends != 0 || g.household.rentalIncome != 0 ||
     g.incomes.any (fun i => i.amount != 0 && (i.kind == .interest || i.kind == .dividend || i.kind == .rent))))
    "interest, dividend and rental receipts not computed for income tax: Income Tax Act Cap. 149 ss. 8, 25 and 29 require Grenada source and receipt-specific exemptions; the present aggregate does not establish every condition"
  ++ when (g.entity != .company &&
    (g.household.capitalGains != 0 || g.disposals.any (fun d => d.proceeds != 0 || d.cost != 0)))
    "disposal gains not computed for income tax: Income Tax Act Cap. 149 ss. 8, 25 and 29 require source, asset and exemption classification that the present disposal facts do not establish"
  ++ when (g.entity != .company &&
    g.incomes.any (fun i => i.amount != 0 &&
      (i.kind == .pension || i.kind == .royalty || i.kind == .services || i.kind == .other)))
    "additional pension, royalty, service or other income item not computed by the capital-income family: Income Tax Act Cap. 149 ss. 8 and 29 require receipt and source classification"
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

example (args : List String) (c : HouseholdLine) : capF.run args (CanonGlobal.ofCanon c) [] = [] := by rfl
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (capF.run [] { id := "g", household := { id := "g" } } []).length == 0

end GdGlobal.Capital
