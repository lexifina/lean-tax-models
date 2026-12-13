import FjGlobal.MF

/-!
# Fiji: additional domestic employment-income records, 2025 and 2026

Income Tax Act 2015 ss 8, 13, 14, 15(1)(a).
Official FRCS consolidation revised 1 August 2025:
https://frcs.org.fj/files/2026/06/INCOME-TAX-ACT-2015-Revised-to-1-August-2025.pdf
SHA256 87855fedb8d9b58c8b4a64a25d40ba48fc1f7f4fd6a2335fd2c1b7378d3bf4c4.
Original English: "employment income, business income and property income
derived by the person during the year"; "salary, wages or other remuneration
derived by an employee in respect of employment". The read 2025 and 2026
amendments do not change these employment-income provisions.

The canonical income list describes amounts beyond the adult aggregates.
Each positive domestic wage record goes to its own adult, before that year's
income-tax scale and covered-member FNPF calculation. Existing monthly-pay,
membership and permitted-recovery conventions remain reported by the PIT line.
Foreign-source wages require source, contribution and credit treatment beyond
this reader. Negative adjustments and missing adults are not computed.
-/

namespace FjGlobal.WageRecords
open TaxKernel TaxKernel.Global

def included (g : CanonGlobal) (i : Income) : Bool :=
  i.kind == .wages && i.amount > 0 && !i.foreign && i.person < g.household.adults.length

def fold (g : CanonGlobal) (c : HouseholdLine) : HouseholdLine :=
  if g.entity == .company then c else
  (g.incomes.filter (included g)).foldl (fun c i => FjGlobal.MF.addWages c i.person i.amount) c

def unknown (g : CanonGlobal) : List String :=
  if g.entity == .company then [] else
  (g.incomes.filter (fun i => i.kind == .wages && i.amount != 0 && !included g i)).map fun i =>
    if i.foreign then
      "1100 wage record: foreign-source income, contributions and credits not computed"
    else if i.person >= g.household.adults.length then
      "1100 wage record: adult index outside the household; amount not computed"
    else "1100 wage record: negative adjustment not computed"

/-- Additional records whose payment or tax class this model has not established.
ITA ss9,17,18,19 and Exempt Income Schedule Part6 distinguish business receipts,
pensions and annuities. There is no general zero liability for these records.
Official Act and fresh Schedule URLs/hashes, both-year review and conditions:
owners/FJ/FIXES.md, FJ-RECORD-SCOPE-1. This reader introduces no statutory figure.
-/
def unreadKind (i : Income) : Bool :=
  i.kind == .pension || i.kind == .selfEmployment || i.kind == .services ||
  i.kind == .royalty || i.kind == .other

def unreadRecords (g : CanonGlobal) : List String :=
  if g.entity == .company then [] else
  (g.incomes.zipIdx.filter (fun p => p.1.amount != 0 && unreadKind p.1)).map fun (i, n) =>
    let reason := if i.person >= g.household.adults.length then "adult index outside the household" else
      if i.kind == .pension then "fund/payment class and annuity capital component not established" else
      if i.kind == .other then "income class not established" else
      "business/property class, net receipts and presumptive eligibility not established"
    s!"1100 income {n + 1} ({i.kind.name}): {reason}; amount not computed"

def wrap (m : GlobalModel) : GlobalModel :=
  { m with
    route := (fun g => fold g (m.route g)),
    unsupported := fun args g => m.unsupported args g ++ unknown g ++ unreadRecords g }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }

end FjGlobal.WageRecords
