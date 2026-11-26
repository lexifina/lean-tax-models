import ZmGlobal.Model

/-! # Zambia 2026: the PIT line with the 2026 NAPSA ceiling

The income-tax bands are unchanged for 2026 (the key's former `.same` evidence, kept in `evidence`). The employee NAPSA
share (5 %, the 1.x `ZmTax.napsa`, capped at the 2025 ceiling K34 164 a month) takes the 2026 ceiling K37 236 a month
(B: PaySpace, Sage, PwC agree on K1 861.80 a side; secondary). NAPSA is not deducted from the income-tax
base in the 1.x (official ZRA PAYE guidance: deduction ceased1January2018), so only `employeeSocial` and the `napsa` detail change. BuilderB6; hw1 preserves employee NHIMA from ZmTax.out when replacing NAPSA (Reg9/ThirdSchedule, official NHIMA registration guidance). -/

namespace ZmGlobal.Y2026.Pit
open TaxKernel

def napsa26 : Contribution := Contribution.flatCapped "NAPSA" 500 (37236 * 12)

def out26 (c : Canon) : Out :=
  let o := ZmTax.out c
  let w5 := (c.bool? "w5Contrib").getD true
  let np := if w5 then sumInts (c.adults.map fun a => napsa26.amount a.wages) else 0
  { o with
    employeeSocial := o.employeeSocial - (if w5 then sumInts (c.adults.map fun a => ZmTax.napsa.amount a.wages) else 0) + np
    detail := o.detail.map fun (k, v) => if k == "napsa" then (k, Lean.toJson np) else (k, v)
    unsupported := o.unsupported ++
      ["2026: NAPSA ceiling K37 236 a month from 1.1.2026 (PaySpace, Sage, PwC: secondary, B; the NAPSA notice not reached; the National Pension Scheme Act 2026 commencement not read)"] }

def k26 : Country :=
  { ZmTax.country with
    year := "2026"
    compute := out26
    computeWith := fun _ c => out26 c }

/- Guards: 420 000 of wages (35 000 a month): NAPSA 21 000 in 2026, 20 498 in 2025; income tax equal. 300 000: equal. -/
def hM : Canon := { id := "m", adults := [{ age := 40, wages := 420000 }] }
#guard (k26.computeWith [] hM).employeeSocial == 21000 ∧ (ZmTax.country.computeWith [] hM).employeeSocial == 20498
#guard (k26.computeWith [] hM).incomeTax == (ZmTax.country.computeWith [] hM).incomeTax
def hL : Canon := { id := "l", adults := [{ age := 40, wages := 300000 }] }
#guard (k26.computeWith [] hL).employeeSocial == (ZmTax.country.computeWith [] hL).employeeSocial
#guard napsa26.amount (37236 * 12) == 22341 ∧ ZmTax.napsa.amount (37236 * 12) == 20498

end ZmGlobal.Y2026.Pit
