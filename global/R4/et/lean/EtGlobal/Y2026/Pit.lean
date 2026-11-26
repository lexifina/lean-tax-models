import EtTax.Basic

/-! # Ethiopia, key 2026 = Ethiopian fiscal year 2019 E.C. (8 July 2026 - 7 July 2027): employment income tax
(Schedule A) and the employee pension contribution

Research F (pit): the Schedule A table of Proclamation 1395/2025 (income from 8 July 2025,
the 1.x `sched`) is untouched by any later income tax proclamation among the Ministry of Revenue's proclamation uploads
archived 22.10.2026 (archive); Proclamation 1434/2026 (30.7.2026) amends the Tax Administration Proclamation
only (read). The employee pension rate 7 % (Proclamation 1268/2022) was not re-read
(kept, flagged). `k26` is the 1.x model with the fiscal-year label of key 2026. (seventh session). -/

namespace EtGlobal.Y2026.Pit
open TaxKernel

def yearLabel : String := "Ethiopian fiscal year 2019 E.C. (8 July 2026 - 7 July 2027)"

def out26 (c : Canon) : Out :=
  let o := EtTax.out c
  { o with detail := o.detail.map fun kv => if kv.1 == "year" then (kv.1, Lean.Json.str yearLabel) else kv }

def k26 : Country :=
  { EtTax.country with
    year := "2026/27 (EFY 2019)"
    compute := out26
    computeWith := fun _ c => out26 c }

def evidence : String :=
  "EFY 2019 (8.7.2026-7.7.2027): Schedule A table of Proclamation 1395/2025 (from 8.7.2025) unchanged: no later income tax proclamation among the MoR uploads archived 22.10.2026; Proclamation 1434/2026 amends tax administration only (read); employee pension 7 % (Proclamation 1268/2022) not re-read, kept; Y2026/Pit.lean"

/- 50,000 ETB a month: 0 + 300 + 600 + 750 + 1,200 + 35 % x 36,000 = 15,450 a month; pension 7 % = 3,500. -/
def h1 : Canon := { id := "a", adults := [{ age := 40, wages := 600000 }] }
#guard (k26.computeWith [] h1).incomeTax == 12 * 15450
#guard (k26.computeWith [] h1).employeeSocial == 12 * 3500
-- same values as the 2025 key (EFY 2018), only the year label differs
#guard (k26.computeWith [] h1).incomeTax == (EtTax.country.computeWith [] h1).incomeTax
#guard (k26.computeWith [] h1).employeeSocial == (EtTax.country.computeWith [] h1).employeeSocial
-- the 2,000 a month exemption edge: 24,000 a year pays no tax in either key; 2,100 a month pays 15 % of 100
def h0 : Canon := { id := "z", adults := [{ age := 40, wages := 24000 }] }
#guard (k26.computeWith [] h0).incomeTax == 0 && (EtTax.country.computeWith [] h0).incomeTax == 0
def h2 : Canon := { id := "y", adults := [{ age := 40, wages := 25200 }] }
#guard (k26.computeWith [] h2).incomeTax == 12 * 15
#guard ((k26.computeWith [] h1).detail.lookup "year") == some (Lean.Json.str yearLabel)

end EtGlobal.Y2026.Pit
