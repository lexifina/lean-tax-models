import EtTax.Basic

/-! # Ethiopia, key 2026 = Ethiopian fiscal year 2019 E.C. (8 July 2026 - 7 July 2027): employment income tax
(Schedule A), individual business income tax (Schedule C), and employee pension contribution

Research F (`y2026/research/et.json` pit, B) and `ownet` statutory check: the Schedule A (art. 11) and Schedule C (art.
19(2)) tables of Proclamation 1395/2025 (`R4/et/law/et_proc1395_2025.pdf`, sha256 `aab1118b602dc387...`, income from 8
July 2025) are untouched by any later income tax proclamation among the Ministry of Revenue's proclamation uploads
archived 22.10.2026 (Internet Archive); Proclamation 1434/2026 (30.7.2026, `R4/et/law/et_proc1434_2026.pdf`, sha256
`64ccf96be3c6ce61...`) amends the Tax Administration Proclamation only (read). The employee pension rate 7 % without
salary cap in Private Organization Employees' Pension Proclamation No. 1268/2022 art. 2(7), 10(2)
(`R4/fetch/et11/pr1268.pdf`, sha256 `ef3cbe6c9f39dccb...`) is confirmed unamended on POESSA's laws page archived
22.7.2026 (`poessa_laws_20260722.html`, sha256 `8aa253df08ddf08e...`). `k26` is the 1.x model with the fiscal-year label
of key 2026. -/

namespace EtGlobal.Y2026.Pit
open TaxKernel

def yearLabel : String := "Ethiopian fiscal year 2019 E.C. (8 July 2026 - 7 July 2027)"

def out26 (c : HouseholdLine) : Out :=
  let o := EtTax.out c
  { o with detail := o.detail.map fun kv => if kv.1 == "year" then (kv.1, Lean.Json.str yearLabel) else kv }

def k26 : Country :=
  { EtTax.country with
    year := "2026/27 (EFY 2019)"
    compute := out26
    computeWith := fun _ c => out26 c }

def evidence : String :=
  "EFY 2019 (8.7.2026-7.7.2027): Schedule A (art. 11) and Schedule C (art. 19(2)) tables of Proclamation 1395/2025 (from 8.7.2025) unchanged: no later income tax proclamation among the MoR uploads archived 22.10.2026; Proclamation 1434/2026 amends tax administration only (read); employee pension 7 % without cap in Proclamation 1268/2022 art. 2(7), 10(2) read (`R4/fetch/et11/pr1268.pdf`) and unamended on POESSA laws page archived 22.7.2026"

/- 50,000 ETB a month: 0 + 300 + 600 + 750 + 1,200 + 35 % x 36,000 = 15,450 a month; pension 7 % = 3,500. -/
def h1 : HouseholdLine := { id := "a", adults := [{ age := 40, wages := 600000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] h1).incomeTax == 12 * 15450
#guard (k26.computeWith [] h1).employeeSocial == 12 * 3500
-- same values as the 2025 key (EFY 2018), only the year label differs
#guard (k26.computeWith [] h1).incomeTax == (EtTax.country.computeWith [] h1).incomeTax
#guard (k26.computeWith [] h1).employeeSocial == (EtTax.country.computeWith [] h1).employeeSocial
-- the 2,000 a month exemption edge: 24,000 a year pays no tax in either key; 2,100 a month pays 15 % of 100
def h0 : HouseholdLine := { id := "z", adults := [{ age := 40, wages := 24000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] h0).incomeTax == 0 && (EtTax.country.computeWith [] h0).incomeTax == 0
def h2 : HouseholdLine := { id := "y", adults := [{ age := 40, wages := 25200 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] h2).incomeTax == 12 * 15
-- fractional monthly wages and Schedule C self-employment in 2026 key
def hFrac : HouseholdLine := { id := "f", adults := [{ age := 40, wages := 25220 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] hFrac).incomeTax == 183 && (EtTax.country.computeWith [] hFrac).incomeTax == 183
def hSe : HouseholdLine := { id := "s", adults := [{ age := 40, selfEmployment := 240000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] hSe).incomeTax == 59400 && (k26.computeWith [] hSe).employeeSocial == 0
#guard ((k26.computeWith [] h1).detail.lookup "year") == some (Lean.Json.str yearLabel)
-- Schedule B two equal resident co-owners in 2026 key (EFY 2019, unchanged from 1395/2025)
def hRent2 : HouseholdLine := { id := "r26", year := 2026, adults := [{ age := 40, wages := 0 }, { age := 38, wages := 0 }], rentalIncome := 400313 }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] hRent2).incomeTax == 29639 && (EtTax.country.computeWith [] hRent2).incomeTax == 29639

-- O4C step 2 (13 Dec 2026): non-round 2026 pin.
-- provenance: statute (Proc. 1395/2025 art. 2(5), art. 11 annual equivalent: 3600+7200+9000+14400 = 34200 to 168000; 35%x(617283-168000)=157249.05; total 191449.05 -> 191449; employee pension Proc. 1268/2022 art. 10(2) 7%x617283 = 43209.81 -> 43209)
def hStatO4c : HouseholdLine := { id := "s26", adults := [{ age := 40, wages := 617283 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] hStatO4c).incomeTax == 191449
#guard (k26.computeWith [] hStatO4c).employeeSocial == 43209

end EtGlobal.Y2026.Pit
