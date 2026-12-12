import WsGlobal.WageRecords

/-!
# Samoa 2025 and 2026: employer social contributions (2200)

## Tax year 2025 (preserved unchanged)
National Provident Fund Act 1972 (employer 10 %) credits members' individual accounts: a compulsory saving, non-tax under OECD Revenue Statistics (as CPF). No other employer social security contribution or payroll tax found (registry). Grade B.

## Tax year 2026 (`family26`)
Employer statutory contributions on employee wages:
* **National Provident Fund Act 1972** (official edition as at 31 December 2024; held copy
  `exchange/law/WS/National_Provident_Fund_Act_1972.pdf`, SHA-256
  `956fff33729d163d9cef9d4b907b6790fd9c6e02c3c5cd1dd95e9258e5fde2bd`):
  - **s. 22(1)**: "An employer shall pay to the Fund for each employee a contribution of 20 sene per tala of the
    amount of wages paid or payable and deliver or send to the Fund a schedule of contributions setting out the
    contributions paid or payable and retain a duplicate copy."
  - **s. 22(2)**: "Despite the provisions of any Act or a contract or arrangement to the contrary, any employer who
    pays the contribution required by subsection (1) is entitled to retain or recover from each employee's wages
    10 sene per tala of the contribution."
  - **s. 23**: "Contributions under section 22(1) or (9) continue to be payable to the Fund so long as a member
    remains in employment irrespective of age and irrespective of any election or withdrawal permitted under
    section 42."
  - Net employer share: **10 sene per tala (10 %)** of wages (`WsTax.npfRate = 1000` bp), no age limit, no upper
    wage ceiling. Confirmed unchanged for 2026 by Samoa NPF official Employers' Guide
    (`https://www.npf.ws/employers-guide`, read 2026-11-23; held copy
    `global/y2026/research/src/ws/r20/npf_employers-guide.html`, SHA-256
    `4b90baf61f0d62ef7b75d88402e85cd18508284610b61ea977ecfdf85717d440`): "Ensure to remit a payment of 20% - the
    employee's 10% plus your (employer's) matching portion of 10% - to NPF." Budget Addresses FY2025/26 and
    FY2026/27 list no NPF rate change.
  - Conditions: employment wages (`a.wages > 0`, modelled); no age limit or wage ceiling (modelled); s. 22(6)
    rule making the employer bear the full 20 sene/tala where hourly wages are below the minimum wage under the
    Labour and Employment Relations Act 2013 (not modelled: hourly wage rate not in contract, matching
    `WsTax/Basic.lean`); s. 22(7) unremunerated paragraph (g) employees and s. 22(11) voluntary excess employer
    contributions (not modelled).
* **Accident Compensation Act 1989** (official edition as at 31 December 2024; held copy
  `exchange/law/WS/Accident_Compensation_Act_1989.pdf`, SHA-256
  `d2e864c85f63191f75fc0b91ded075bac248378590d99beb1037cc75f94eb9fb`):
  - **s. 52(1)(a)**: "An employer shall pay a levy as follows: (a) by way of contribution by the employer a levy of
    1 sene for every complete tala of wages paid by the employer to the employer's workers"
  - Employer levy: **1 sene per complete tala (1 %)** of wages (`WsTax.accRate = 100` bp), no age limit, no upper
    wage ceiling. Budget Addresses FY2025/26 and FY2026/27 Revenue Measures sections list no ACC levy change.
  - Conditions: employment wages (`a.wages > 0`, modelled); no age limit or wage ceiling (modelled); s. 21
    certificate of protection and s. 22 certificate of exemption (not modelled: no exemption flag in contract).
-/

namespace WsGlobal.Social
open TaxKernel TaxKernel.Global

def families : List Family := [WageRecords.family]

def absent : List Absent :=
  [{ oecd := .sscEmployer, why := "National Provident Fund Act 1972 (employer 10 %): provident fund credited to members' accounts, non-tax (OECD); grade B" }]

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String := WageRecords.unsupported g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard absent.length == 1

/-- Employer net share of National Provident Fund contribution: 10 sene per tala (10 %) of wages,
    National Provident Fund Act 1972 ss. 22(1)-(2), 23. -/
def npfEmployer (w : Int) : Int :=
  divR .down (WsTax.npfRate * pos w) BP

/-- Employer Accident Compensation levy: 1 sene for every complete tala (1 %) of wages,
    Accident Compensation Act 1989 s. 52(1)(a). -/
def accEmployer (w : Int) : Int :=
  divR .down (WsTax.accRate * pos w) BP

def npfEmployerStatute26 : String :=
  "National Provident Fund Act 1972 ss. 22(1)-(2), 23 (employer net share 10 sene per tala; 2026: NPF Employers' Guide, Budget Addresses FY2025/26 and FY2026/27)"

def accEmployerStatute26 : String :=
  "Accident Compensation Act 1989 s. 52(1)(a) (employer levy 1 sene per complete tala; 2026: Budget Addresses FY2025/26 and FY2026/27)"

/-- Tax year 2026 employer social contributions (OECD 2200): NPF 10 % and ACC 1 % on each adult's wages. -/
def family26 : Family :=
  { name := "2200 employer social contributions",
    covers := [.sscEmployer],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      g.household.adults.zipIdx.flatMap fun (a, k) =>
        if a.wages ≤ 0 then [] else
        let w := a.wages
        let ev := s!"adult {k + 1}"
        [ charge .sscEmployer "National Provident Fund employer contribution (10 %)"
            w id npfEmployer (event := ev) (level := .social) (bearer := .employer)
            (statute := npfEmployerStatute26),
          charge .sscEmployer "Accident Compensation employer levy (1 %)"
            w id accEmployer (event := ev) (level := .social) (bearer := .employer)
            (statute := accEmployerStatute26) ] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (family26.run [] { id := "t", household := { id := "t", adults := [{ wages := 12500 }] } } []).map (·.due) == [1250, 125]
#guard (family26.run [] { id := "t", household := { id := "t", adults := [{ wages := 25000 }] } } []).map (·.due) == [2500, 250]
#guard (family26.run [] { id := "t", household := { id := "t", adults := [{ wages := 50000 }] } } []).map (·.due) == [5000, 500]
#guard (family26.run [] { id := "t", household := { id := "t", adults := [{ wages := 125000 }] } } []).map (·.due) == [12500, 1250]
#guard (family26.run [] { id := "t", household := { id := "t", adults := [{ wages := 0 }] } } []).map (·.due) == []
#guard (family26.run [] { id := "t", household := { id := "t", adults := [{ wages := 25000 }, { wages := 15000 }] } } []).map (·.due) == [2500, 250, 1500, 150]
#guard (family26.run [] { id := "t", entity := .company, household := { id := "t", adults := [{ wages := 25000 }] } } []).map (·.due) == []

end WsGlobal.Social
