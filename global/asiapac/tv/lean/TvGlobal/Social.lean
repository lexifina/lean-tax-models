import TvGlobal.Pit

/-!
# Tuvalu: employer National Provident Fund contributions (OECD 2200)

- **Worker**: 4 Neon (`fixq_gs71`, TV-02).
- **2025**: retained unchanged as released (`families := []`, `absent := [.sscEmployer]`).
- **2026 (`family26`)**:
  - **Primary Act**: Provident Fund Act (Cap. 32.08, 2022 Revised Edition, Date Commenced 30 Dec 2022,
    CURRENT FILE on `tuvalu-legislation.tv` point-in-time list fetched 2026-11-20), official URL
    `https://tuvalu-legislation.tv/cms/images/LEGISLATION/PRINCIPAL/1984/1984-0005/1984-0005_2.pdf`
    (held copy `world/B14-pacific/tv/law/1984-0005_2.pdf`, SHA-256
    `067d4ee882701bc0003426302b19df9dc20a5c411ea7af5175f7f6d64c62243f`):
    - **s. 12(1)**: "Subject to this Act every person who is employed under a contract of service in
      Tuvalu shall be covered by this Act and shall be liable to pay contributions."
    - **s. 12(2)**: "For the purposes of establishing liability for the payment of contributions there
      shall be the following groups of contributor — Group 1 - employed persons, Group 2 - employers,
      and, subject to subsection (3), Group 3 - voluntary members."
    - **s. 12(6)**: "Contributions to the Fund shall be payable at the rate prescribed by the Minister
      in regulations."
  - **Subordinate legislation**: Provident Fund (Contributions) Regulations (Cap. 32.08.4, 2022 Revised
    Edition, Date Commenced 31 Dec 2022, CURRENT FILE; as amended through LN 8/2021 comm. 20 Aug 2021),
    official URL
    `https://tuvalu-legislation.tv/cms/images/LEGISLATION/SUBORDINATE/1985/1985-0016/1985-0016_2.pdf`
    (held copy `world/B14-pacific/tv/law/1985-0016_2.pdf`, SHA-256
    `4ee8a1ac68d8aa39f28d8f84904245be7ce591bf371aadfd1a898fc840a223ce`):
    - **Reg 1(2)**: `"earnings"` means wages, salary or other remuneration payable in respect of
      employment under a contract of service and includes overtime and bonus payments; `"gross earnings"`
      means the earnings figure before deductions for income tax or any other statutory or voluntary
      purposes.
    - **Reg 2(1)-(2)**: "(1) For the purpose of section 12(4) the monthly contributions for each member
      shall be determined by applying the rates shown in Schedule 1 to the member's gross earnings for
      the month, the calculation being taken to the nearer multiple of $0.10. (2) The calculation of
      contribution liability in subregulation (1) shall be to the nearest $0.10 and any amount of $0.05
      or less shall be disregarded."
    - **Reg 12**: "Notwithstanding anything in the Act or regulations made thereunder no period of
      employment shall give rise to liability for contributions if the earnings derived from it amount
      to less than $5.00."
    - **Schedule 1 para 1 (Group 1 — employed persons)**: "(i) The contribution shall be 13 per cent of
      the member's gross earnings."
    - **Schedule 1 para 2 (Group 2 — employers)**: "The contribution shall be 10 per cent of the gross
      earnings for each member employed under a contract of service by an employer who shall initially
      be liable for the payment of both the group 1(i) and group 2 contributions, subject to recovery
      of the group 1(i) contribution from the employee by deduction from salary."
    - No upper wage ceiling.
  - **Tax year 2026 currency**: confirmed unchanged for 2026 by (a) held 2025/2026 Tuvalu Acts and
    Subsidiary Legislation lists (`y2026/research/src/tv/r9/ilaws_acts2025.html`, `ilaws_acts2026.html`,
    `ilaws_sub2025.html`, `ilaws_sub2026.html`, fetched 2026-11-23 — no amending Act or Regulation)
    and (b) official Tuvalu National Provident Fund pages fetched 2026-12-04:
    `https://tnpf.tv/corporate/tnpf-legislations` (lists TNPF Act 1984 amended 2020 & 2021 and TNPF
    Contribution Regulations 1984 amended 2008 & 2021) and `https://tnpf.tv/members/become-a-member`
    ("Employee Contribution 13% / Employer Contribution 10%").
  - **Conditions**:
    - Contract of service in Tuvalu / gross earnings (`a.wages`): modelled (10 % of `a.wages`, no cap).
    - Reg 12 short-period earnings floor (`< $5.00`): modelled (`w < 5 → 0`).
    - Reg 2(1)-(2) monthly rounding to nearest `$0.10` (`$0.05` or less disregarded): not separately
      modelled on annual whole-AUD input (`divR .down (1000 * w) BP`, matching `TvTax.Basic`'s annual
      employee 13 % calculation; equal-month rounding differs by at most `$0.60/yr`).
    - s. 12(3)-(4) & Schedule 2 Tuvalu seafarers on offshore merchant ships (10 % employee, 5 % employer
      after 12 months): not modelled.
    - s. 13(1) & Provident Fund (Exceptions) Regulations (Cap. 32.08.5: age cutoffs, domestic servants,
      overseas aid/volunteer schemes, normal monthly earnings `< $20.00`): not modelled (Exceptions
      Regulations text unreachable on `tuvalu-legislation.tv` WAF).
    - Reg 7(3) voluntary additional employer contribution (up to 3 % above compulsory rate): not modelled.
-/

namespace TvGlobal.Social
open TaxKernel TaxKernel.Global

def families : List Family := []

def absent : List Absent :=
  [{ oecd := .sscEmployer, why := "Provident Fund Act (Cap. 32.08) (employer 10 %): provident fund credited to members' accounts, non-tax (OECD); grade B" }]

def notes : List String := []

def unsupported (_ : List String) (_ : CanonGlobal) : List String := []

/-- Provident Fund (Contributions) Regulations (Cap. 32.08.4) Schedule 1 para 2: Group 2 (employer)
    compulsory rate is 10 % of gross earnings (1000 basis points), in force for tax year 2026. -/
def pfEmployerRate : Int := 1000

/-- Provident Fund (Contributions) Regulations (Cap. 32.08.4) Reg 12: no liability if earnings are
    less than $5.00. -/
def pfMinEarnings : Int := 5

/-- Annual employer National Provident Fund contribution in whole AUD (10 % of gross wages if at least
    $5, no upper ceiling; rounded down to match `TvTax.person`). -/
def pfEmployerYear (w : Int) : Int :=
  if w < pfMinEarnings then 0 else divR .down (pfEmployerRate * w) BP

private def pfEmployerStatute26 : String :=
  "Provident Fund Act (Cap. 32.08, 2022 Rev. Ed.) s. 12(1)-(2), (6) and Provident Fund (Contributions) Regulations (Cap. 32.08.4, 2022 Rev. Ed., amended through LN 8/2021; confirmed unchanged for 2026) regs 1(2), 2(1)-(2), 12 and Schedule 1 para 2: Group 2 (employer) contribution 10 % of employee's gross earnings; no upper wage ceiling; exempt if earnings < $5.00"

/-- Tax year 2026: compulsory employer National Provident Fund contribution (10 %, OECD 2200). -/
def family26 : Family :=
  { name := "2200 employer social contributions", covers := [.sscEmployer],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      g.household.adults.zipIdx.filterMap fun (a, k) =>
        if a.wages ≥ pfMinEarnings then
          some (charge .sscEmployer "National Provident Fund (employer 10 %)" a.wages pos
            pfEmployerYear (event := s!"adult {k + 1}")
            (level := .social) (bearer := .employer) (statute := pfEmployerStatute26))
        else none }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard absent.length == 1
#guard pfEmployerYear 0 == 0
#guard pfEmployerYear 4 == 0
#guard pfEmployerYear 5 == 0
#guard pfEmployerYear 10 == 1
#guard pfEmployerYear 7000 == 700
#guard pfEmployerYear 14000 == 1400
#guard pfEmployerYear 28000 == 2800
#guard pfEmployerYear 70000 == 7000
#guard (family26.run [] { id := "t1", household := { id := "t1", adults := [{ age := 40, wages := 14000 }] } } []).map (·.due) == [1400]
#guard (family26.run [] { id := "t2", household := { id := "t2", adults := [{ age := 40, wages := 14000 }, { age := 38, wages := 7000 }] } } []).map (·.due) == [1400, 700]
#guard (family26.run [] { id := "t0", household := { id := "t0", adults := [{ age := 40, wages := 4 }] } } []).map (·.due) == []
#guard (family26.run [] { id := "c1", entity := .company, household := { id := "c1", adults := [{ age := 40, wages := 14000 }] } } []).map (·.due) == []

end TvGlobal.Social
