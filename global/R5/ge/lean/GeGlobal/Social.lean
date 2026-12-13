import TaxKernel.Global
import R5Common
import GeTax

/-!
# Georgia 2025–2026: employer funded-pension contribution (2200)

Law on Funded Pensions No. 3303-რს (2018), art. 3(2), 3(4), 3(6)(ა), held official Georgian text
(`owners/GE/sources/law3303_art3_head_04466700.md`, unchanged in 2025 and 2026):
* art. 3(4): "დაგროვებით საპენსიო სქემაში გაწევრებული დასაქმებულის საპენსიო შენატანებს აფინანსებენ დამსაქმებელი,
  დასაქმებული და სახელმწიფო..." (the employer funds contributions only for participating employees);
* art. 3(6)(ა): "საპენსიო შენატანს მისთვის გასაცემი დასაბეგრი ხელფასის 2 პროცენტის ოდენობით" (2 % of taxable salary).
Participation follows `GeTax.participantFor g.year a.age` (art. 3(2): age ≤ 66 in 2025, age ≤ 67 in 2026). No other
employer social contribution exists (Georgia abolished the social tax): heading 2200 holds only this.
-/

namespace GeGlobal
open TaxKernel TaxKernel.Global R5Common

def employerPension (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0 && GeTax.participantFor g.year a.age).map fun (a, i) =>
    charge .sscEmployer "საპენსიო შენატანი (დამსაქმებელი)" a.wages pos (fun b => divR .down (200 * b) BP)
      (event := s!"adult {i + 1}") (level := .social) (bearer := .employer)
      (statute := "Law on Funded Pensions art. 3(6)(ა) (2 %)"))
  ++ ((g.incomes.zipIdx.filter fun (inc, _) =>
      !inc.foreign && inc.kind == .wages && inc.amount > 0 &&
      GeTax.participantFor g.year ((g.household.adults.getD inc.person { age := 35 }).age)).map fun (inc, idx) =>
    charge .sscEmployer "საპენსიო შენატანი (დამსაქმებელი)" inc.amount pos (fun b => divR .down (200 * b) BP)
      (event := s!"income {idx + 1} (wages)") (level := .social) (bearer := .employer)
      (statute := "Law on Funded Pensions art. 3(6)(ა) (2 %)"))

def social : Family :=
  { name := "2200 საპენსიო შენატანი (დამსაქმებელი)", covers := [.sscEmployer],
    run := fun _ g _ => employerPension g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (employerPension { id := "t", year := 2025, household := { id := "t", year := 2025, adults := [{ age := 40, wages := 50000 }] } }).map (·.due) == [1000]
#guard (employerPension { id := "t", year := 2025, household := { id := "t", year := 2025, adults := [{ age := 67, wages := 50000 }] } }).map (·.due) == []
#guard (employerPension { id := "t", year := 2026, household := { id := "t", year := 2026, adults := [{ age := 67, wages := 50000 }] } }).map (·.due) == [1000]
#guard (employerPension { id := "t", year := 2026, household := { id := "t", year := 2026, adults := [{ age := 68, wages := 50000 }] } }).map (·.due) == []

-- provenance: statute (Law on Funded Pensions art. 3(6)(ა), employer 2 %, law/ge_gitlaw_3303_art3_20261212.txt; floor(123457*200/10000)=2469)
#guard (employerPension { id := "t", year := 2026, household := { id := "t", year := 2026, adults := [{ age := 40 }] }, incomes := [{ kind := .wages, amount := 123457 }] }).map (·.due) == [2469]

end GeGlobal
