import RuGlobal.Pit
import RuGlobal.FamilyIds

/-!
# RU 2025: Social family not reached (grade C)

* 2200 Employer social contributions and payroll taxes (НК РФ гл. 34 (страховые взносы, единый тариф 30 %)): tried not read in the P4 pass (no dated employer rates with quotes in the 1.x model or fetched texts); would unlock: the act's 2025 employer rates and ceilings (official consolidation or the 1.x model's parameters with quotes)
-/

namespace RuGlobal.Social
open TaxKernel TaxKernel.Global

/-- 2025 fix (builder 5, research reviewer I c2025/ru.json entry 11): единый тариф страховых взносов. НК РФ ст. 425 п. 3
пп. 1 (30 % within the единая предельная величина базы), пп. 2 (15,1 % above it), ред. от 28.12.2024 (legalacts.ru
an archived copy: secondary copy of the official text, B); base 2 759 000 руб. for 2025 (Постановление Правительства РФ
от 31.10.2024 № 1457, as named by nalog.gov.ru). The reduced SME tariff (ст. 427 п. 2.1: 15 % on the monthly part above
1,5 МРОТ) needs the employer's register status: not an input. -/
def tariff (cap : Int) : Contribution :=
  { name := "Страховые взносы (единый тариф)", sched := ⟨[⟨0, 3000⟩, ⟨cap, 1510⟩]⟩, ceiling := -1 }

def st25 : String := "НК РФ ст. 425 п. 3 пп. 1-2 (30 % to the base, 15,1 % above); base 2 759 000 руб. (Постановление № 1457 от 31.10.2024)"

def employerCharges (c : Contribution) (st : String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then
    if g.company.payroll ≤ 0 then [] else
    let n : Int := max 1 (g.company.employees : Int)
    [charge .sscEmployer c.name g.company.payroll id (fun _ => n * c.amount (g.company.payroll / n)) (event := "payroll") (level := .social) (statute := st)]
  else
    (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).map fun (a, i) =>
      charge .sscEmployer c.name a.wages id (fun x => c.amount x) (event := s!"adult {i + 1}") (level := .social) (bearer := .employer) (statute := st)

/-- Tax Code art427(1)(23), (2.6), (18), introduced by 176-FZ
art2 item84; art8(2) effective 1January2025. Official presidential text:
http://kremlin.ru/acts/bank/50837 . Declared final legal status under 125-FZ
is supplied by the caller. The pre-existing 2025 annual ceiling is retained. -/
def tariff2025 (g : CanonGlobal) : Contribution :=
  if g.year == 2025 && (g.raw.getObjValAs? Bool "ruCentralReligiousEligible").toOption.getD false then
    { name := "Страховые взносы (единый тариф)", sched := ⟨[⟨0, 760⟩]⟩,
      ceiling := 2759000 }
  else tariff 2759000

def contribF : Family :=
  { name := "2200 Страховые взносы (единый тариф)", id := some RuGlobal.FamilyIds.fam2200, covers := [.sscEmployer],
    run := fun _ g _ => employerCharges (tariff2025 g) (if g.year == 2025 && (g.raw.getObjValAs? Bool "ruCentralReligiousEligible").toOption.getD false then "НК РФ ст.427 п.1 пп.23, п.2.6, п.18; 176-ФЗ ст.2 п.84, ст.8 п.2: declared qualifying religious organisation;7.6% up to existing2025ceiling,0 above" else st25) g }

def families : List Family := [contribF]

def absent : List Absent :=
  []

def notes : List String := []

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if (g.entity == .company && g.company.payroll > 0) || g.household.adults.any (fun a => 0 < a.wages) then ["2200 страховые взносы at the general tariff (30 % / 15,1 %): the SME tariff (ст. 427 п. 2.1), other reduced tariffs and the accident insurance contribution (125-ФЗ) not modelled; company payroll spread evenly over its employees"] else [])


-- 2025 fix guards (builder 5): 30 % to 2 759 000, 15,1 % above
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (tariff 2759000).amount 1000000 == 300000
#guard (tariff 2759000).amount 2759000 == 827700
#guard (tariff 2759000).amount 3000000 == 864091

end RuGlobal.Social
