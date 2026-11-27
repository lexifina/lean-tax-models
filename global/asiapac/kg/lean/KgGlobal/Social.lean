import KgGlobal.Pit

/-!
# Kyrgyzstan 2025: employer insurance contributions (2200)

(B.) The existing ordinary employer tariff and base remain subject to the recorded scope limits.
Tariffs Law art. 11(3): "От начисления и уплаты страховых взносов в полном объеме освобождаются все виды выплат,
начисленных в пользу работников подростков до 16 лет, принятых на работу в соответствии с Трудовым кодексом
Кыргызской Республики." Both 2025/2026: owners/KG/sources/cycle4_sources.json. The exemption uses the adult's
employmentUnderLabourCode fact; missing qualification is uncomputed. Wages must belong to the stated age period.
-/

namespace KgGlobal.Social
open TaxKernel TaxKernel.Global

def fam0 : Family :=
  { name := "2200 employer social contributions", covers := [.sscEmployer],
    run := fun _ g _ => if g.entity == .company then [] else
      ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).flatMap fun (a, k) =>
        if a.age < 16 then
          let adult := (arrField g.household.raw "adults")[k]?.getD Lean.Json.null
          if boolField adult "employmentUnderLabourCode" then
            [charge .sscEmployer "Страховые взносы работодателя (освобождение до 16 лет)" a.wages pos (fun _ => 0)
              (event := s!"adult {k + 1}") (level := .social) (bearer := .employer)
              (statute := "Tariffs Law art. 11(3): payments to employees under 16 hired under the Labour Code are exempt")]
          else []
        else
          [charge .sscEmployer "Страховые взносы (employer 17.25 %)" a.wages pos (fun b => divR .down (1725 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "Law on Tariffs of Insurance Contributions")]) }

def families : List Family := [fam0]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  let uncomputed := KgTax.uncomputedEmployeeAdults g.household
  (if g.companyOnly then [] else uncomputed.map fun k =>
    s!"2100 employee contributions on adult {k + 1}: not computed: Tariffs Law art. 11(3) requires hiring under the Labour Code; adult employmentUnderLabourCode was not stated") ++
  (if g.entity == .company then [] else uncomputed.map fun k =>
    s!"2200 employer contributions on adult {k + 1}: not computed: Tariffs Law art. 11(3) requires hiring under the Labour Code; adult employmentUnderLabourCode was not stated")

#guard (fam0.run [] { id := "t", household := { id := "t", adults := [{ wages := 100000 }] } } []).map (·.due) == [17250]

end KgGlobal.Social
