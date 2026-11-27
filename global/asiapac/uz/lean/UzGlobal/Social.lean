import UzGlobal.Pit

/-!
# Uzbekistan 2025: social tax (3000/2200) and funded-pension contribution (1200/sscEmployee)

(B.) Tax Code (ЗРУ-599) art. 405: social tax 12 % of the wage bill (budget organisations 25 %), booked as an
employer social contribution (2200).

(C.) Tax Code art. 385 part 7 (lex.uz lact_id=4674893, text as of 01.01.2025): "Исчисленная сумма налога
уменьшается на сумму обязательных ежемесячных взносов на индивидуальные накопительные пенсионные счета
физических лиц, начисленных в порядке, установленном законодательством." — the computed PIT is reduced by the
obligatory monthly contributions to the individual funded pension accounts of natural persons.  The contribution
rate is set annually by the Cabinet of Ministers (Law 702-II art. 10, lex.uz lact_id=700453): "Размер обязательных
накопительных пенсионных взносов … устанавливается Кабинетом Министров Республики Узбекистан ежегодно при
формировании Государственного бюджета."  The rate for 2025 is 0.1 % (10 bp) of wages as confirmed by the Genix
ERP payroll reference (git 42e6e146a5a9, 2026-08-15).  The contribution is booked as a separate employee line
(sscEmployee / OECD 2100); the PIT model (UzTax/Basic.lean) passes employeeSocial := 0 from the 1.x layer, so
only the family contribution below is added.
-/

namespace UzGlobal.Social
open TaxKernel TaxKernel.Global

def fam0 : Family :=
  { name := "2200 employer social contributions", covers := [.sscEmployer],
    run := fun _ g _ => if g.entity == .company then [] else
      ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        charge .sscEmployer "Социальный налог (12 %)" a.wages pos (fun b => divR .down (1200 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "Tax Code art. 405")) }

/-- Obligatory funded-pension contribution (0.1 % of wages) credited against PIT under Tax Code art. 385 part 7
and Law 702-II art. 10; rate 10 bp set for 2025 by Cabinet of Ministers at State Budget formation.
Applies to employees with wages > 0; not applicable to company entities. -/
def fam1 : Family :=
  { name := "1200 funded-pension employee contribution (0.1 %)", covers := [.sscEmployee],
    run := fun _ g _ => if g.entity == .company then [] else
      ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        charge .sscEmployee "Накопительный пенсионный взнос (0,1 %)" a.wages pos (fun b => divR .down (10 * b) BP) (event := s!"adult {k + 1}") (level := .social) (statute := "Tax Code art. 385 ч. 7; Закон 702-II ст. 10")) }

def families : List Family := [fam0, fam1]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (_ : CanonGlobal) : List String := []

#guard (fam0.run [] { id := "t", household := { id := "t", adults := [{ wages := 100000 }] } } []).map (·.due) == [12000]
#guard (fam1.run [] { id := "t", household := { id := "t", adults := [{ wages := 100000 }] } } []).map (·.due) == [100]

end UzGlobal.Social
