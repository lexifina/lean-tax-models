import UzGlobal.Pit

/-!
# Uzbekistan 2025: social tax (3000/2200)

(B.) Tax Code (ЗРУ-599) art. 405: social tax 12 % of the wage bill (budget organisations 25 %), booked as an
employer social contribution (2200).

The obligatory funded-pension employee contribution (0.1 % of wages, OECD 2100 / sscEmployee) is computed in
UzTax/Basic.lean (art. 385 part 7; Law 702-II art. 10) and passes through the 1.x employeeSocial output field
into the 2.0 legacyCharges layer; it is NOT added again here to avoid double-counting.
-/

namespace UzGlobal.Social
open TaxKernel TaxKernel.Global

def fam0 : Family :=
  { name := "2200 employer social contributions", covers := [.sscEmployer],
    run := fun _ g _ => if g.entity == .company then [] else
      ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        charge .sscEmployer "Социальный налог (12 %)" a.wages pos (fun b => divR .down (1200 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "Tax Code art. 405")) }

def families : List Family := [fam0]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (_ : CanonGlobal) : List String := []

#guard (fam0.run [] { id := "t", household := { id := "t", adults := [{ wages := 100000 }] } } []).map (·.due) == [12000]

end UzGlobal.Social
