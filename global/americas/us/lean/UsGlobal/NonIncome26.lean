import UsGlobal.PayrollParams26
import UsGlobal.ExciseParams26
import UsGlobal.SalesParams26
import UsGlobal.PropertyParams26
import UsGlobal.EstateParams26
import UsGlobal.PayrollParamsHand26

/-!
# United States: the 2026 non-income parameter engines (nix plan, 30 Nov 2026)

One family per tax family, each driven by a generated parameter module whose `enabled` table holds only the states whose
worked cases match on a kept build (`uscov/nonincome/<family>/`). `States.lean` appends `families` and
`notes`; a new family is added here only.
-/

namespace UsGlobal.NonIncome26
open TaxKernel TaxKernel.Global

def families : List Family :=
  PayrollParamsHand26.families ++ ExciseParams26.families ++ SalesParams26.families ++ PropertyParams26.families
    ++ EstateParams26.families

def notes (g : CanonGlobal) : List String :=
  PayrollParams26.notes g ++ ExciseParams26.notes g ++ SalesParams26.notes g ++ PropertyParams26.notes g
    ++ EstateParams26.notes g

end UsGlobal.NonIncome26
