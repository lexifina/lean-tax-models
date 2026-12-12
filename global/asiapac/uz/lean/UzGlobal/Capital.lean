import UzGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Uzbekistan 2025-2026: income tax on dividends (1100)

Source: Tax Code of the Republic of Uzbekistan (ZRU-599), lex.uz version in force 2025-01-01
(`lex_tc_ru_on20250101.txt`) and consolidated 2026 text (`lex_tc_ru_current.txt`, unchanged for arts. 368, 375, 381, 393):
* **art. 368 (1) (1)**: resident individuals are taxed on worldwide income ("от источников в Республике Узбекистан и за ее пределами — для физических лиц — резидентов Республики Узбекистан"); non-residents only on Uzbek-source income (item 2).
* **art. 375 (2)**, **art. 381 (2)**: "Доходы, в виде дивидендов и процентов облагаются налогом по налоговой ставке 5 процентов."
* **art. 387 (1) (3)**, **art. 393 (1)**: taxed at 5 % whether withheld by a domestic tax agent or declared on foreign-source dividends.
-/

namespace UzGlobal.Capital
open TaxKernel TaxKernel.Global

def isResidentHh (g : CanonGlobal) : Bool :=
  let as := TaxKernel.K.«adults».arr g.household.raw
  as.isEmpty || as.any (fun a => TaxKernel.K.«taxResident».bool a true)

def fam0 : Family :=
  { name := "1100 capital income (final/schedular)", covers := [.pit],
    run := fun _ g _ => if g.entity == .company then [] else
      let res := isResidentHh g
      ((g.incomes.zipIdx.filter fun (i, _) => i.kind == .dividend && (res || !i.foreign)).map fun (i, k) =>
        charge .pit "Налог на доходы с дивидендов (5 %)" i.amount pos (fun b => divR .down (500 * b) BP)
          (event := s!"income {k + 1}") (level := .central)
          (statute := "Tax Code arts. 368(1), 375(2), 381(2), 387, 393 (5 %)")) }

def families : List Family := [fam0]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (_ : CanonGlobal) : List String := []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fam0.run [] { id := "t", household := { id := "t" }, incomes := [{ kind := .dividend, amount := 100000 }] } []).map (·.due) == [5000]
#guard (fam0.run [] { id := "t", household := { id := "t" }, incomes := [{ kind := .dividend, amount := 100000, foreign := true }] } []).map (·.due) == [5000]

end UzGlobal.Capital
