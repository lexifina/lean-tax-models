import TaxKernel.Global2

/-!
# SR 9: Huurwaardebelasting (4100), generated (2026-11-23)

Kind `table_by_class`, input `property`. Wet Huurwaardebelasting 1995 read (OCR), posted by SRIS 7.11.2025 as the text in force.
2025: Wet Huurwaardebelasting 1995 art. 5: 6 % of the rental value, at least SRD 20; art. 6: owner-occupied, 1 % of (market value - SRD 50,000); let, the annual rent (SRIS text in force, 7.11.2025; B)
2026: the same law in 2026: the 2026 budget keeps the base (revaluation of districts continues); no amending act (B)
Parameters:
* huurwaardebelasting rate and base: {'bands': [[-1, '6']], 'minimum': 20} (2025) -> {'bands': [[-1, '6']], 'minimum': 20} (2026); Wet Huurwaardebelasting 1995 (S.B. 1995 no. 108, as amended by S.B. 2002 no. 113) arts. 5, 6 lid 1
* huurwaardebelasting rate and base: {'bands': [[-1, '6']], 'minimum': 20} (2025) -> {'bands': [[-1, '6']], 'minimum': 20} (2026); Wet Huurwaardebelasting 1995 (S.B. 1995 no. 108, as amended by S.B. 2002 no. 113) arts. 5, 6 lid 2
* : None (2025) -> None (2026); 
* : None (2025) -> None (2026); 

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace SrGlobal.F1Property9
open TaxKernel TaxKernel.Global

def name : String := "4100 Huurwaardebelasting (F1)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def levies25 : List PropertyLevy :=
  [{ tax := "Huurwaardebelasting (eigen gebruik)", base := .marketValue, ratioNum := 1, ratioDen := 100, exempt := 500, conds := [.ownerOccupied true, .use [.residential, .commercial]], rate := { bands := [{ rateNum := 3 }], rateDen := 50, minimum := 20 }, statute := "Wet Huurwaardebelasting 1995 (S.B. 1995 no. 108, as amended by S.B. 2002 no. 113) art. 6 lid 1: rental value 1 % of (market value - SRD 50,000); art. 5: 6 % of it, at least SRD 20" },
   { tax := "Huurwaardebelasting (verhuurd)", base := .rentalValue, conds := [.ownerOccupied false, .use [.residential, .commercial]], rate := { bands := [{ rateNum := 3 }], rateDen := 50, minimum := 20 }, statute := "Wet Huurwaardebelasting 1995 (S.B. 1995 no. 108, as amended by S.B. 2002 no. 113) art. 6 lid 2: rental value the annual rent; art. 5: 6 % of it, at least SRD 20 (the 1 % floor not applied)" },
   { tax := "Huurwaardebelasting", base := .marketValue, conds := [.use [.agricultural, .industrial]], unpriced := some "the exempt uses of art. 4 (agriculture, factories and workshops) are not distinguished from taxed ones", statute := "Wet Huurwaardebelasting 1995 (S.B. 1995 no. 108, as amended by S.B. 2002 no. 113) art. 4" },
   { tax := "Huurwaardebelasting", base := .marketValue, conds := [.use [.vacant]], unpriced := some "land without buildings: its treatment was not read", statute := "Wet Huurwaardebelasting 1995 (S.B. 1995 no. 108, as amended by S.B. 2002 no. 113)" }]
def levies26 : List PropertyLevy :=
  [{ tax := "Huurwaardebelasting (eigen gebruik)", base := .marketValue, ratioNum := 1, ratioDen := 100, exempt := 500, conds := [.ownerOccupied true, .use [.residential, .commercial]], rate := { bands := [{ rateNum := 3 }], rateDen := 50, minimum := 20 }, statute := "Wet Huurwaardebelasting 1995 (S.B. 1995 no. 108, as amended by S.B. 2002 no. 113) art. 6 lid 1: rental value 1 % of (market value - SRD 50,000); art. 5: 6 % of it, at least SRD 20" },
   { tax := "Huurwaardebelasting (verhuurd)", base := .rentalValue, conds := [.ownerOccupied false, .use [.residential, .commercial]], rate := { bands := [{ rateNum := 3 }], rateDen := 50, minimum := 20 }, statute := "Wet Huurwaardebelasting 1995 (S.B. 1995 no. 108, as amended by S.B. 2002 no. 113) art. 6 lid 2: rental value the annual rent; art. 5: 6 % of it, at least SRD 20 (the 1 % floor not applied)" },
   { tax := "Huurwaardebelasting", base := .marketValue, conds := [.use [.agricultural, .industrial]], unpriced := some "the exempt uses of art. 4 (agriculture, factories and workshops) are not distinguished from taxed ones", statute := "Wet Huurwaardebelasting 1995 (S.B. 1995 no. 108, as amended by S.B. 2002 no. 113) art. 4" },
   { tax := "Huurwaardebelasting", base := .marketValue, conds := [.use [.vacant]], unpriced := some "land without buildings: its treatment was not read", statute := "Wet Huurwaardebelasting 1995 (S.B. 1995 no. 108, as amended by S.B. 2002 no. 113)" }]
def transfers25 : List TransferLevy :=
  []
def transfers26 : List TransferLevy :=
  []

def family25 : Family := propertyLevyFamily name levies25 transfers25
def family26 : Family := propertyLevyFamily name levies26 transfers26
def notes25 (g : CanonGlobal) : List String := propertyLevyNotes levies25 transfers25 g
def notes26 (g : CanonGlobal) : List String := propertyLevyNotes levies26 transfers26 g

#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"marketValue\":1000000,\"ownerOccupied\":true,\"use\":\"residential\"}}") == [570]
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"rentalValue\":1000000,\"ownerOccupied\":false,\"use\":\"residential\"}}") == [60000]
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"marketValue\":1000000,\"use\":\"agricultural\"}}") == []
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"marketValue\":1000000,\"use\":\"vacant\"}}") == []
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"marketValue\":1000000,\"ownerOccupied\":true,\"use\":\"residential\"}}") == [570]
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"rentalValue\":1000000,\"ownerOccupied\":false,\"use\":\"residential\"}}") == [60000]
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"marketValue\":1000000,\"use\":\"agricultural\"}}") == []
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"marketValue\":1000000,\"use\":\"vacant\"}}") == []
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1

end SrGlobal.F1Property9
