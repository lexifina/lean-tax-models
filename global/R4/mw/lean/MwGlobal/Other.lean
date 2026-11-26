import R4Common

/-! # MW 2025: Other (P3-P7; generated from specs/pkgs/mw.json)

Stamp duty on conveyances or transfers on sale of any property (K3 per K100 of the consideration, charged on the purchaser) (Stamp Duties Act Cap. 43:01 s. 36 (conveyance on sale) and Schedule item 7, Schedule replaced by the Stamp Duties Order 2020 (G.N. 86 of 2020, Malawi Gazette Supplement 23 October 2020; commons.laws.africa copy via copy of 2024-08-03, page 442 read on the page image); the 2014 consolidation (MalawiLII) had K1.50 per K100. Liability: 'the purchaser or transferee' (Schedule column)): Item 7, conveyance or transfer on sale of any property: K5 to K50, K10 to K100, K20 to K150, K50 to K200; 'Exceeds K200, for every K100 and also for any fractional part of K100: K3'; persons responsible for stamping: the purchaser or transferee. -/

namespace MwGlobal
open TaxKernel TaxKernel.Global

def stampConveyance : Family :=
  R4.transferDutyFamily "Stamp duty on conveyances or transfers on sale of any property (K3 per K100 of the consideration, charged on the purchaser)" 300 [.home, .realEstate, .land] "Stamp Duties Act Cap. 43:01 s. 36 (conveyance on sale) and Schedule item 7, Schedule replaced by the Stamp Duties Order 2020 (G.N. 86 of 2020, Malawi Gazette Supplement 23 October 2020; commons.laws.africa copy via copy of 2024-08-03, page 442 read on the page image); the 2014 consolidation (MalawiLII) had K1.50 per K100. Liability: 'the purchaser or transferee' (Schedule column)"

def stampConveyanceT : CanonGlobal := { id := "h", household := { id := "h" }, purchases := [{ kind := .home, price := 1000000 }] }
#guard ((stampConveyance.run [] stampConveyanceT []).map (·.due)) == [30000]

def otherNotes (g : CanonGlobal) : List String :=
  []

end MwGlobal
