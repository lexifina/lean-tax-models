import TaxKernel.Global2

/-!
# BB 7: Land tax (improved value) (4100), generated (2026-11-23)

Kind `brackets_on_base`, input `property`. (2026-11-23): BRA / Ministry of Finance release 24.8.2026; PwC WWTS Barbados other taxes (22.9.2025 and 9.10.2026).
2025: BRA/MoF release 24.8.2026 read: "widening of the zero per cent tax band from $300,000 to $400,000"; correct 2026-27 residential bands 0 % to 400,000, 0.1 % to 550,000, 0.7 % to 950,000, 1 % above, on improved value (reissue date 31.8.2026; bills for 2026-27 issued 15.7.2026, land-tax year from 1.4.2026). BRA FAQ "previous land tax rates" is the 2019-20 table (0 % to 150,000, 0.1 % to 450,000, 0.7 % to 850,000, 1 % above): the model's 2025 table is that old table, but the zero band in 2025 was already BBD 300,000 (the release; Deloitte Jan 2026 prints 300,000; web summaries of the 2022 budget give 300,000 from 1.4.2023, text not read). The 2025 bands above the zero band are not read (assumed 0.1 % to 450,000, 0.7 % to 850,000 as 2019-20, unverified). The change date 300,000 to 400,000: land-tax year 2026-27 (1.4.2026); legal instrument not found.
2026: BRA/MoF release 24.8.2026 read: "widening of the zero per cent tax band from $300,000 to $400,000"; correct 2026-27 residential bands 0 % to 400,000, 0.1 % to 550,000, 0.7 % to 950,000, 1 % above, on improved value (reissue date 31.8.2026; bills for 2026-27 issued 15.7.2026, land-tax year from 1.4.2026). BRA FAQ "previous land tax rates" is the 2019-20 table (0 % to 150,000, 0.1 % to 450,000, 0.7 % to 850,000, 1 % above): the model's 2025 table is that old table, but the zero band in 2025 was already BBD 300,000 (the release; Deloitte Jan 2026 prints 300,000; web summaries of the 2022 budget give 300,000 from 1.4.2023, text not read). The 2025 bands above the zero band are not read (assumed 0.1 % to 450,000, 0.7 % to 850,000 as 2019-20, unverified). The change date 300,000 to 400,000: land-tax year 2026-27 (1.4.2026); legal instrument not found.
Parameters:
* land tax on residential improved value (BBD bands, marginal %): None (2025) -> None (2026); Land Tax Act Cap. 78A (residential rates)
* land tax on non-residential improved value: [[-1, '0.95']] (2025) -> [[-1, '0.95']] (2026); Land Tax Act Cap. 78A

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace BbGlobal.Z3Property7
open TaxKernel TaxKernel.Global

def name : String := "4100 Land tax (improved value) (Z3)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

/-- A recurrent levy that applies to lines whose event date is in `[fromDate, toDate)` (`""`: open). -/
structure DatedLevy where
  fromDate : String := ""
  toDate : String := ""
  levy : PropertyLevy

def DatedLevy.on (x : DatedLevy) (d : String) : Bool :=
  (x.fromDate == "" || !decide (d < x.fromDate)) && (x.toDate == "" || decide (d < x.toDate))

def levies25D : List DatedLevy :=
  [{ fromDate := "", toDate := "", levy := { tax := "Land tax (improved value) (residential)", base := .marketValue, conds := [.use [.residential]], unpriced := some "the 2025 residential bands above the BBD 300,000 zero band are not read", statute := "Land Tax Act Cap. 78A, residential and other rates on the improved value (PwC WWTS Barbados other taxes; BRA / Ministry of Finance release 24.8.2026)" } },
   { fromDate := "", toDate := "", levy := { tax := "Land tax (improved value) (non-residential)", base := .marketValue, conds := [.use [.commercial, .industrial]], rate := { bands := [{ rateNum := 19 }], rateDen := 2000 }, statute := "Land Tax Act Cap. 78A, residential and other rates on the improved value (PwC WWTS Barbados other taxes; BRA / Ministry of Finance release 24.8.2026) (buildings other than a residence: 0.95 % of the improved value)" } }]
def levies26D : List DatedLevy :=
  [{ fromDate := "", toDate := "2026-04-01", levy := { tax := "Land tax (improved value) (residential)", base := .marketValue, conds := [.use [.residential]], unpriced := some "the residential bands above the BBD 300,000 zero band for land-tax year 2025-26 are not read", statute := "Land Tax Act Cap. 78A, residential and other rates on the improved value (PwC WWTS Barbados other taxes; BRA / Ministry of Finance release 24.8.2026)" } },
   { fromDate := "2026-04-01", toDate := "", levy := { tax := "Land tax (improved value) (residential)", base := .marketValue, conds := [.use [.residential]], rate := { bands := [{ upTo := 400000 }, { upTo := 550000, rateNum := 1 }, { upTo := 950000, rateNum := 7 }, { rateNum := 10 }], rateDen := 1000 }, statute := "Land Tax Act Cap. 78A, residential and other rates on the improved value (PwC WWTS Barbados other taxes; BRA / Ministry of Finance release 24.8.2026) (from 1.4.2026: nil to BBD 400,000, 0.10 % to 550,000, 0.70 % to 950,000, 1 % above)" } },
   { fromDate := "", toDate := "", levy := { tax := "Land tax (improved value) (non-residential)", base := .marketValue, conds := [.use [.commercial, .industrial]], rate := { bands := [{ rateNum := 19 }], rateDen := 2000 }, statute := "Land Tax Act Cap. 78A, residential and other rates on the improved value (PwC WWTS Barbados other taxes; BRA / Ministry of Finance release 24.8.2026) (buildings other than a residence: 0.95 % of the improved value)" } }]
def levies25 : List PropertyLevy := levies25D.map (·.levy)
def levies26 : List PropertyLevy := levies26D.map (·.levy)
def transfers25 : List TransferLevy :=
  []
def transfers26 : List TransferLevy :=
  []

def levies25At (d : String) : List PropertyLevy := (levies25D.filter (·.on d)).map (·.levy)
def levies26At (d : String) : List PropertyLevy := (levies26D.filter (·.on d)).map (·.levy)
def family25 : Family := { name := name, covers := [.propertyRecurrent], run := fun _ g _ => propertyLevyCharges (levies25At (eventDate g)) transfers25 g }
def family26 : Family := { name := name, covers := [.propertyRecurrent], run := fun _ g _ => propertyLevyCharges (levies26At (eventDate g)) transfers26 g }
def notes25 (g : CanonGlobal) : List String := propertyLevyNotes (levies25At (eventDate g)) transfers25 g
def notes26 (g : CanonGlobal) : List String := propertyLevyNotes (levies26At (eventDate g)) transfers26 g

#guard dues family25 (gl "{\"id\":\"z3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-01-15\",\"household\":{\"id\":\"z3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"marketValue\":1000000,\"use\":\"residential\"}}") == []
#guard (notes25 (gl "{\"id\":\"z3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-01-15\",\"household\":{\"id\":\"z3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"marketValue\":1000000,\"use\":\"residential\"}}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"z3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"marketValue\":1000000,\"use\":\"residential\"}}") == []
#guard dues family25 (gl "{\"id\":\"z3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"marketValue\":1000000,\"use\":\"commercial\"}}") == [9500]
#guard dues family25 (gl "{\"id\":\"z3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"marketValue\":1000000,\"use\":\"commercial\"}}") == [9500]
#guard dues family25 (gl "{\"id\":\"z3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"z3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"z3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-01-15\",\"household\":{\"id\":\"z3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"marketValue\":1000000,\"use\":\"residential\"}}") == []
#guard (notes26 (gl "{\"id\":\"z3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-01-15\",\"household\":{\"id\":\"z3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"marketValue\":1000000,\"use\":\"residential\"}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"z3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"marketValue\":1000000,\"use\":\"residential\"}}") == [3450]
#guard dues family26 (gl "{\"id\":\"z3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-03-31\",\"household\":{\"id\":\"z3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"marketValue\":1000000,\"use\":\"residential\"}}") == []
#guard dues family26 (gl "{\"id\":\"z3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-04-01\",\"household\":{\"id\":\"z3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"marketValue\":1000000,\"use\":\"residential\"}}") == [3450]
#guard dues family26 (gl "{\"id\":\"z3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"marketValue\":1000000,\"use\":\"residential\"}}") == [3450]
#guard dues family26 (gl "{\"id\":\"z3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"marketValue\":1000000,\"use\":\"commercial\"}}") == [9500]
#guard dues family26 (gl "{\"id\":\"z3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"marketValue\":1000000,\"use\":\"commercial\"}}") == [9500]
#guard dues family26 (gl "{\"id\":\"z3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"z3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1

end BbGlobal.Z3Property7
