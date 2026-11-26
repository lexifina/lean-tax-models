import TaxKernel.Global2

/-!
# CL 10: Impuesto territorial (bienes raíces habitacionales) (4100), generated (2026-11-23)

Kind `brackets_on_base`, input `property`. (2026-11-23): SII reajustes y exenciones (1.7.2026 table; 1.1.2026 = 1.7.2026 / 1.028; 1.1.2025 FEN).
2025: RW2: both years. The exempt residential assessed value is indexed to the CPI each 1 January and 1 July (Ley 17.235 arts. 4 and 7; SII table, only the 1.7.2026 row is published now: CLP 61,711,570, tranche 220,398,431, agricultural 50,177,135). 1.1.2026 = 1.7.2026 / 1.028 = 60,030,710 (SII example text "vigente al 1 semestre 2026, es de $60.030.710"). 1.1.2025: CLP 58,040,782 (FEN document, secondary). The same CPI factor applies to the tranche and the agricultural exemption, so 1.1.2025 tranche = 214,395,361 x 58,040,782 / 60,030,710 = 207,288,476 and agricultural 48,513,838 (derived). The 1.7.2025 values were not published on the pages found (the SII page lists only 1.7.2026). Rates unchanged: 0.893 % up to the tranche, 1.042 % above (T13 on the 2022 reappraisal, SII). The reappraisal of non-agricultural property is postponed to 2027 (Ley 21.806, 5.2.2026). The earlier row had put the 1.1.2026 values in the 2025 column; corrected.
2026: RW2: both years. The exempt residential assessed value is indexed to the CPI each 1 January and 1 July (Ley 17.235 arts. 4 and 7; SII table, only the 1.7.2026 row is published now: CLP 61,711,570, tranche 220,398,431, agricultural 50,177,135). 1.1.2026 = 1.7.2026 / 1.028 = 60,030,710 (SII example text "vigente al 1 semestre 2026, es de $60.030.710"). 1.1.2025: CLP 58,040,782 (FEN document, secondary). The same CPI factor applies to the tranche and the agricultural exemption, so 1.1.2025 tranche = 214,395,361 x 58,040,782 / 60,030,710 = 207,288,476 and agricultural 48,513,838 (derived). The 1.7.2025 values were not published on the pages found (the SII page lists only 1.7.2026). Rates unchanged: 0.893 % up to the tranche, 1.042 % above (T13 on the 2022 reappraisal, SII). The reappraisal of non-agricultural property is postponed to 2027 (Ley 21.806, 5.2.2026). The earlier row had put the 1.1.2026 values in the 2025 column; corrected.
Parameters:
* residential exempt assessed value (CLP): None (2025) -> None (2026); Ley 17.235 art. 4 and 7 (semi-annual CPI indexation); SII table
* : None (2025) -> None (2026); 

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace ClGlobal.G3Property10
open TaxKernel TaxKernel.Global

def name : String := "4100 Impuesto territorial (bienes raíces habitacionales) (G3)"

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
  [{ fromDate := "", toDate := "2025-07-01", levy := { tax := "Impuesto territorial (bienes raíces habitacionales)", base := .assessedValue, conds := [.use [.residential]], rate := { bands := [{ upTo := 58040782 }, { upTo := 207288476, rateNum := 893 }, { rateNum := 1042 }], rateDen := 100000 }, statute := "Ley 17.235 arts. 4 y 7 (reajuste semestral por IPC); SII, reajuste de exenciones y tramos (1.1.2025: exempt CLP 58,040,782; tranche CLP 207,288,476)" } },
   { fromDate := "2025-07-01", toDate := "", levy := { tax := "Impuesto territorial (bienes raíces habitacionales)", base := .assessedValue, conds := [.use [.residential]], unpriced := some "the exempt amount and the tranche of 1.7.2025 (CPI-indexed) are not in the research", statute := "Ley 17.235 arts. 4 y 7 (reajuste semestral por IPC); SII, reajuste de exenciones y tramos" } },
   { fromDate := "", toDate := "", levy := { tax := "Impuesto territorial (bienes raíces habitacionales) (otros usos)", base := .assessedValue, conds := [.use [.commercial, .industrial, .agricultural, .vacant]], unpriced := some "only the residential exemption and rates are in the research (agricultural exemption CLP 48,513,838 / 50,177,135 and the rates of other uses are not)", statute := "Ley 17.235 arts. 4 y 7 (reajuste semestral por IPC); SII, reajuste de exenciones y tramos" } }]
def levies26D : List DatedLevy :=
  [{ fromDate := "", toDate := "2026-07-01", levy := { tax := "Impuesto territorial (bienes raíces habitacionales)", base := .assessedValue, conds := [.use [.residential]], rate := { bands := [{ upTo := 60030710 }, { upTo := 214395361, rateNum := 893 }, { rateNum := 1042 }], rateDen := 100000 }, statute := "Ley 17.235 arts. 4 y 7 (reajuste semestral por IPC); SII, reajuste de exenciones y tramos (1.1.2026: exempt CLP 60,030,710; tranche CLP 214,395,361)" } },
   { fromDate := "2026-07-01", toDate := "", levy := { tax := "Impuesto territorial (bienes raíces habitacionales)", base := .assessedValue, conds := [.use [.residential]], rate := { bands := [{ upTo := 61711570 }, { upTo := 220398431, rateNum := 893 }, { rateNum := 1042 }], rateDen := 100000 }, statute := "Ley 17.235 arts. 4 y 7 (reajuste semestral por IPC); SII, reajuste de exenciones y tramos (1.7.2026: exempt CLP 61,711,570; tranche CLP 220,398,431)" } },
   { fromDate := "", toDate := "", levy := { tax := "Impuesto territorial (bienes raíces habitacionales) (otros usos)", base := .assessedValue, conds := [.use [.commercial, .industrial, .agricultural, .vacant]], unpriced := some "only the residential exemption and rates are in the research (agricultural exemption CLP 48,513,838 / 50,177,135 and the rates of other uses are not)", statute := "Ley 17.235 arts. 4 y 7 (reajuste semestral por IPC); SII, reajuste de exenciones y tramos" } }]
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

#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-01-15\",\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"assessedValue\":1000000,\"use\":\"residential\"}}") == [0]
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"assessedValue\":1000000,\"use\":\"residential\"}}") == []
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-06-30\",\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"assessedValue\":1000000,\"use\":\"residential\"}}") == [0]
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"assessedValue\":1000000,\"use\":\"residential\"}}") == []
#guard (notes25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"assessedValue\":1000000,\"use\":\"residential\"}}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"assessedValue\":1000000,\"use\":\"residential\"}}") == []
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"assessedValue\":1000000,\"use\":\"commercial\"}}") == []
#guard (notes25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"assessedValue\":1000000,\"use\":\"commercial\"}}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"assessedValue\":1000000,\"use\":\"commercial\"}}") == []
#guard dues family25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-01-15\",\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"assessedValue\":1000000,\"use\":\"residential\"}}") == [0]
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"assessedValue\":1000000,\"use\":\"residential\"}}") == [0]
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-06-30\",\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"assessedValue\":1000000,\"use\":\"residential\"}}") == [0]
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"assessedValue\":1000000,\"use\":\"residential\"}}") == [0]
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"assessedValue\":1000000,\"use\":\"residential\"}}") == [0]
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"assessedValue\":1000000,\"use\":\"commercial\"}}") == []
#guard (notes26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"assessedValue\":1000000,\"use\":\"commercial\"}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"assessedValue\":1000000,\"use\":\"commercial\"}}") == []
#guard dues family26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"g3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1

end ClGlobal.G3Property10
