import CaGlobal.Consumption

/-! # Canada 2026: 5121 federal tobacco and alcohol duties (builder 5, research reviewer I c2025/ca.json entry 4)

The 1.4.2025 amounts run to 31.3.2026 (the 2025 family's rules); from 1.4.2026 the indexed amounts of the CRA's
'Excise duty rates' tables: cigarettes $0.1946 a stick (CRA EDN105), spirits $14.117 per litre of absolute ethyl
alcohol (EDN104, 2 % cap), wine above 7 % $0.745 a litre (EDN104), beer above 2.5 % $37.69 per hectolitre (EDBN36).
Official secondary (grade B), Internet Archive capture 20260612011716 in y2026/c2025/src/ca/. -/

namespace CaGlobal.Y2026.Consumption
open TaxKernel TaxKernel.Global

def duty26 : List ExciseRule :=
  CaGlobal.Consumption.dutyRules ++
  [{ good := .cigarettes, name := "Federal excise duty on cigarettes", perUnitNum := 1946, perUnitDen := 10000, validFrom := "2026-04-01", statute := "Excise Act, 2001 s. 42, Sched. 1 s. 1 (indexed; CRA EDN105): $0.1946 a cigarette from 1.4.2026" },
   { good := .spirits, name := "Federal excise duty on spirits", perUnitNum := 14117, perUnitDen := 1000, onPureAlcohol := true, minAbvBp := 700, validFrom := "2026-04-01", statute := "Excise Act, 2001 s. 122, Sched. 4 (a) (indexed; CRA EDN104): $14.117 per litre of absolute ethyl alcohol from 1.4.2026" },
   { good := .wine, name := "Federal excise duty on wine", perUnitNum := 745, perUnitDen := 1000, minAbvBp := 700, validFrom := "2026-04-01", statute := "Excise Act, 2001 s. 135, Sched. 6 (b) (indexed; CRA EDN104): $0.745 a litre from 1.4.2026" },
   { good := .beer, name := "Federal excise duty on beer", perUnitNum := 3769, perUnitDen := 10000, minAbvBp := 250, validFrom := "2026-04-01", statute := "Excise Act (R.S.C. 1985, c. E-14) Schedule Part II (indexed; CRA EDBN36): $37.69 per hectolitre from 1.4.2026" }]

def dutyF26 : Family := { CaGlobal.Consumption.dutyF with run := fun _ g _ => CaGlobal.CigaretteDuty.charges duty26 g }

open CaGlobal.Consumption in
-- 200 cigarettes: 38 to 31.3.2026 (0.95391 / 5), 38.92 from 1.4.2026; 100 l of spirits at 40 %: 553 / 564.68
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dutyDue [dutyF26] (dutyG "cigarettes" 200000 0 "2026-03-31") == 38
#guard CaGlobal.Consumption.dutyDue [dutyF26] (CaGlobal.Consumption.dutyG "cigarettes" 200000 0 "2026-04-01") == 38
#guard CaGlobal.Consumption.dutyDue [dutyF26] (CaGlobal.Consumption.dutyG "spirits" 100000 4000 "2026-07-01") == 564
#guard CaGlobal.Consumption.dutyDue [dutyF26] (CaGlobal.Consumption.dutyG "spirits" 100000 4000 "2026-02-01") == 553
#guard CaGlobal.Consumption.dutyDue [dutyF26] (CaGlobal.Consumption.dutyG "wine" 100000 1200 "2026-07-01") == 74
#guard CaGlobal.Consumption.dutyDue [dutyF26] (CaGlobal.Consumption.dutyG "beer" 100000 500 "2026-07-01") == 37
#guard CaGlobal.Consumption.dutyDue [dutyF26] (CaGlobal.Consumption.dutyG "beer" 100000 500 "2026-01-01") == 36

end CaGlobal.Y2026.Consumption
