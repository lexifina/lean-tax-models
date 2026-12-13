import CaGlobal.Consumption

/-! # Canada 2026: 5121 federal tobacco and alcohol duties (builder 5, research reviewer I c2025/ca.json entry 4)

The 1.4.2025 amounts run to 31.3.2026 (the 2025 family's rules); from 1.4.2026 the indexed amounts of the CRA's
'Excise duty rates' tables: cigarettes $0.97299 per 5 cigarettes (CRA EDN105; B9 LAW_FIX 2026-12-12, was $0.1946, the tobacco-stick rate), spirits $14.117 per litre of absolute ethyl
alcohol (EDN104, 2 % cap), wine above 7 % $0.745 a litre (EDN104), beer above 2.5 % $37.69 per hectolitre (EDBN36).
Official secondary (grade B), Internet Archive capture 20260612011716 in y2026/c2025/src/ca/. -/

namespace CaGlobal.Y2026.Consumption
open TaxKernel TaxKernel.Global

def duty26 : List ExciseRule :=
  CaGlobal.Consumption.dutyRules ++
  [{ good := .cigarettes, name := "Federal excise duty on cigarettes", perUnitNum := 97299, perUnitDen := 500000, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 4 1), statute := "Excise Act, 2001 s. 42, Sched. 1 s. 1 (indexed; CRA Excise duty rates, rate effective April 1, 2026): $0.97299 per 5 cigarettes (B9 LAW_FIX 2026-12-12: was $0.1946 a cigarette, the Sched. 1 s. 2 tobacco-stick rate)" },
   { good := .spirits, name := "Federal excise duty on spirits", perUnitNum := 14117, perUnitDen := 1000, onPureAlcohol := true, minAbvBp := 700, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 4 1), statute := "Excise Act, 2001 s. 122, Sched. 4 (a) (indexed; CRA EDN104): $14.117 per litre of absolute ethyl alcohol from 1.4.2026" },
   { good := .wine, name := "Federal excise duty on wine", perUnitNum := 745, perUnitDen := 1000, minAbvBp := 700, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 4 1), statute := "Excise Act, 2001 s. 135, Sched. 6 (b) (indexed; CRA EDN104): $0.745 a litre from 1.4.2026" },
   { good := .beer, name := "Federal excise duty on beer", perUnitNum := 3769, perUnitDen := 10000, minAbvBp := 250, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 4 1), statute := "Excise Act (R.S.C. 1985, c. E-14) Schedule Part II (indexed; CRA EDBN36): $37.69 per hectolitre from 1.4.2026" }]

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

-- B9 statute tests: begin (federal duties 2026 at large quantities, wrong-number detection)
/- B9: the existing 2026 guards use 200 cigarettes and 100 litres, so the last digits of each rate round away (200 x 0.1946 and
40 x 0.97299 both give 38). Excise Act, 2001 Sched. 1 s. 1, Sched. 4 (a), Sched. 6 (b) and Excise Act Sched. Part II, as
indexed; CRA "Excise duty rates", columns "Rate effective April 1, 2026" and "April 1, 2025 to March 31, 2026" (law/
cra_excise_duty_rates_wb20260612_b9.txt): cigarettes $0.97299 (2025: $0.95391) "per 5 cigarettes", spirits above 7 % $14.117
per litre of absolute ethyl alcohol, wine above 7 % $0.745 a litre, beer above 2.5 % $37.69 per hectolitre. 1 000 000
cigarettes on 1.7.2026 -> 200 000 x 0.97299 = 194 598 (on 1.2.2026: 190 782); 1 000 000 litres on 1.7.2026: spirits at 40 %
-> 400 000 x 14.117 = 5 646 800; wine at 12 % -> 745 000; beer at 5 % -> 10 000 hl x 37.69 = 376 900. The cigarette guard
failed before the LAW_FIX of this commit (the 2026 rule charged the tobacco-stick rate $0.1946 a cigarette: 194 600). -/
-- provenance: statute (Excise Act, 2001 Sched. 1 s. 1, Sched. 4 (a), Sched. 6 (b); Excise Act Sched. Part II; CRA Excise duty rates 1.4.2026, law/cra_excise_duty_rates_wb20260612_b9.txt)
#guard CaGlobal.Consumption.dutyDue [CaGlobal.Y2026.Consumption.dutyF26] (CaGlobal.Consumption.dutyG "cigarettes" 1000000000 0 "2026-07-01") == 194598
#guard CaGlobal.Consumption.dutyDue [CaGlobal.Y2026.Consumption.dutyF26] (CaGlobal.Consumption.dutyG "cigarettes" 1000000000 0 "2026-02-01") == 190782
#guard CaGlobal.Consumption.dutyDue [CaGlobal.Y2026.Consumption.dutyF26] (CaGlobal.Consumption.dutyG "spirits" 1000000000 4000 "2026-07-01") == 5646800
#guard CaGlobal.Consumption.dutyDue [CaGlobal.Y2026.Consumption.dutyF26] (CaGlobal.Consumption.dutyG "wine" 1000000000 1200 "2026-07-01") == 745000
#guard CaGlobal.Consumption.dutyDue [CaGlobal.Y2026.Consumption.dutyF26] (CaGlobal.Consumption.dutyG "beer" 1000000000 500 "2026-07-01") == 376900
-- B9 statute tests: end
