import TaxKernel.Global2

/-!
# MY 13: SOCSO Non-Employment Injury Scheme (employee) (2200), generated (2026-11-23)

Kind `flat_on_base`, input `attr`. (2026-11-23): Vialto (borne by employees), The Star 10.7.2026 (Cabinet 8.7.2026).
2025: not levied in 2025 (the NIS starts on 1.6.2026)
2026: RW2: the Non-Employment Injury Scheme (Lindung 24 Jam, from 1.6.2026) is borne by the EMPLOYEE, deducted by the employer and remitted (Vialto: "Contributions are fully borne by employees"); 0.75 % in the first two years, 1.00 % next three, 1.25 % from year six, wage ceiling MYR 6,000. Not an employer cost. Cabinet decided on 8.7.2026 to make it optional for Malaysian employees (opt-out by declaration), mandatory for foreign workers (The Star 10.7.2026): from 13.7.2026 contributions for locals are voluntary. The model should treat the 0.75 % as an employee deduction, mandatory for foreign workers only after July 2026.
Parameters:
* NIS employee rate and scope: None (2025) -> 0.75 % to RM 6,000 a month from 1.6.2026; from 13.7.2026 foreign workers only (optional for nationals) (2026, from 2026-06-01); SOCSO NIS (Lindung 24 Jam); Cabinet decision 8.7.2026

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace MyGlobal.K4Attr13
open TaxKernel TaxKernel.Global

def name : String := "2100 SOCSO Non-Employment Injury Scheme (employee) (K4)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def family25 : Family := { name := name, covers := [], run := fun _ _ _ => [] }
def notes25 (_ : CanonGlobal) : List String := []

def levies26 : List WageAttrLevy :=
  [{ oecd := .sscEmployee, tax := "SOCSO Non-Employment Injury Scheme (employee)", rateNum := 75, rateDen := 10000, cap := 72000, validFrom := "2026-06-01", validTo := "2026-07-13", statute := "Employees' Social Security Act 1969 as extended by the Non-Employment Injury Scheme (Lindung 24 Jam) from 1.6.2026: 0.75 % of the employee's monthly wages up to RM 6,000 (contribution table: at most RM 44.65 a month), deducted by the employer; every employee to 12.7.2026" },
   { oecd := .sscEmployee, tax := "SOCSO Non-Employment Injury Scheme (employee)", rateNum := 75, rateDen := 10000, cap := 72000, conds := [.national false], country := "MY", validFrom := "2026-07-13", statute := "Employees' Social Security Act 1969 as extended by the Non-Employment Injury Scheme (Lindung 24 Jam) from 1.6.2026: 0.75 % of the employee's monthly wages up to RM 6,000 (contribution table: at most RM 44.65 a month), deducted by the employer; mandatory for foreign workers from 13.7.2026 (Cabinet decision of 8.7.2026)" },
   { oecd := .sscEmployee, tax := "SOCSO Non-Employment Injury Scheme (employee)", rateNum := 75, rateDen := 10000, cap := 72000, conds := [.national true], country := "MY", validFrom := "2026-07-13", unpriced := some "optional for Malaysian employees from 13.7.2026 (opt-out by declaration: not an input)", statute := "Employees' Social Security Act 1969 as extended by the Non-Employment Injury Scheme (Lindung 24 Jam) from 1.6.2026: 0.75 % of the employee's monthly wages up to RM 6,000 (contribution table: at most RM 44.65 a month), deducted by the employer" }]

def family26 : Family := { wageAttrFamily name levies26 with name := name }
def notes26 (g : CanonGlobal) : List String := wageAttrNotes levies26 g

#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40,\"wages\":120000,\"national\":false}]},\"date\":\"2026-08-01\"}") == [540]
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40,\"wages\":120000,\"nationality\":\"ID\"}]},\"date\":\"2026-08-01\"}") == [540]
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40,\"wages\":40000,\"national\":false}]},\"date\":\"2026-08-01\"}") == [300]
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40,\"wages\":120000,\"national\":true}]},\"date\":\"2026-08-01\"}") == []
#guard (notes26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40,\"wages\":120000,\"national\":true}]},\"date\":\"2026-08-01\"}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40,\"wages\":120000}]},\"date\":\"2026-08-01\"}") == []
#guard (notes26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40,\"wages\":120000}]},\"date\":\"2026-08-01\"}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40,\"wages\":120000}]},\"date\":\"2026-06-15\"}") == [540]
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40,\"wages\":120000,\"national\":false}]},\"date\":\"2026-03-01\"}") == []
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40,\"wages\":120000,\"national\":false}]}}") == [62, 254]
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40,\"wages\":120000}]}}") == [62]
#guard (notes26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40,\"wages\":120000}]}}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40,\"wages\":120000,\"national\":false}]},\"date\":\"2025-08-01\"}") == []
#guard dues family25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]}}") == []
#guard dues family25 (gl "{\"id\":\"k4c\",\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":2025,\"company\":{\"turnover\":1000000,\"profit\":100000}}") == []
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]}}") == []
#guard dues family26 (gl "{\"id\":\"k4c\",\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":2026,\"company\":{\"turnover\":1000000,\"profit\":100000}}") == []

end MyGlobal.K4Attr13
