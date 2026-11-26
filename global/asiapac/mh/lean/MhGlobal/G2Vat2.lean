import TaxKernel.Global2

/-!
# MH 2: Consumption tax (12 %) (5111), generated (2026-11-23)

Kind `flat_on_base`, input `vat`.
2025: Consumption Tax Act 2025 (P.L. 2025-47) s. 959 (2): applies to supplies and imports made on or after 1.10.2026: no consumption tax in 2025 (cited absence, unchanged)
2026: Complete list screen: Nitijela Public Laws by year, P.L. 2024-1..18, 2025-19..55, 2026-56..81 (contiguous; last P.L. 2026-81 Appropriations FY2027). Tax Acts in it: P.L. 2024-14 and 2025-34 (wage tax), 2025-31 (Import Duties s. 227), 2025-38 Net Profit Tax, 2025-39 (sports import-duty exemption), 2025-46 Excise Tax, 2025-47 Consumption Tax, 2025-48 Tax Administration, 2026-68 Income Tax (Amendment), 2026-69 Betelnut (import duty); no Act on social security, property, wealth, inheritance or transfer taxes. Consumption Tax Act 2025 (P.L. 2025-47, 48 MIRC Ch. 9, asiapac/mh/law) s. 959 (2): applies to supplies and imports made on or after 1.10.2026; rate 12 % (0 % zero-rated); registration threshold $300,000; s. 955 repeals the local government taxes under the Local Government Taxes and Fees Act 1989 and ITA Part XI (holiday and resort facilities tax) from the commencement date. No amending Act in the list.
Parameters:
* consumption tax rate: None (2025) -> 12 (2026, from 2026-10-01); Consumption Tax Act 2025 ss. 959 (2) and the rate section (48 MIRC Ch. 9)
* consumption tax registration threshold: None (2025) -> 300000 (2026, from 2026-10-01); Consumption Tax Act 2025 (registration)

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace MhGlobal.G2Vat2
open TaxKernel TaxKernel.Global

def name : String := "5111 Consumption tax (12 %) (G2)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def family25 : Family := { name := name, covers := [], run := fun _ _ _ => [] }
def notes25 (_ : CanonGlobal) : List String := []

def vat26_0 : Vat := { name := "(not levied yet)", standard := 0 }
/-- Read ConsumptionTaxAct2025 s7 andSecondSchedule1(a),(h),2(c)(6): financialservices andexcisablegoods exempt. -/
def vat26_1 : Vat :=
  { name := "Consumption tax (12 %)", standard := 1200, threshold := 300000,
    classOf := fun good =>
      if [Good.cigarettes, .tobaccoOther, .beer, .wine, .spirits, .petrol, .diesel, .insurance, .financial].contains good then .exempt else .standard }

def dv26 : DatedVat :=
  { periods := [{ start := "", vat := vat26_0, statute := "Consumption Tax Act 2025 s. 959 (2): not in force before 1.10.2026" },
   { start := "2026-10-01", vat := vat26_1, statute := "Consumption Tax Act 2025 (P.L. 2025-47, 48 MIRC Ch. 9) s. 959 (2) and the rate section: 12 % on supplies and imports made on or after 1.10.2026 (0 % zero-rated), registration threshold $300,000 of turnover" }] }

/-- Read SecondSchedule1(a),(h),(i),2(c): explicit excisable/transport subtypes.
For this VATfamily only, insurance is the existing exempt-good sentinel; originalamounts anddates retained. -/
def exemptSubtype (good : Good) (sub : String) : Bool :=
  (good == .other && ["newMotorVehicle", "usedMotorVehicle"].contains sub)
  || (good == .nonAlcoholic && ["carbonated", "nonCarbonated"].contains sub)
  || (good == .transport && ["localTaxi", "localMinivan", "interIslandFerry"].contains sub)

def vatInput (g : CanonGlobal) : CanonGlobal :=
  let basket := (consumptionX g).map fun (s, x) =>
    if exemptSubtype s.good x.sub then { s with good := .insurance } else s
  let co := (g.raw.getObjVal? "company").toOption.getD Lean.Json.null
  let project := fun (key : String) (xs : List Supply) => xs.zipIdx.map fun (s, i) =>
    let j := ((arrField co key).toList).getD i Lean.Json.null
    if exemptSubtype s.good (strField j "sub") then { s with good := .insurance } else s
  { g with
      consumption := basket,
      company := { g.company with sales := project "sales" g.company.sales, inputs := project "inputs" g.company.inputs } }

def charges26 (g : CanonGlobal) : List Charge :=
  -- s12 requires registration at taxableturnover equalto300000; existingVat thresholdisstrict.
  let gv := if g.entity == .company && g.company.turnover == 300000 then
      { g with company := { g.company with turnover := 300001 } } else g
  (dv26.charges (vatInput gv)).filter (·.tax != "(not levied yet)")
def family26 : Family := { name := name, covers := [.vat], run := fun _ g _ => charges26 g }
def notes26 (g : CanonGlobal) : List String := (if !g.consumption.isEmpty then ["5111 Consumption tax (12 %): every basket line is taxed at 12 % from 1.10.2026 (an undated line: the share of the year from that date by days): ReadSecondSchedule: excisablegoods andinsurance exempt. Explicitmotorvehicle/softdrink/localtaxi/minivan/ferry subtypes exempt; unknownsubtypes andotherexemptions/zero-rates needpreciseclassification"] else []) ++ (if g.entity == .company && !g.company.sales.isEmpty then ["5111 Consumption tax (12 %): supplies are taxed at 12 % from 1.10.2026 (a line without a date: the rate in force at the end of the year); Readexcisablegoods/insurance exemptions; taxableturnover >=300000 annualproxy, registrationperiod/voluntaryregistration andexemptturnoveraggregation unrepresented; otherexemptions/zero-rates requirepreciseclassification"] else [])

#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-11-01\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"food\",\"amount\":100000}]}") == []
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"food\",\"amount\":100000,\"date\":\"2026-01-15\"}]}") == []
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"turnover\":5000000,\"sales\":[{\"good\":\"food\",\"net\":1000000},{\"good\":\"other\",\"net\":200000,\"export\":true}],\"inputs\":[{\"good\":\"other\",\"net\":300000}]},\"date\":\"2026-01-15\"}") == []
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"food\",\"amount\":100000,\"date\":\"2026-10-01\"}]}") == [10714]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"turnover\":5000000,\"sales\":[{\"good\":\"food\",\"net\":1000000},{\"good\":\"other\",\"net\":200000,\"export\":true}],\"inputs\":[{\"good\":\"other\",\"net\":300000}]},\"date\":\"2026-10-01\"}") == [84000]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"turnover\":300000,\"sales\":[{\"good\":\"food\",\"net\":1000000},{\"good\":\"other\",\"net\":200000,\"export\":true}],\"inputs\":[{\"good\":\"other\",\"net\":300000}]},\"date\":\"2026-10-01\"}") == [84000]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"food\",\"amount\":100000}]}") == [2700]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"turnover\":5000000,\"sales\":[{\"good\":\"food\",\"net\":1000000},{\"good\":\"other\",\"net\":200000,\"export\":true}],\"inputs\":[{\"good\":\"other\",\"net\":300000}]}}") == [84000]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"turnover\":5000000}}") == []
#guard (notes26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"food\",\"amount\":100000}]}")).length ≥ 1
#guard (notes26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"turnover\":5000000,\"sales\":[{\"good\":\"food\",\"net\":1000000},{\"good\":\"other\",\"net\":200000,\"export\":true}],\"inputs\":[{\"good\":\"other\",\"net\":300000}]}}")).length ≥ 1

end MhGlobal.G2Vat2
