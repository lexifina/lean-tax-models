import TaxKernel.Global2

/-!
# YE 6: General sales tax (Law 19/2001) (5111), generated (2026-11-23)

Kind `flat_on_base`, input `vat`.
2025: General sales tax (Deloitte Yemen Highlights 2025 and 2026, both updated January): general rate 5 %, 10 % on some telecommunications and mobile communication products or services, exemptions; registration compulsory above an annual turnover of YER 50 million. The 2026 edition adds that other rates apply by nature of supply (not listed).
2026: General sales tax (Deloitte Yemen Highlights 2025 and 2026, both updated January): general rate 5 %, 10 % on some telecommunications and mobile communication products or services, exemptions; registration compulsory above an annual turnover of YER 50 million. The 2026 edition adds that other rates apply by nature of supply (not listed).
Parameters:
* general sales tax, general rate: 5 (2025) -> 5 (2026); General Sales Tax Law 19/2001
* general sales tax, telecommunications and mobile services: 10 (2025) -> 10 (2026); General Sales Tax Law 19/2001
* registration threshold (annual turnover): 50000000 (2025) -> 50000000 (2026); General Sales Tax Law 19/2001

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace YeGlobal.G2Vat6
open TaxKernel TaxKernel.Global

def name : String := "5111 General sales tax (Law 19/2001) (G2)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def vat25_0 : Vat := { name := "General sales tax (Law 19/2001)", standard := 500, reduced := 1000, classOf := fun gd => match gd with | .communication => .reduced | _ => .standard, threshold := 50000000 }

def dv25 : DatedVat :=
  { periods := [{ start := "", vat := vat25_0, statute := "General Sales Tax Law 19/2001 (Deloitte Yemen Highlights 2025 and 2026): 5 % general rate, 10 % on some telecommunications and mobile communication products or services" }] }

def charges25 (g : CanonGlobal) : List Charge := (dv25.charges g)
def family25 : Family := { name := name, covers := [.vat], run := fun _ g _ => charges25 g }
def notes25 (g : CanonGlobal) : List String := (if !g.consumption.isEmpty then ["5111 General sales tax (Law 19/2001): the exemptions of Law 19/2001 and the other rates by nature of supply that the 2026 edition mentions are not listed in the research: every basket line is taxed at 5 % (communication at 10 %, taken as the telecommunications rate)"] else []) ++ (if g.entity == .company && !g.company.sales.isEmpty then ["5111 General sales tax (Law 19/2001): supplies are taxed by good at 5 % (communication 10 %); exempt supplies and the other rates by nature of supply are not modelled"] else [])

def vat26_0 : Vat := { name := "General sales tax (Law 19/2001)", standard := 500, reduced := 1000, classOf := fun gd => match gd with | .communication => .reduced | _ => .standard, threshold := 50000000 }

def dv26 : DatedVat :=
  { periods := [{ start := "", vat := vat26_0, statute := "General Sales Tax Law 19/2001 (Deloitte Yemen Highlights 2025 and 2026): 5 % general rate, 10 % on some telecommunications and mobile communication products or services" }] }

def charges26 (g : CanonGlobal) : List Charge := (dv26.charges g)
def family26 : Family := { name := name, covers := [.vat], run := fun _ g _ => charges26 g }
def notes26 (g : CanonGlobal) : List String := (if !g.consumption.isEmpty then ["5111 General sales tax (Law 19/2001): the exemptions of Law 19/2001 and the other rates by nature of supply that the 2026 edition mentions are not listed in the research: every basket line is taxed at 5 % (communication at 10 %, taken as the telecommunications rate)"] else []) ++ (if g.entity == .company && !g.company.sales.isEmpty then ["5111 General sales tax (Law 19/2001): supplies are taxed by good at 5 % (communication 10 %); exempt supplies and the other rates by nature of supply are not modelled"] else [])

#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"food\",\"amount\":100000,\"date\":\"2025-01-15\"},{\"good\":\"communication\",\"amount\":101000,\"date\":\"2025-01-15\"}]}") == [13942]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"turnover\":100000000,\"sales\":[{\"good\":\"food\",\"net\":1000000},{\"good\":\"other\",\"net\":200000,\"export\":true},{\"good\":\"communication\",\"net\":100000}],\"inputs\":[{\"good\":\"other\",\"net\":300000}]},\"date\":\"2025-01-15\"}") == [45000]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"turnover\":50000000,\"sales\":[{\"good\":\"food\",\"net\":1000000},{\"good\":\"other\",\"net\":200000,\"export\":true},{\"good\":\"communication\",\"net\":100000}],\"inputs\":[{\"good\":\"other\",\"net\":300000}]},\"date\":\"2025-01-15\"}") == [0]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"food\",\"amount\":100000},{\"good\":\"communication\",\"amount\":101000}]}") == [13942]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"turnover\":100000000,\"sales\":[{\"good\":\"food\",\"net\":1000000},{\"good\":\"other\",\"net\":200000,\"export\":true},{\"good\":\"communication\",\"net\":100000}],\"inputs\":[{\"good\":\"other\",\"net\":300000}]}}") == [45000]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"turnover\":5000000}}") == []
#guard (notes25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"food\",\"amount\":100000},{\"good\":\"communication\",\"amount\":101000}]}")).length ≥ 1
#guard (notes25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"turnover\":100000000,\"sales\":[{\"good\":\"food\",\"net\":1000000},{\"good\":\"other\",\"net\":200000,\"export\":true},{\"good\":\"communication\",\"net\":100000}],\"inputs\":[{\"good\":\"other\",\"net\":300000}]}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"food\",\"amount\":100000,\"date\":\"2026-01-15\"},{\"good\":\"communication\",\"amount\":101000,\"date\":\"2026-01-15\"}]}") == [13942]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"turnover\":100000000,\"sales\":[{\"good\":\"food\",\"net\":1000000},{\"good\":\"other\",\"net\":200000,\"export\":true},{\"good\":\"communication\",\"net\":100000}],\"inputs\":[{\"good\":\"other\",\"net\":300000}]},\"date\":\"2026-01-15\"}") == [45000]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"turnover\":50000000,\"sales\":[{\"good\":\"food\",\"net\":1000000},{\"good\":\"other\",\"net\":200000,\"export\":true},{\"good\":\"communication\",\"net\":100000}],\"inputs\":[{\"good\":\"other\",\"net\":300000}]},\"date\":\"2026-01-15\"}") == [0]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"food\",\"amount\":100000},{\"good\":\"communication\",\"amount\":101000}]}") == [13942]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"turnover\":100000000,\"sales\":[{\"good\":\"food\",\"net\":1000000},{\"good\":\"other\",\"net\":200000,\"export\":true},{\"good\":\"communication\",\"net\":100000}],\"inputs\":[{\"good\":\"other\",\"net\":300000}]}}") == [45000]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"turnover\":5000000}}") == []
#guard (notes26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"food\",\"amount\":100000},{\"good\":\"communication\",\"amount\":101000}]}")).length ≥ 1
#guard (notes26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"turnover\":100000000,\"sales\":[{\"good\":\"food\",\"net\":1000000},{\"good\":\"other\",\"net\":200000,\"export\":true},{\"good\":\"communication\",\"net\":100000}],\"inputs\":[{\"good\":\"other\",\"net\":300000}]}}")).length ≥ 1

end YeGlobal.G2Vat6
