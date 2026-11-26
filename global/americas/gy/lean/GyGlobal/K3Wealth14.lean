import TaxKernel.Global2

/-!
# GY 14: Property tax on net property (companies) (4200), generated (2026-11-23)

Kind `brackets_on_base`, input `wealth`. PwC WWTS Guyana corporate other taxes, 15.7.2025 (archive) and 2.6.2026.
2025: PwC WWTS Guyana corporate other taxes, reviewed 15.7.2025 (copy of 10.9.2025) and 2.6.2026: the same table for companies, payable on 30 April on net property at the end of the year: first GYD 40 million 0 %, next 20 million 0.5 %, remainder 0.75 %. Budget 2026 measures (R9) do not touch it.
2026: PwC WWTS Guyana corporate other taxes, reviewed 15.7.2025 (copy of 10.9.2025) and 2.6.2026: the same table for companies, payable on 30 April on net property at the end of the year: first GYD 40 million 0 %, next 20 million 0.5 %, remainder 0.75 %. Budget 2026 measures (R9) do not touch it.
Parameters:
* company property tax on net property (GYD bands): [[40000000, 0], [60000000, '0.5'], [-1, '0.75']] (2025) -> [[40000000, 0], [60000000, '0.5'], [-1, '0.75']] (2026); Property Tax Act Cap. 81:21 First Schedule (companies)

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace GyGlobal.K3Wealth14
open TaxKernel TaxKernel.Global

def name : String := "4200 Property tax on net property (companies) (K3)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def levies25 : List WealthLevy :=
  [{ oecd := .wealth, tax := "Property tax on net property (companies)", rate := { bands := [{ upTo := 40000000 }, { upTo := 60000000, rateNum := 2 }, { rateNum := 3 }], rateDen := 400 }, entity := some .company, statute := "Property Tax Act Cap. 81:21 First Schedule (companies): first GYD 40,000,000 nil, next 20,000,000 at 0.5 %, remainder at 0.75 % of the net property at the end of the year" }]
def levies26 : List WealthLevy :=
  [{ oecd := .wealth, tax := "Property tax on net property (companies)", rate := { bands := [{ upTo := 40000000 }, { upTo := 60000000, rateNum := 2 }, { rateNum := 3 }], rateDen := 400 }, entity := some .company, statute := "Property Tax Act Cap. 81:21 First Schedule (companies): first GYD 40,000,000 nil, next 20,000,000 at 0.5 %, remainder at 0.75 % of the net property at the end of the year" }]

def family25 : Family := wealthLevyFamily name levies25
def family26 : Family := wealthLevyFamily name levies26
def notes25 (g : CanonGlobal) : List String := wealthLevyNotes levies25 g
def notes26 (g : CanonGlobal) : List String := wealthLevyNotes levies26 g

#guard dues family25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"turnover\":50000000,\"profit\":5000000},\"netWealth\":{\"net\":0}}") == [0]
#guard dues family25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"turnover\":50000000,\"profit\":5000000},\"netWealth\":{\"net\":40000000}}") == [0]
#guard dues family25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"turnover\":50000000,\"profit\":5000000},\"netWealth\":{\"net\":41000000}}") == [5000]
#guard dues family25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"turnover\":50000000,\"profit\":5000000},\"netWealth\":{\"net\":60000000}}") == [100000]
#guard dues family25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"turnover\":50000000,\"profit\":5000000},\"netWealth\":{\"net\":61000000}}") == [107500]
#guard dues family25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"turnover\":50000000,\"profit\":5000000},\"netWealth\":{\"net\":100000000}}") == [400000]
#guard dues family25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"turnover\":50000000,\"profit\":5000000},\"netWealth\":{\"net\":-500000}}") == [0]
#guard dues family25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"turnover\":50000000,\"profit\":5000000},\"netWealth\":{\"assets\":105000000,\"liabilities\":5000000}}") == [400000]
#guard dues family25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"turnover\":50000000,\"profit\":5000000}}") == []
#guard (notes25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"turnover\":50000000,\"profit\":5000000}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"turnover\":50000000,\"profit\":5000000},\"netWealth\":{\"net\":0}}") == [0]
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"turnover\":50000000,\"profit\":5000000},\"netWealth\":{\"net\":40000000}}") == [0]
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"turnover\":50000000,\"profit\":5000000},\"netWealth\":{\"net\":41000000}}") == [5000]
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"turnover\":50000000,\"profit\":5000000},\"netWealth\":{\"net\":60000000}}") == [100000]
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"turnover\":50000000,\"profit\":5000000},\"netWealth\":{\"net\":61000000}}") == [107500]
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"turnover\":50000000,\"profit\":5000000},\"netWealth\":{\"net\":100000000}}") == [400000]
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"turnover\":50000000,\"profit\":5000000},\"netWealth\":{\"net\":-500000}}") == [0]
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"turnover\":50000000,\"profit\":5000000},\"netWealth\":{\"assets\":105000000,\"liabilities\":5000000}}") == [400000]
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"turnover\":50000000,\"profit\":5000000}}") == []
#guard (notes26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"turnover\":50000000,\"profit\":5000000}}")).length ≥ 1

end GyGlobal.K3Wealth14
