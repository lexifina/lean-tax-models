import TaxKernel.Global2

/-!
# IS 6: Kílómetragjald (5200), generated (2026-11-23)

Kind `table_by_class`, input `km`. (PwC 22.6.2026); rates: skatturinn.is Kílómetragjald (K3 23.11.2026).
2025: Skatturinn (official, fetched 23.11.2026): kílómetragjald in 2025 on electric and hydrogen cars 6 kr a km and plug-in hybrids 2 kr a km (lög 101/2023); other vehicles paid none (fuel excise instead) (B)
2026: PwC 22.6.2026 and Skatturinn (official, 23.11.2026): from 1.1.2026 the kilometre charge applies to every registered vehicle whatever its energy source, by permitted total weight (6,95 kr to 3,5 t ... 13,18 kr to 10 t, heavier vehicles with axle caps), motorcycles 4,15 kr (B)
Parameters:
* kilometre charge 2025, electric and hydrogen cars (kr per km): 6 (2025) -> None (2026, from 2026-01-01); lög nr. 101/2023
* kilometre charge 2025, plug-in hybrid cars (kr per km): 2 (2025) -> None (2026, from 2026-01-01); lög nr. 101/2023
* kilometre charge 2026, permitted total weight 0-3500 kg (kr per km): None (2025) -> 6.95 (2026, from 2026-01-01); lög um kílómetragjald á ökutæki (2025), gjaldskrá
* kilometre charge 2026, permitted total weight 3501-5000 kg (kr per km): None (2025) -> 9.85 (2026, from 2026-01-01); lög um kílómetragjald á ökutæki (2025), gjaldskrá
* kilometre charge 2026, permitted total weight 5001-6000 kg (kr per km): None (2025) -> 10.44 (2026, from 2026-01-01); lög um kílómetragjald á ökutæki (2025), gjaldskrá
* kilometre charge 2026, permitted total weight 6001-7000 kg (kr per km): None (2025) -> 11.06 (2026, from 2026-01-01); lög um kílómetragjald á ökutæki (2025), gjaldskrá
* kilometre charge 2026, permitted total weight 7001-8000 kg (kr per km): None (2025) -> 11.73 (2026, from 2026-01-01); lög um kílómetragjald á ökutæki (2025), gjaldskrá
* kilometre charge 2026, permitted total weight 8001-9000 kg (kr per km): None (2025) -> 12.43 (2026, from 2026-01-01); lög um kílómetragjald á ökutæki (2025), gjaldskrá
* kilometre charge 2026, permitted total weight 9001-10000 kg (kr per km): None (2025) -> 13.18 (2026, from 2026-01-01); lög um kílómetragjald á ökutæki (2025), gjaldskrá
* : None (2025) -> None (2026); 
* kilometre charge 2026, motorcycles (kr per km): None (2025) -> 4.15 (2026, from 2026-01-01); lög um kílómetragjald á ökutæki (2025)

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace IsGlobal.K3Km6
open TaxKernel TaxKernel.Global

def name : String := "5200 Kílómetragjald (K3)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def levies25 : List KmLevy :=
  [{ oecd := .useOfGoods, tax := "Kílómetragjald", kinds := ["car", "van", "truck", "bus"], fuels := [.electric, .hydrogen], rateNum := 6, rateDen := 1, statute := "lög nr. 101/2023 um kílómetragjald (rafmagns-, vetnis- og tengiltvinnbifreiðar); Skatturinn: \"Kílómetragjald var á árinu 2025: 6 krónur ... rafmagnsbíla og vetnisbíla. 2 krónur ... tengiltvinnbíla\": 6 kr á km" },
   { oecd := .useOfGoods, tax := "Kílómetragjald", kinds := ["car", "van", "truck", "bus"], fuels := [.pluginHybrid], rateNum := 2, rateDen := 1, statute := "lög nr. 101/2023 um kílómetragjald (rafmagns-, vetnis- og tengiltvinnbifreiðar); Skatturinn: \"Kílómetragjald var á árinu 2025: 6 krónur ... rafmagnsbíla og vetnisbíla. 2 krónur ... tengiltvinnbíla\": 2 kr á km" }]
def levies26 : List KmLevy :=
  [{ oecd := .useOfGoods, tax := "Kílómetragjald", kinds := ["car", "van", "truck", "bus"], when := [(.massKg, 0, 3500)], rateNum := 139, rateDen := 20, statute := "lög um kílómetragjald á ökutæki (þskj. 612/157), gjald eftir leyfðri heildarþyngd frá 1.1.2026 (Skatturinn, Kílómetragjald eftir þyngdarflokki): 0-3500 kg 6,95 kr á km" },
   { oecd := .useOfGoods, tax := "Kílómetragjald", kinds := ["car", "van", "truck", "bus"], when := [(.massKg, 3501, 5000)], rateNum := 197, rateDen := 20, statute := "lög um kílómetragjald á ökutæki (þskj. 612/157), gjald eftir leyfðri heildarþyngd frá 1.1.2026 (Skatturinn, Kílómetragjald eftir þyngdarflokki): 3501-5000 kg 9,85 kr á km" },
   { oecd := .useOfGoods, tax := "Kílómetragjald", kinds := ["car", "van", "truck", "bus"], when := [(.massKg, 5001, 6000)], rateNum := 261, rateDen := 25, statute := "lög um kílómetragjald á ökutæki (þskj. 612/157), gjald eftir leyfðri heildarþyngd frá 1.1.2026 (Skatturinn, Kílómetragjald eftir þyngdarflokki): 5001-6000 kg 10,44 kr á km" },
   { oecd := .useOfGoods, tax := "Kílómetragjald", kinds := ["car", "van", "truck", "bus"], when := [(.massKg, 6001, 7000)], rateNum := 553, rateDen := 50, statute := "lög um kílómetragjald á ökutæki (þskj. 612/157), gjald eftir leyfðri heildarþyngd frá 1.1.2026 (Skatturinn, Kílómetragjald eftir þyngdarflokki): 6001-7000 kg 11,06 kr á km" },
   { oecd := .useOfGoods, tax := "Kílómetragjald", kinds := ["car", "van", "truck", "bus"], when := [(.massKg, 7001, 8000)], rateNum := 1173, rateDen := 100, statute := "lög um kílómetragjald á ökutæki (þskj. 612/157), gjald eftir leyfðri heildarþyngd frá 1.1.2026 (Skatturinn, Kílómetragjald eftir þyngdarflokki): 7001-8000 kg 11,73 kr á km" },
   { oecd := .useOfGoods, tax := "Kílómetragjald", kinds := ["car", "van", "truck", "bus"], when := [(.massKg, 8001, 9000)], rateNum := 1243, rateDen := 100, statute := "lög um kílómetragjald á ökutæki (þskj. 612/157), gjald eftir leyfðri heildarþyngd frá 1.1.2026 (Skatturinn, Kílómetragjald eftir þyngdarflokki): 8001-9000 kg 12,43 kr á km" },
   { oecd := .useOfGoods, tax := "Kílómetragjald", kinds := ["car", "van", "truck", "bus"], when := [(.massKg, 9001, 10000)], rateNum := 659, rateDen := 50, statute := "lög um kílómetragjald á ökutæki (þskj. 612/157), gjald eftir leyfðri heildarþyngd frá 1.1.2026 (Skatturinn, Kílómetragjald eftir þyngdarflokki): 9001-10000 kg 13,18 kr á km" },
   { oecd := .useOfGoods, tax := "Kílómetragjald", kinds := ["car", "van", "truck", "bus"], when := [(.massKg, 10001, -1)], rateNum := 0, rateDen := 1, unpriced := some "vehicles of 10 t or more: the chargeable weight is capped by the number of axles (not an input)", statute := "lög um kílómetragjald á ökutæki (þskj. 612/157), gjald eftir leyfðri heildarþyngd frá 1.1.2026 (Skatturinn, Kílómetragjald eftir þyngdarflokki): 10.001 kg og yfir" },
   { oecd := .useOfGoods, tax := "Kílómetragjald", kinds := ["motorcycle"], rateNum := 83, rateDen := 20, statute := "lög um kílómetragjald á ökutæki (þskj. 612/157), gjald eftir leyfðri heildarþyngd frá 1.1.2026 (Skatturinn, Kílómetragjald eftir þyngdarflokki): bifhjól 4,15 kr á km" }]

def family25 : Family := kmLevyFamily name levies25
def family26 : Family := kmLevyFamily name levies26
def notes25 (g : CanonGlobal) : List String := kmLevyNotes levies25 g
def notes26 (g : CanonGlobal) : List String := kmLevyNotes levies26 g

#guard dues family25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-06-01\",\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":1000000,\"fuel\":\"electric\",\"km\":10000,\"vehicleKind\":\"car\"}]}") == [60000]
#guard dues family25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-06-01\",\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":1000000,\"fuel\":\"electric\",\"vehicleKind\":\"car\"}]}") == []
#guard (notes25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-06-01\",\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":1000000,\"fuel\":\"electric\",\"vehicleKind\":\"car\"}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-06-01\",\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":1000000,\"fuel\":\"pluginHybrid\",\"km\":10000,\"vehicleKind\":\"car\"}]}") == [20000]
#guard dues family25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-06-01\",\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":1000000,\"fuel\":\"pluginHybrid\",\"vehicleKind\":\"car\"}]}") == []
#guard (notes25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-06-01\",\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":1000000,\"fuel\":\"pluginHybrid\",\"vehicleKind\":\"car\"}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-06-01\",\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":1000000,\"fuel\":\"petrol\",\"km\":10000,\"vehicleKind\":\"car\",\"massKg\":3500}]}") == [69500]
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-06-01\",\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":1000000,\"fuel\":\"petrol\",\"vehicleKind\":\"car\",\"massKg\":3500}]}") == []
#guard (notes26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-06-01\",\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":1000000,\"fuel\":\"petrol\",\"vehicleKind\":\"car\",\"massKg\":3500}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-06-01\",\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":1000000,\"fuel\":\"petrol\",\"km\":10000,\"vehicleKind\":\"car\",\"massKg\":5000}]}") == [98500]
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-06-01\",\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":1000000,\"fuel\":\"petrol\",\"vehicleKind\":\"car\",\"massKg\":5000}]}") == []
#guard (notes26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-06-01\",\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":1000000,\"fuel\":\"petrol\",\"vehicleKind\":\"car\",\"massKg\":5000}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-06-01\",\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":1000000,\"fuel\":\"petrol\",\"km\":10000,\"vehicleKind\":\"car\",\"massKg\":6000}]}") == [104400]
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-06-01\",\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":1000000,\"fuel\":\"petrol\",\"vehicleKind\":\"car\",\"massKg\":6000}]}") == []
#guard (notes26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-06-01\",\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":1000000,\"fuel\":\"petrol\",\"vehicleKind\":\"car\",\"massKg\":6000}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-06-01\",\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":1000000,\"fuel\":\"petrol\",\"km\":10000,\"vehicleKind\":\"car\",\"massKg\":7000}]}") == [110600]
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-06-01\",\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":1000000,\"fuel\":\"petrol\",\"vehicleKind\":\"car\",\"massKg\":7000}]}") == []
#guard (notes26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-06-01\",\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":1000000,\"fuel\":\"petrol\",\"vehicleKind\":\"car\",\"massKg\":7000}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-06-01\",\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":1000000,\"fuel\":\"petrol\",\"km\":10000,\"vehicleKind\":\"car\",\"massKg\":8000}]}") == [117300]
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-06-01\",\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":1000000,\"fuel\":\"petrol\",\"vehicleKind\":\"car\",\"massKg\":8000}]}") == []
#guard (notes26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-06-01\",\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":1000000,\"fuel\":\"petrol\",\"vehicleKind\":\"car\",\"massKg\":8000}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-06-01\",\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":1000000,\"fuel\":\"petrol\",\"km\":10000,\"vehicleKind\":\"car\",\"massKg\":9000}]}") == [124300]
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-06-01\",\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":1000000,\"fuel\":\"petrol\",\"vehicleKind\":\"car\",\"massKg\":9000}]}") == []
#guard (notes26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-06-01\",\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":1000000,\"fuel\":\"petrol\",\"vehicleKind\":\"car\",\"massKg\":9000}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-06-01\",\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":1000000,\"fuel\":\"petrol\",\"km\":10000,\"vehicleKind\":\"car\",\"massKg\":10000}]}") == [131800]
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-06-01\",\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":1000000,\"fuel\":\"petrol\",\"vehicleKind\":\"car\",\"massKg\":10000}]}") == []
#guard (notes26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-06-01\",\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":1000000,\"fuel\":\"petrol\",\"vehicleKind\":\"car\",\"massKg\":10000}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-06-01\",\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":1000000,\"fuel\":\"petrol\",\"km\":10000,\"vehicleKind\":\"motorcycle\"}]}") == [41500]
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-06-01\",\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":1000000,\"fuel\":\"petrol\",\"vehicleKind\":\"motorcycle\"}]}") == []
#guard (notes26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-06-01\",\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":1000000,\"fuel\":\"petrol\",\"vehicleKind\":\"motorcycle\"}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []

end IsGlobal.K3Km6
