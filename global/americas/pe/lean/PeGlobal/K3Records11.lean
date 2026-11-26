import TaxKernel.Global2

/-!
# PE 11: Impuesto Selectivo al Consumo (juegos de azar y apuestas) (5120), generated (2026-11-23)

Kind `table_by_class`, input `records`. (propagation): SUNAT Apéndice IV-a (texto actualizado al 13.9.2024).
2025: entry 11: Nuevo Apéndice IV literal C a), c), d), e) (DL 1644, published 13.9.2024, in force 1.1.2025): loterías, bingos, rifas y sorteos 10 %, eventos hípicos 2 %, juegos a distancia 1 %, apuestas deportivas a distancia 1 % (SUNAT apendiceIV-a.pdf)
2026: SUNAT Apéndice IV-a fetched 22.11.2026: the same file, texto actualizado al 13.9.2024 (DL 1644): rates unchanged in 2026
Parameters:
* ISC loterías, bingos, rifas y sorteos: 10 (2025) -> 10 (2026); Apéndice IV literal C a)
* ISC eventos hípicos: 2 (2025) -> 2 (2026); Apéndice IV literal C c)
* ISC juegos a distancia: 1 (2025) -> 1 (2026); Apéndice IV literal C d) (DL 1644)
* ISC apuestas deportivas a distancia: 1 (2025) -> 1 (2026); Apéndice IV literal C e) (DL 1644)
* : None (2025) -> None (2026); 

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace PeGlobal.K3Records11
open TaxKernel TaxKernel.Global

def name : String := "5120 Impuesto Selectivo al Consumo (juegos de azar y apuestas) (K3)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def levies25 : List RecordLevy :=
  [{ list := .gambling, oecd := .goodsOther, tax := "Impuesto Selectivo al Consumo (juegos de azar y apuestas)", kinds := ["lottery", "bingo", "raffle"], conds := [.textOr "role" ["operator"] "player"], base := .field "grossRevenue", rate := { bands := [{ rateNum := 1 }], rateDen := 10 }, statute := "TUO Ley del IGV e ISC art. 56 c) (base: ingresos del mes menos premios otorgados); Nuevo Apéndice IV literal C (DL 1644) a): loterías, bingos, rifas y sorteos 10 %" },
   { list := .gambling, oecd := .goodsOther, tax := "Impuesto Selectivo al Consumo (juegos de azar y apuestas)", kinds := ["betting"], conds := [.textOr "role" ["operator"] "player", .text "class" ["horseRacing"]], base := .field "grossRevenue", rate := { bands := [{ rateNum := 1 }], rateDen := 50 }, statute := "TUO Ley del IGV e ISC art. 56 c) (base: ingresos del mes menos premios otorgados); Nuevo Apéndice IV literal C (DL 1644) c): eventos hípicos 2 %" },
   { list := .gambling, oecd := .goodsOther, tax := "Impuesto Selectivo al Consumo (juegos de azar y apuestas)", kinds := ["online"], conds := [.textOr "role" ["operator"] "player"], base := .field "grossRevenue", rate := { bands := [{ rateNum := 1 }], rateDen := 100 }, statute := "TUO Ley del IGV e ISC art. 56 c) (base: ingresos del mes menos premios otorgados); Nuevo Apéndice IV literal C (DL 1644) d): juegos a distancia 1 %" },
   { list := .gambling, oecd := .goodsOther, tax := "Impuesto Selectivo al Consumo (juegos de azar y apuestas)", kinds := ["betting"], conds := [.textOr "role" ["operator"] "player", .text "class" ["remoteSports"]], base := .field "grossRevenue", rate := { bands := [{ rateNum := 1 }], rateDen := 100 }, statute := "TUO Ley del IGV e ISC art. 56 c) (base: ingresos del mes menos premios otorgados); Nuevo Apéndice IV literal C (DL 1644) e): apuestas deportivas a distancia 1 %" },
   { list := .gambling, oecd := .goodsOther, tax := "Impuesto a los juegos de casino y máquinas tragamonedas", kinds := ["casino", "gamingMachine"], conds := [.textOr "role" ["operator"] "player"], base := .field "grossRevenue", unpriced := some "the tax on casino games and slot machines (Ley 27153) was not read", statute := "Ley 27153" }]
def levies26 : List RecordLevy :=
  [{ list := .gambling, oecd := .goodsOther, tax := "Impuesto Selectivo al Consumo (juegos de azar y apuestas)", kinds := ["lottery", "bingo", "raffle"], conds := [.textOr "role" ["operator"] "player"], base := .field "grossRevenue", rate := { bands := [{ rateNum := 1 }], rateDen := 10 }, statute := "TUO Ley del IGV e ISC art. 56 c) (base: ingresos del mes menos premios otorgados); Nuevo Apéndice IV literal C (DL 1644) a): loterías, bingos, rifas y sorteos 10 %" },
   { list := .gambling, oecd := .goodsOther, tax := "Impuesto Selectivo al Consumo (juegos de azar y apuestas)", kinds := ["betting"], conds := [.textOr "role" ["operator"] "player", .text "class" ["horseRacing"]], base := .field "grossRevenue", rate := { bands := [{ rateNum := 1 }], rateDen := 50 }, statute := "TUO Ley del IGV e ISC art. 56 c) (base: ingresos del mes menos premios otorgados); Nuevo Apéndice IV literal C (DL 1644) c): eventos hípicos 2 %" },
   { list := .gambling, oecd := .goodsOther, tax := "Impuesto Selectivo al Consumo (juegos de azar y apuestas)", kinds := ["online"], conds := [.textOr "role" ["operator"] "player"], base := .field "grossRevenue", rate := { bands := [{ rateNum := 1 }], rateDen := 100 }, statute := "TUO Ley del IGV e ISC art. 56 c) (base: ingresos del mes menos premios otorgados); Nuevo Apéndice IV literal C (DL 1644) d): juegos a distancia 1 %" },
   { list := .gambling, oecd := .goodsOther, tax := "Impuesto Selectivo al Consumo (juegos de azar y apuestas)", kinds := ["betting"], conds := [.textOr "role" ["operator"] "player", .text "class" ["remoteSports"]], base := .field "grossRevenue", rate := { bands := [{ rateNum := 1 }], rateDen := 100 }, statute := "TUO Ley del IGV e ISC art. 56 c) (base: ingresos del mes menos premios otorgados); Nuevo Apéndice IV literal C (DL 1644) e): apuestas deportivas a distancia 1 %" },
   { list := .gambling, oecd := .goodsOther, tax := "Impuesto a los juegos de casino y máquinas tragamonedas", kinds := ["casino", "gamingMachine"], conds := [.textOr "role" ["operator"] "player"], base := .field "grossRevenue", unpriced := some "the tax on casino games and slot machines (Ley 27153) was not read", statute := "Ley 27153" }]

def family25 : Family := recordLevyFamily name levies25
def family26 : Family := recordLevyFamily name levies26
def notes25 (g : CanonGlobal) : List String := recordLevyNotes levies25 g
def notes26 (g : CanonGlobal) : List String := recordLevyNotes levies26 g

#guard dues family25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"gambling\":[{\"kind\":\"lottery\",\"stakes\":3000000,\"winnings\":1000000,\"grossRevenue\":2000000,\"role\":\"operator\",\"date\":\"2025-04-01\"}]}") == [200000]
#guard dues family25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"gambling\":[{\"kind\":\"betting\",\"class\":\"horseRacing\",\"grossRevenue\":2000000,\"role\":\"operator\",\"date\":\"2025-04-01\"}]}") == [40000]
#guard dues family25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"gambling\":[{\"kind\":\"online\",\"grossRevenue\":2000000,\"role\":\"operator\",\"date\":\"2025-04-01\"}]}") == [20000]
#guard dues family25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"gambling\":[{\"kind\":\"betting\",\"class\":\"remoteSports\",\"grossRevenue\":2000000,\"role\":\"operator\",\"date\":\"2025-04-01\"}]}") == [20000]
#guard dues family25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"gambling\":[{\"kind\":\"lottery\",\"grossRevenue\":2000000,\"date\":\"2025-04-01\"}]}") == []
#guard dues family25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"gambling\":[]}") == []
#guard (notes25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"gambling\":[]}")).length == 0
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"gambling\":[{\"kind\":\"lottery\",\"stakes\":3000000,\"winnings\":1000000,\"grossRevenue\":2000000,\"role\":\"operator\",\"date\":\"2026-04-01\"}]}") == [200000]
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"gambling\":[{\"kind\":\"betting\",\"class\":\"horseRacing\",\"grossRevenue\":2000000,\"role\":\"operator\",\"date\":\"2026-04-01\"}]}") == [40000]
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"gambling\":[{\"kind\":\"online\",\"grossRevenue\":2000000,\"role\":\"operator\",\"date\":\"2026-04-01\"}]}") == [20000]
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"gambling\":[{\"kind\":\"betting\",\"class\":\"remoteSports\",\"grossRevenue\":2000000,\"role\":\"operator\",\"date\":\"2026-04-01\"}]}") == [20000]
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"gambling\":[{\"kind\":\"lottery\",\"grossRevenue\":2000000,\"date\":\"2026-04-01\"}]}") == []
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"gambling\":[]}") == []
#guard (notes26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"gambling\":[]}")).length == 0

end PeGlobal.K3Records11
