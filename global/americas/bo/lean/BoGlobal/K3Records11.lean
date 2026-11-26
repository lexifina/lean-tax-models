import TaxKernel.Global2

/-!
# BO 11: Impuesto al Juego (IJ) (5120), generated (2026-11-23)

Kind `flat_on_base`, input `records`. (PwC WWTS Bolivia, reviewed 21.7.2026); SIN form 770 (siatinfo.impuestos.gob.bo, read 23.11.2026).
2025: PwC WWTS Bolivia (2026 edition): Ley 060 Impuesto al Juego 30 % on lottery and games of chance, 10 % on commercial promotions in 2025; SIN form 770: base = gross income less IVA 13 % (B)
2026: PwC WWTS Bolivia (pages last reviewed 21.7.2026). Gambling tax (Ley 060): lottery and gambling games 30 %, unchanged; Ley 1733 of 27.5.2026 excludes commercial promotions with prizes from the regime, so the 10 % rate on promotional games no longer applies. 2025 incomplete (not read). NOT BUILDABLE: no gambling or promotion input. SIN form 770: base = gross income less IVA 13 %.
Parameters:
* tax on lottery and gambling games: 30 (2025) -> 30 (2026); Ley 060 (IJ); DS 782
* tax on promotional games (commercial promotions with prizes): 10 (2025) -> None (2026, from 2026-05-27); Ley 060 (IJ); DS 782; Ley 1733 of 27.5.2026
* : None (2025) -> None (2026); 

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace BoGlobal.K3Records11
open TaxKernel TaxKernel.Global

def name : String := "5120 Impuesto al Juego (IJ) (K3)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def levies25 : List RecordLevy :=
  [{ list := .gambling, oecd := .goodsOther, tax := "Impuesto al Juego (IJ)", kinds := ["lottery", "betting", "casino", "gamingMachine", "bingo", "raffle", "online", "other"], conds := [.textOr "role" ["operator"] "player"], base := .field "stakes", ratioNum := 87, ratioDen := 100, rate := { bands := [{ rateNum := 3 }], rateDen := 10 }, statute := "Ley 060 de Juegos de Lotería y de Azar (IJ); DS 782: 30 % of the gross income from the games (stakes received) less IVA 13 % (SIN form 770: base C013 - C026, C026 = C013 x 13 %)" },
   { list := .gambling, oecd := .goodsOther, tax := "Impuesto al Juego (IJ) - promociones empresariales", kinds := ["promotion"], conds := [.textOr "role" ["operator"] "player"], base := .field "winnings", rate := { bands := [{ rateNum := 1 }], rateDen := 10 }, statute := "Ley 060 de Juegos de Lotería y de Azar (IJ); DS 782: 10 % of the total value of the prizes of a commercial promotion" },
   { list := .gambling, oecd := .goodsOther, tax := "Impuesto a la Participación en Juegos (IPJ)", kinds := ["lottery", "betting", "casino", "gamingMachine", "bingo", "raffle", "online", "other"], conds := [.textOr "role" ["player"] "player"], base := .field "stakes", unpriced := some "the IPJ on a player's participation (Ley 060) was not read", statute := "Ley 060 (IPJ)" }]
def levies26 : List RecordLevy :=
  [{ list := .gambling, oecd := .goodsOther, tax := "Impuesto al Juego (IJ)", kinds := ["lottery", "betting", "casino", "gamingMachine", "bingo", "raffle", "online", "other"], conds := [.textOr "role" ["operator"] "player"], base := .field "stakes", ratioNum := 87, ratioDen := 100, rate := { bands := [{ rateNum := 3 }], rateDen := 10 }, statute := "Ley 060 de Juegos de Lotería y de Azar (IJ); DS 782: 30 % of the gross income from the games (stakes received) less IVA 13 % (SIN form 770: base C013 - C026, C026 = C013 x 13 %)" },
   { list := .gambling, oecd := .goodsOther, tax := "Impuesto al Juego (IJ) - promociones empresariales", kinds := ["promotion"], conds := [.textOr "role" ["operator"] "player"], base := .field "winnings", rate := { bands := [{ rateNum := 1 }], rateDen := 10 }, validTo := "2026-05-27", statute := "Ley 060 de Juegos de Lotería y de Azar (IJ); DS 782: 10 % of the total value of the prizes of a commercial promotion" },
   { list := .gambling, oecd := .goodsOther, tax := "Impuesto a la Participación en Juegos (IPJ)", kinds := ["lottery", "betting", "casino", "gamingMachine", "bingo", "raffle", "online", "other"], conds := [.textOr "role" ["player"] "player"], base := .field "stakes", unpriced := some "the IPJ on a player's participation (Ley 060) was not read", statute := "Ley 060 (IPJ)" }]

def family25 : Family := recordLevyFamily name levies25
def family26 : Family := recordLevyFamily name levies26
def notes25 (g : CanonGlobal) : List String := recordLevyNotes levies25 g
def notes26 (g : CanonGlobal) : List String := recordLevyNotes levies26 g

#guard dues family25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"gambling\":[{\"kind\":\"lottery\",\"stakes\":1000000,\"role\":\"operator\",\"date\":\"2025-05-05\"}]}") == [261000]
#guard dues family25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"gambling\":[{\"kind\":\"casino\",\"stakes\":2000000,\"winnings\":1500000,\"role\":\"operator\",\"date\":\"2025-05-05\"}]}") == [522000]
#guard dues family25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"gambling\":[{\"kind\":\"promotion\",\"winnings\":500000,\"role\":\"operator\",\"date\":\"2025-05-05\"}]}") == [50000]
#guard dues family25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"gambling\":[]}") == []
#guard (notes25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"gambling\":[]}")).length == 0
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"gambling\":[{\"kind\":\"lottery\",\"stakes\":1000000,\"role\":\"operator\",\"date\":\"2026-05-05\"}]}") == [261000]
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"gambling\":[{\"kind\":\"casino\",\"stakes\":2000000,\"winnings\":1500000,\"role\":\"operator\",\"date\":\"2026-05-05\"}]}") == [522000]
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"gambling\":[{\"kind\":\"promotion\",\"winnings\":500000,\"role\":\"operator\",\"date\":\"2026-05-05\"}]}") == [50000]
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"gambling\":[]}") == []
#guard (notes26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"gambling\":[]}")).length == 0

end BoGlobal.K3Records11
