import TaxKernel.Global2

/-!
# BO 11: Impuesto al Juego (IJ) (5120), generated (2026-11-23)

Kind `flat_on_base`, input `records`. (PwC WWTS Bolivia, reviewed 21.7.2026); SIN form 770 (siatinfo.impuestos.gob.bo, read 23.11.2026).
2025: PwC WWTS Bolivia (2026 edition): Ley N° 060 de 25 de noviembre de 2010 (Ley de Juegos de Lotería y de Azar) Impuesto al Juego 30 % on lottery and games of chance, 10 % on commercial promotions in 2025; SIN form 770: base = gross income less IVA 13 % (B)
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
/- Owner IPJ2026 source update; generated
Official SIN compilation31October2026 (PDFSHA0214cc99697f77fa8b51d4531e3c6bc36dc061518da16ff745adedbf1e813c92):
Ley060art46 and DS782annex14: "quince por ciento (15%)".
DS782annex13: entry price less "importe equivalente a la alicuota del IVA";
Ley843art15 "13% (trece por ciento)" yields the derived87/100price share.
Ley1733(27May2026) finalsole is conditional on a later regulatory publication;
27May below is a conservative source boundary, not the reform's commencement.
Late/undated/nonphysical/unknown2026records stay explicitly unresolved.
Exception flags express the statutory charitable/assistance exclusions, non-commercial traditional recreation,
and temporary public fairs; ordinary early physical records need no confirmation flag.
2025unpricedrule unchanged, complete2025history unread. Full Spanish/URLs/conditions: IPJ_FIX_LAW.md. -/
def levies26 : List RecordLevy :=
  [{ list := .gambling, oecd := .goodsOther, tax := "Impuesto al Juego (IJ)", kinds := ["lottery", "betting", "casino", "gamingMachine", "bingo", "raffle", "online", "other"], conds := [.textOr "role" ["operator"] "player"], base := .field "stakes", ratioNum := 87, ratioDen := 100, rate := { bands := [{ rateNum := 3 }], rateDen := 10 }, statute := "Ley 060 de Juegos de Lotería y de Azar (IJ); DS 782: 30 % of the gross income from the games (stakes received) less IVA 13 % (SIN form 770: base C013 - C026, C026 = C013 x 13 %)" },
   { list := .gambling, oecd := .goodsOther, tax := "Impuesto al Juego (IJ) - promociones empresariales", kinds := ["promotion"], conds := [.textOr "role" ["operator"] "player"], base := .field "winnings", rate := { bands := [{ rateNum := 1 }], rateDen := 10 }, validTo := "2026-05-27", statute := "Ley 060 de Juegos de Lotería y de Azar (IJ); DS 782: 10 % of the total value of the prizes of a commercial promotion" },
   { list := .gambling, oecd := .goodsOther, tax := "Impuesto a la Participación en Juegos (IPJ)", kinds := ["betting", "casino", "gamingMachine", "bingo", "raffle"], conds := [.textOr "role" ["player"] "player", .flagOr "charitableOrAssistance" false false, .flagOr "nonCommercialTraditional" false false, .flagOr "temporaryPublicFair" false false], entity := some .household, base := .field "stakes", ratioNum := 87, ratioDen := 100, rate := { bands := [{ rateNum := 15 }], rateDen := 100 }, validFrom := "2026-01-01", validTo := "2026-05-27", statute := "Official SIN compilation 31 October 2026: Ley060 arts43-47 and DS782 annex11-15; IPJ 15% on physical entry price less IVA13%, price excludes separate IPJ; ordinary commercial participant, specified exceptions; priced only before27May2026, not an asserted reform commencement (IPJ_FIX_LAW.md)" },
   { list := .gambling, oecd := .goodsOther, tax := "Impuesto a la Participación en Juegos (IPJ)", kinds := ["betting", "casino", "gamingMachine", "bingo", "raffle"], conds := [.textOr "role" ["player"] "player", .flagOr "charitableOrAssistance" false false, .flagOr "nonCommercialTraditional" false false, .flagOr "temporaryPublicFair" false false], entity := some .household, base := .field "stakes", validFrom := "2026-05-27", unpriced := some "IPJ15% read; actual IVA reform commencement and resulting price/base for this date remain unresolved (Ley1733 final sole); ordinary liability not asserted zero", statute := "Ley060 arts43-47; DS782 annex11-15; official2026source IPJ_FIX_LAW.md" },
   { list := .gambling, oecd := .goodsOther, tax := "Impuesto a la Participación en Juegos (IPJ)", kinds := ["lottery", "online", "other"], conds := [.textOr "role" ["player"] "player", .flagOr "charitableOrAssistance" false false, .flagOr "nonCommercialTraditional" false false, .flagOr "temporaryPublicFair" false false], entity := some .household, base := .field "stakes", unpriced := some "IPJ15% read; public/private lottery or game scope, or nonphysical telecom-service/IVA price deductions not established; no physical tariff substituted", statute := "Ley060 arts43-47; DS782 annex2-3/11-15; official2026source IPJ_FIX_LAW.md" }]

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
