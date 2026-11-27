import TaxKernel.Global2

/-!
# ML 4: Droit de timbre (4400), generated (2026-11-23)

Kind `table_by_class`, input `records`. CGI arts. 375-408 annotated to LF 2017/2018; R8 screen of 2025-26.
2025: Mali CGI (research src ml/r5/cgi_ml.txt, the DGI edition annotated to L.F.2017/2018, arts. 375-408 read). R8's screen of the 89 JO issues of 2025-26 found no stamp article amended except Ord. 2025-015 (art. 425, export intentions); the LF 2019-2025 texts were not read article by article, so the tariff is. Stamp tariff: dimension papier registre 15 000 / normal 7 500 / demi-reliure 3 500 FCFA; proportional 0,60 % on bills and promissory notes (art. 384); receipts by band (art. 397) or 500 F flat (art. 398); transport stamps. Bills with a bank domiciliation pay 100 F fixed (art. 386).
2026: Mali CGI (research src ml/r5/cgi_ml.txt, the DGI edition annotated to L.F.2017/2018, arts. 375-408 read). R8's screen of the 89 JO issues of 2025-26 found no stamp article amended except Ord. 2025-015 (art. 425, export intentions); the LF 2019-2025 texts were not read article by article, so the tariff is. Stamp tariff: dimension papier registre 15 000 / normal 7 500 / demi-reliure 3 500 FCFA; proportional 0,60 % on bills and promissory notes (art. 384); receipts by band (art. 397) or 500 F flat (art. 398); transport stamps. Bills with a bank domiciliation pay 100 F fixed (art. 386).
Parameters:
* timbre de dimension, papier registre, per sheet: {'fixed': 15000} (2025) -> {'fixed': 15000} (2026); CGI art. 378
* timbre de dimension, papier normal, per sheet: {'fixed': 7500} (2025) -> {'fixed': 7500} (2026); CGI art. 378
* timbre de dimension, demi-reliure de papier normal, per sheet: {'fixed': 3500} (2025) -> {'fixed': 3500} (2026); CGI art. 378
* correspondence to the Administration: land-allocation requests: {'fixed': 500} (2025) -> {'fixed': 500} (2026); CGI art. 378 s. 2
* correspondence to the Administration: other: {'fixed': 200} (2025) -> {'fixed': 200} (2026); CGI art. 378 s. 2
* proportional stamp on bills of exchange, notes and negotiable instruments: 0.60 (2025) -> 0.60 (2026); CGI art. 384
* fixed stamp on bills domiciled at creation in a credit institution or postal cheque office: {'fixed': 100} (2025) -> {'fixed': 100} (2026); CGI art. 386
* receipt stamp by band of the sum receipted, up to 50 000 F (private receipts): {'bands': [[999, 0, 40], [10000, 0, 120], [50000, 0, 240]], 'whole': True} (2025) -> {'bands': [[999, 0, 40], [10000, 0, 120], [50000, 0, 240]], 'whole': True} (2026); CGI art. 397
* : None (2025) -> None (2026); CGI art. 397
* flat receipt stamp on pure and simple discharge receipts: {'fixed': 500} (2025) -> {'fixed': 500} (2026); CGI art. 398
* stamp on goods transport: road, river and air documents: {'fixed': 100} (2025) -> {'fixed': 100} (2026); CGI arts. 402-408
* stamp on goods transport: bill of lading from abroad: {'fixed': 1200} (2025) -> {'fixed': 1200} (2026); CGI arts. 402-408
* stamp on goods transport: parcel: {'fixed': 40} (2025) -> {'fixed': 40} (2026); CGI arts. 402-408
* stamp on goods transport: baggage: {'fixed': 20} (2025) -> {'fixed': 20} (2026); CGI arts. 402-408
* stamp on goods transport: rail consignment: {'fixed': 40} (2025) -> {'fixed': 40} (2026); CGI arts. 402-408

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace MlGlobal.Z1Records4
open TaxKernel TaxKernel.Global

def name : String := "4400 Droit de timbre (Z1)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def levies25 : List RecordLevy :=
  [{ list := .documents, oecd := .transactions, tax := "Droit de timbre de dimension", kinds := ["contract", "lease", "powerOfAttorney"], conds := [.text "class" ["register"]], base := .none, fixed := 15000, perSheet := true, statute := "CGI art. 378: papier registre 15 000 FCFA (\"class\": \"register\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre de dimension", kinds := ["contract", "lease", "powerOfAttorney"], conds := [.text "class" ["normal"]], base := .none, fixed := 7500, perSheet := true, statute := "CGI art. 378: papier normal 7 500 FCFA (\"class\": \"normal\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre de dimension", kinds := ["contract", "lease", "powerOfAttorney"], conds := [.text "class" ["half"]], base := .none, fixed := 3500, perSheet := true, statute := "CGI art. 378: demi-reliure de papier normal 3 500 FCFA (\"class\": \"half\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur la correspondance", kinds := ["other"], conds := [.text "class" ["landRequest"]], base := .none, fixed := 500, statute := "CGI art. 378 s. 2: 500 FCFA (\"class\": \"landRequest\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur la correspondance", kinds := ["other"], conds := [.text "class" ["correspondence"]], base := .none, fixed := 200, statute := "CGI art. 378 s. 2: 200 FCFA (\"class\": \"correspondence\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre proportionnel sur les effets de commerce", kinds := ["bill"], conds := [.textOr "class" ["ordinary"] "ordinary"], rate := { bands := [{ rateNum := 3 }], rateDen := 500 }, statute := "CGI art. 384: 0,60 % (a bill domiciled at creation: art. 386)" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre proportionnel sur les effets de commerce", kinds := ["bill"], conds := [.text "class" ["domiciled"]], base := .none, fixed := 100, statute := "CGI art. 386: 100 FCFA (\"class\": \"domiciled\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre de quittance", kinds := ["receipt"], conds := [.atMost "amount" 50000, .textOr "class" ["ordinary"] "ordinary", .textOr "counterparty" ["individual", "company", "bank", "nonResident", "other"] "company"], rate := { bands := [{ upTo := 999, fixed := 40 }, { upTo := 10000, fixed := 120 }, { upTo := 50000, fixed := 240 }], rateDen := 1, whole := true }, statute := "CGI art. 397: 40 FCFA sous 1 000 F, 120 FCFA de 1 000 à 10 000 F, 240 FCFA de 10 000 à 50 000 F" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre de quittance", kinds := ["receipt"], conds := [.above "amount" 50000, .textOr "class" ["ordinary"] "ordinary", .textOr "counterparty" ["individual", "company", "bank", "nonResident", "other"] "company"], unpriced := some "the receipt stamp above 50 000 F (art. 397: 160 F per 50 000 F fraction in addition) was not read as a computable rule: not computed", statute := "CGI art. 397" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre de quittance", kinds := ["receipt"], conds := [.text "class" ["discharge"], .textOr "counterparty" ["individual", "company", "bank", "nonResident", "other"] "company"], base := .none, fixed := 500, statute := "CGI art. 398: 500 FCFA (\"class\": \"discharge\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les documents de transport", kinds := ["other"], conds := [.text "class" ["transportRoadRiverAir"]], base := .none, fixed := 100, statute := "CGI arts. 402-408: 100 F CFA (\"class\": \"transportRoadRiverAir\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les documents de transport", kinds := ["other"], conds := [.text "class" ["billOfLadingImported"]], base := .none, fixed := 1200, statute := "CGI arts. 402-408: 1200 F CFA (\"class\": \"billOfLadingImported\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les documents de transport", kinds := ["other"], conds := [.text "class" ["parcel"]], base := .none, fixed := 40, statute := "CGI arts. 402-408: 40 F CFA (\"class\": \"parcel\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les documents de transport", kinds := ["other"], conds := [.text "class" ["baggage"]], base := .none, fixed := 20, statute := "CGI arts. 402-408: 20 F CFA (\"class\": \"baggage\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les documents de transport", kinds := ["other"], conds := [.text "class" ["railConsignment"]], base := .none, fixed := 40, statute := "CGI arts. 402-408: 40 F CFA (\"class\": \"railConsignment\")" }]
def levies26 : List RecordLevy :=
  [{ list := .documents, oecd := .transactions, tax := "Droit de timbre de dimension", kinds := ["contract", "lease", "powerOfAttorney"], conds := [.text "class" ["register"]], base := .none, fixed := 15000, perSheet := true, statute := "CGI art. 378: papier registre 15 000 FCFA (\"class\": \"register\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre de dimension", kinds := ["contract", "lease", "powerOfAttorney"], conds := [.text "class" ["normal"]], base := .none, fixed := 7500, perSheet := true, statute := "CGI art. 378: papier normal 7 500 FCFA (\"class\": \"normal\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre de dimension", kinds := ["contract", "lease", "powerOfAttorney"], conds := [.text "class" ["half"]], base := .none, fixed := 3500, perSheet := true, statute := "CGI art. 378: demi-reliure de papier normal 3 500 FCFA (\"class\": \"half\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur la correspondance", kinds := ["other"], conds := [.text "class" ["landRequest"]], base := .none, fixed := 500, statute := "CGI art. 378 s. 2: 500 FCFA (\"class\": \"landRequest\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur la correspondance", kinds := ["other"], conds := [.text "class" ["correspondence"]], base := .none, fixed := 200, statute := "CGI art. 378 s. 2: 200 FCFA (\"class\": \"correspondence\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre proportionnel sur les effets de commerce", kinds := ["bill"], conds := [.textOr "class" ["ordinary"] "ordinary"], rate := { bands := [{ rateNum := 3 }], rateDen := 500 }, statute := "CGI art. 384: 0,60 % (a bill domiciled at creation: art. 386)" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre proportionnel sur les effets de commerce", kinds := ["bill"], conds := [.text "class" ["domiciled"]], base := .none, fixed := 100, statute := "CGI art. 386: 100 FCFA (\"class\": \"domiciled\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre de quittance", kinds := ["receipt"], conds := [.atMost "amount" 50000, .textOr "class" ["ordinary"] "ordinary", .textOr "counterparty" ["individual", "company", "bank", "nonResident", "other"] "company"], rate := { bands := [{ upTo := 999, fixed := 40 }, { upTo := 10000, fixed := 120 }, { upTo := 50000, fixed := 240 }], rateDen := 1, whole := true }, statute := "CGI art. 397: 40 FCFA sous 1 000 F, 120 FCFA de 1 000 à 10 000 F, 240 FCFA de 10 000 à 50 000 F" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre de quittance", kinds := ["receipt"], conds := [.above "amount" 50000, .textOr "class" ["ordinary"] "ordinary", .textOr "counterparty" ["individual", "company", "bank", "nonResident", "other"] "company"], unpriced := some "the receipt stamp above 50 000 F (art. 397: 160 F per 50 000 F fraction in addition) was not read as a computable rule: not computed", statute := "CGI art. 397" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre de quittance", kinds := ["receipt"], conds := [.text "class" ["discharge"], .textOr "counterparty" ["individual", "company", "bank", "nonResident", "other"] "company"], base := .none, fixed := 500, statute := "CGI art. 398: 500 FCFA (\"class\": \"discharge\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les documents de transport", kinds := ["other"], conds := [.text "class" ["transportRoadRiverAir"]], base := .none, fixed := 100, statute := "CGI arts. 402-408: 100 F CFA (\"class\": \"transportRoadRiverAir\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les documents de transport", kinds := ["other"], conds := [.text "class" ["billOfLadingImported"]], base := .none, fixed := 1200, statute := "CGI arts. 402-408: 1200 F CFA (\"class\": \"billOfLadingImported\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les documents de transport", kinds := ["other"], conds := [.text "class" ["parcel"]], base := .none, fixed := 40, statute := "CGI arts. 402-408: 40 F CFA (\"class\": \"parcel\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les documents de transport", kinds := ["other"], conds := [.text "class" ["baggage"]], base := .none, fixed := 20, statute := "CGI arts. 402-408: 20 F CFA (\"class\": \"baggage\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les documents de transport", kinds := ["other"], conds := [.text "class" ["railConsignment"]], base := .none, fixed := 40, statute := "CGI arts. 402-408: 40 F CFA (\"class\": \"railConsignment\")" }]

def exportStamp : RecordLevy := { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les intentions d’exportation", kinds := ["other"], conds := [.text "class" ["exportIntentionCotton", "exportIntentionMineral", "exportIntentionGold"]], rate := { bands := [{ upTo := 500000, rateNum := 12 }, { rateNum := 6 }], rateDen := 1000 }, statute := "CGI art. 425 (nouveau), Ord. 2025-015 art. 1, Loi 2025-025: intentions d’exportation portant sur les produits miniers et le coton; tranche jusqu’à 500 000 francs CFA : 1,2 % ; tranche excédant 500 000 francs CFA : 0,6 %." }

def exportStampAt (input : CanonGlobal) (row : Lean.Json) (index : Nat) : Option Charge × Option String :=
  let product := strField row "class"
  if strField row "kind" != "other" || !["exportIntentionCotton", "exportIntentionMineral", "exportIntentionGold", "exportIntention"].contains product then (none, none) else Id.run do
    let note := fun (reason : String) => (none, some s!"CGI art. 425: document {index} not computed: {reason}")
    if product == "exportIntention" then return note "cotton or a mining product must be identified"
    if let some role := propVal row "role" then
      if role.getStr?.toOption != some "issuer" then return note "assessment covers the issuer of the export intention"
    match (propVal row "date").orElse (fun _ => propVal input.raw "date") with
    | some rawDate =>
      let date := rawDate.getStr?.toOption.getD ""
      let some (year, _, _) := isoYmd? date | return note "invalid instrument date"
      if year != input.year || (date.splitOn "-").map String.length != [4, 2, 2] then return note "invalid instrument date or wrong year"
      if date < "2025-03-17" then return note "earlier instrument or transition not priced"
    | none => if input.year == 2025 then return note "instrument date needed in the transition year"
    match exportStamp.statusAt input row index with
    | .note reason => return note reason
    | .skip => return (none, none)
    | .go _ => return (exportStamp.chargeAt input row index, none)

def exportStampRows (input : CanonGlobal) : List (Option Charge × Option String) :=
  match readRecs input.raw .documents with
  | .list rows => rows.zipIdx.map fun (row, index) => exportStampAt input row (index + 1)
  | _ => []

def withExportStamp (base : Family) : Family :=
  { base with run := fun args input prior => base.run args input prior ++ (exportStampRows input).filterMap Prod.fst }

def family25 : Family := withExportStamp (recordLevyFamily name levies25)
def family26 : Family := withExportStamp (recordLevyFamily name levies26)
def notes25 (g : CanonGlobal) : List String := recordLevyNotes levies25 g ++ (exportStampRows g).filterMap Prod.snd
def notes26 (g : CanonGlobal) : List String := recordLevyNotes levies26 g ++ (exportStampRows g).filterMap Prod.snd

#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"contract\",\"class\":\"register\",\"sheets\":2,\"date\":\"2025-03-01\"}]}") == [30000]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"lease\",\"class\":\"normal\",\"sheets\":3,\"date\":\"2025-03-01\"}]}") == [22500]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"powerOfAttorney\",\"class\":\"half\",\"sheets\":1,\"count\":2,\"date\":\"2025-03-01\"}]}") == [7000]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"landRequest\",\"date\":\"2025-03-01\"}]}") == [500]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"correspondence\",\"count\":3,\"date\":\"2025-03-01\"}]}") == [600]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"bill\",\"amount\":2000000,\"date\":\"2025-03-01\"}]}") == [12000]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"bill\",\"amount\":2000000,\"class\":\"domiciled\",\"date\":\"2025-03-01\"}]}") == [100]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"bill\",\"class\":\"domiciled\",\"amount\":900000,\"date\":\"2025-03-01\"}]}") == [100]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"receipt\",\"amount\":500,\"date\":\"2025-03-01\"}]}") == [40]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"receipt\",\"amount\":7000,\"date\":\"2025-03-01\"}]}") == [120]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"receipt\",\"amount\":30000,\"count\":2,\"date\":\"2025-03-01\"}]}") == [480]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"receipt\",\"amount\":30000,\"counterparty\":\"state\",\"date\":\"2025-03-01\"}]}") == []
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"receipt\",\"amount\":30000,\"class\":\"discharge\",\"date\":\"2025-03-01\"}]}") == [500]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"receipt\",\"class\":\"discharge\",\"amount\":90000,\"date\":\"2025-03-01\"}]}") == [500]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"transportRoadRiverAir\",\"count\":2,\"date\":\"2025-03-01\"}]}") == [200]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"billOfLadingImported\",\"count\":2,\"date\":\"2025-03-01\"}]}") == [2400]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"parcel\",\"count\":2,\"date\":\"2025-03-01\"}]}") == [80]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"baggage\",\"count\":2,\"date\":\"2025-03-01\"}]}") == [40]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"railConsignment\",\"count\":2,\"date\":\"2025-03-01\"}]}") == [80]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}") == []
#guard (notes25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}")).length == 0
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"contract\",\"class\":\"register\",\"sheets\":2,\"date\":\"2026-03-01\"}]}") == [30000]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"lease\",\"class\":\"normal\",\"sheets\":3,\"date\":\"2026-03-01\"}]}") == [22500]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"powerOfAttorney\",\"class\":\"half\",\"sheets\":1,\"count\":2,\"date\":\"2026-03-01\"}]}") == [7000]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"landRequest\",\"date\":\"2026-03-01\"}]}") == [500]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"correspondence\",\"count\":3,\"date\":\"2026-03-01\"}]}") == [600]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"bill\",\"amount\":2000000,\"date\":\"2026-03-01\"}]}") == [12000]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"bill\",\"amount\":2000000,\"class\":\"domiciled\",\"date\":\"2026-03-01\"}]}") == [100]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"bill\",\"class\":\"domiciled\",\"amount\":900000,\"date\":\"2026-03-01\"}]}") == [100]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"receipt\",\"amount\":500,\"date\":\"2026-03-01\"}]}") == [40]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"receipt\",\"amount\":7000,\"date\":\"2026-03-01\"}]}") == [120]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"receipt\",\"amount\":30000,\"count\":2,\"date\":\"2026-03-01\"}]}") == [480]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"receipt\",\"amount\":30000,\"counterparty\":\"state\",\"date\":\"2026-03-01\"}]}") == []
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"receipt\",\"amount\":30000,\"class\":\"discharge\",\"date\":\"2026-03-01\"}]}") == [500]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"receipt\",\"class\":\"discharge\",\"amount\":90000,\"date\":\"2026-03-01\"}]}") == [500]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"transportRoadRiverAir\",\"count\":2,\"date\":\"2026-03-01\"}]}") == [200]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"billOfLadingImported\",\"count\":2,\"date\":\"2026-03-01\"}]}") == [2400]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"parcel\",\"count\":2,\"date\":\"2026-03-01\"}]}") == [80]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"baggage\",\"count\":2,\"date\":\"2026-03-01\"}]}") == [40]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"railConsignment\",\"count\":2,\"date\":\"2026-03-01\"}]}") == [80]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}") == []
#guard (notes26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}")).length == 0

end MlGlobal.Z1Records4
