import TaxKernel.Global2

/-!
# CO 18: Ganancia ocasional (herencias, legados y donaciones) (4300), generated (2026-11-23)

Kind `flat_on_base`, input `transfers`. PwC WWTS Colombia, pages last reviewed 21.7.2026.
2025: inheritances, legacies and gifts are ganancia ocasional taxed at 15 % (ET arts. 302-307, 314 as amended by Ley 2277 de 2022; PwC Colombia 21.7.2026: "The capital gains tax rate is 15%")
2026: ganancia ocasional 15 % unchanged in 2026 (PwC Colombia 21.7.2026; the 2026 emergency-decree measures touch VAT, liquor and tobacco and the equity tax only)
Parameters:
* ganancia ocasional rate (incl. inheritances and gifts): 15 (2025) -> 15 (2026); ET art. 314 (Ley 2277 de 2022)
* Ganancia ocasional (herencias, legados y donaciones): None (2025) -> None (2026); 

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace CoGlobal.F1Gifts18
open TaxKernel TaxKernel.Global

def name : String := "4300 Ganancia ocasional (herencias, legados y donaciones) (F1)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

/-- A class of recipients: the relations and kinds it covers, the base (the statutory value, or with `real` only the
immovable-property part, API.md §4e.1 TransferX), an exempt amount taken off, the rate table (`none`: exempt), or a case
not priced (listed). -/
structure Cls where
  rels : List Relation
  kinds : List TransferKind := [.inheritance, .gift]
  tax : String
  real : Bool := false
  exempt : Int := 0
  rate : Option PropRate := none
  unpriced : Option String := none
  statute : String := ""

def classes25 : List Cls :=
  [{ rels := [.spouse, .child, .grandchild, .parent, .sibling, .nieceNephew, .otherRelative, .unrelated], kinds := [.inheritance, .gift], tax := "Ganancia ocasional (herencias, legados y donaciones)", rate := some { bands := [{ rateNum := 3 }], rateDen := 20 }, statute := "Estatuto Tributario arts. 302-304 (herencias, legados y donaciones: ganancia ocasional) and art. 314 (15 %, Ley 2277 de 2022): 15 % (PwC 21.7.2026); art. 307 exempt amounts not applied" },
   { rels := [.charity], kinds := [.inheritance, .gift], tax := "Ganancia ocasional (herencias, legados y donaciones)", unpriced := some "a non-profit recipient (régimen tributario especial) was not read", statute := "Estatuto Tributario arts. 302-304 (herencias, legados y donaciones: ganancia ocasional) and art. 314 (15 %, Ley 2277 de 2022)" }]

def classes26 : List Cls :=
  [{ rels := [.spouse, .child, .grandchild, .parent, .sibling, .nieceNephew, .otherRelative, .unrelated], kinds := [.inheritance, .gift], tax := "Ganancia ocasional (herencias, legados y donaciones)", rate := some { bands := [{ rateNum := 3 }], rateDen := 20 }, statute := "Estatuto Tributario arts. 302-304 (herencias, legados y donaciones: ganancia ocasional) and art. 314 (15 %, Ley 2277 de 2022): 15 % (PwC 21.7.2026); art. 307 exempt amounts not applied" },
   { rels := [.charity], kinds := [.inheritance, .gift], tax := "Ganancia ocasional (herencias, legados y donaciones)", unpriced := some "a non-profit recipient (régimen tributario especial) was not read", statute := "Estatuto Tributario arts. 302-304 (herencias, legados y donaciones: ganancia ocasional) and art. 314 (15 %, Ley 2277 de 2022)" }]

def classOf (cs : List Cls) (t : Transfer) : Option Cls := cs.find? fun c => c.rels.contains t.relation && c.kinds.contains t.kind

def base (c : Cls) (t : Transfer) (x : TransferX) : Option Int := if c.real then realPropertyPart t x else some (pos t.statutoryValue)

/- Estatuto Tributario art.307(4), Ley2277/2022, and art.314; DIANResolution193/2024
art.1: 2025UVT COP49,799. Ordinary gifts:20% exempt, capped1625UVT.
Read official consolidated statute and dated resolution, 2026-11-26:
https://normograma.dian.gov.co/dian/compilacion/docs/estatuto_tributario.htm
https://normograma.dian.gov.co/dian/compilacion/docs/resolucion_dian_0193_2024.htm
Inheritance property/recipient exemptions need further facts and are listed. -/
def giftBase25 (value : Int) : Int := pos (value - min (pos value / 5) (1625 * 49799))

/-- DIAN Resolution238/2025 art1: "cincuenta y dos mil trescientos setenta y cuatro pesos ($52.374)" UVT2026. -/
def giftBase26 (value : Int) : Int := pos (value - min (pos value / 5) (1625 * 52374))

/-- Corrected 2 Dec 2026 (X-3ecfc421, X-68ec38b1). ET art. 307 (Ley 2277 de 2022 art. 30), DIAN normograma text:
numeral 3 "El equivalente a las primeras tres mil doscientas cincuenta (3.250) UVT del valor de las asignaciones que
por concepto de porción conyugal o de herencia o legado reciban el cónyuge supérstite y cada uno de los herederos o
legatarios": taken for the surviving spouse and the legitimarios (child, parent; Código Civil art. 1240); numeral 4:
20 % for other heirs and for gifts, "sin que dicha suma supere el equivalente a mil seiscientos veinticinco (1.625)
UVT": the cap is on the year's sum of the recipient, so later gifts to the same person take only what is left of it,
whoever the donor. A grandchild's inheritance (by representation or by will: not in the inputs) keeps no exemption. -/
def uvtOf (year : Nat) : Int := if year == 2025 then 49799 else 52374

def recipientOf (g : CanonGlobal) (i : Nat) : Int :=
  intField (((arrField g.raw "transfers").toList).getD i Lean.Json.null) "person" 0

def exemptOf (g : CanonGlobal) (i : Nat) (t : Transfer) : Option Int :=
  if g.year != 2025 && g.year != 2026 then none else
  let cap := 1625 * uvtOf g.year
  let v := pos t.statutoryValue
  if t.kind == .gift then
    let used := ((g.transfers.zipIdx.filter fun (u, j) => j < i && u.kind == .gift && recipientOf g j == recipientOf g i).map
      fun (u, _) => pos u.statutoryValue / 5).foldl (· + ·) 0
    some (min (v / 5) (pos (cap - used)))
  else if [Relation.spouse, .child, .parent].contains t.relation then some (3250 * uvtOf g.year)
  else if t.relation == .grandchild then some 0
  else some (min (v / 5) cap)

def chargeOf (c : Cls) (t : Transfer) (x : TransferX) (i : Nat) (year : Nat := 0) (ex : Option Int := none) : Option Charge :=
  match c.unpriced, c.rate, base c t x with
  | none, some r, some b =>
    some (charge .estate c.tax b (fun v => pos ((match ex with | some e => pos (v - e) | none => if t.kind == .gift && year == 2025 then giftBase25 v else if t.kind == .gift && year == 2026 then giftBase26 v else v) - c.exempt)) (fun v => r.due v)
      (event := (if t.kind == .gift then "gift " else "inheritance ") ++ toString (i + 1)) (statute := if t.kind == .gift && year == 2025 then "ET arts.307(4),314; DIANResolution193/2024 art.1: UVT2025COP49,799;20% gift exemption capped1625UVT,15% rate" else if t.kind == .gift && year == 2026 then "ET arts307(4),314, current official2026 DIAN text; Resolution238/2025 art1: UVT2026COP52,374;20% gift exemption capped1625UVT,15% rate, read26Nov2026" else c.statute))
  | _, _, _ => none

def charges (cs : List Cls) (g : CanonGlobal) : List Charge :=
  (transfersX g).zipIdx.filterMap fun ((t, x), i) => (classOf cs t).bind fun c => chargeOf c t x i g.year (if c.real then none else exemptOf g i t)

def noteOf (c : Cls) (t : Transfer) (x : TransferX) (i : Nat) : Option String :=
  match c.unpriced with
  | some why => some ("4300 " ++ c.tax ++ ": transfer " ++ toString (i + 1) ++ ": not computed: " ++ why)
  | none => if c.rate.isSome && (base c t x).isNone then
      some ("4300 " ++ c.tax ++ ": transfer " ++ toString (i + 1) ++ ": not computed: input absent (\"transfers\"[" ++ toString i ++ "].\"assetKind\")")
    else none

def notesOf (cs : List Cls) (g : CanonGlobal) : List String :=
  ((transfersX g).zipIdx.filterMap fun ((t, x), i) => (classOf cs t).bind fun c => noteOf c t x i).eraseDups
  ++ (if (g.year == 2025 || g.year == 2026) && !g.transfers.isEmpty then ["4300 ET art.307(4): ordinary gifts use20% exemption capped1625UVT with the independently read annualUVT; inheritance home/other-property and recipient exemptions, special disaster/entity relief and occasional-income losses need further facts; existing inheritance charge is an upper amount"] else if !g.transfers.isEmpty then ["4300 ET art.307: exemptions for this year not applied"] else [])

def family25 : Family := { name := name, covers := [.estate], run := fun _ g _ => charges classes25 g }
def family26 : Family := { name := name, covers := [.estate], run := fun _ g _ => charges classes26 g }
def notes25 (g : CanonGlobal) : List String := notesOf classes25 g
def notes26 (g : CanonGlobal) : List String := notesOf classes26 g

#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"spouse\"}]}") == [0] -- ET art. 307 num. 3: 1,000,000 is below the 3.250 UVT of the surviving spouse (was 150000; corrected 2 Dec 2026)
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"spouse\"}]}") == [120000]
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"charity\"}]}") == []
#guard (notes25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"charity\"}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"charity\"}]}") == []
#guard (notes25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"charity\"}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"spouse\"}]}") == [0] -- ET art. 307 num. 3: 1,000,000 is below the 3.250 UVT of the surviving spouse (was 150000; corrected 2 Dec 2026)
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"spouse\"}]}") == [120000]
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"charity\"}]}") == []
#guard (notes26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"charity\"}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"charity\"}]}") == []
#guard (notes26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"charity\"}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []

end CoGlobal.F1Gifts18
