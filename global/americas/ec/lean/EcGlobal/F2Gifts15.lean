import TaxKernel.Global2

/-!
# EC 15: Impuesto a la renta sobre herencias, legados y donaciones (4300), generated (2026-11-23)

Kind `by_relation_table`, input `transfers`. LRTI art. 36 d) (SRI codification, last reform 24.10.2025) and the SRI Tabla No. 2 resolutions.
2025: LRTI art. 36 d): each beneficiary of an inheritance, legacy or gift pays the income tax on the gratuitous acquisition by Tabla No. 2 (0-35 % marginal, USD), 2025 bands of Res. NAC-DGERCGC24-00000041; rates halved for heirs and legatees in the first degree of consanguinity; minor or disabled children of the deceased outside the tax; donees pay the full table (B: official table, act text A)
2026: Tabla No. 2 bands indexed for 2026 by Res. NAC-DGERCGC25-00000043 (2S.R.O. 194, 30.12.2025), rates and rules unchanged
Parameters:
* minor children of the deceased: outside the tax: None (2025) -> None (2026); 
* Tabla No. 2 halved (first degree of consanguinity): [[77708, '0'], [155416, '5/2'], [310833, '5'], [466281, '15/2'], [621718, '10'], [777134, '25/2'], [932529, '15'], [-1, '35/2']] (2025) -> [[78527, '0'], [157053, '5/2'], [314108, '5'], [471193, '15/2'], [628268, '10'], [785321, '25/2'], [942353, '15'], [-1, '35/2']] (2026, from 2026-01-01); LRTI art. 36 d) Tabla No. 2 penultimate paragraph
* marginal table on the taxable gratuitous acquisition per beneficiary (USD): [[77708, '0'], [155416, '5'], [310833, '10'], [466281, '15'], [621718, '20'], [777134, '25'], [932529, '30'], [-1, '35']] (2025) -> [[78527, '0'], [157053, '5'], [314108, '10'], [471193, '15'], [628268, '20'], [785321, '25'], [942353, '30'], [-1, '35']] (2026, from 2026-01-01); LRTI art. 36 d) Tabla No. 2; Res. NAC-DGERCGC24-00000041 (2S.R.O. 708, 20.12.2024; 2025 bands), NAC-DGERCGC25-00000043 (2S.R.O. 194, 30.12.2025; 2026 bands)
* gifts: donee pays the full table: [[77708, '0'], [155416, '5'], [310833, '10'], [466281, '15'], [621718, '20'], [777134, '25'], [932529, '30'], [-1, '35']] (2025) -> [[78527, '0'], [157053, '5'], [314108, '10'], [471193, '15'], [628268, '20'], [785321, '25'], [942353, '30'], [-1, '35']] (2026, from 2026-01-01); 
* charity: None (2025) -> None (2026); 

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The original guards below were computed by famgen.py from the same rules. Published-table boundary comparisons are recorded in audit/PARITY_FIXES.
-/

namespace EcGlobal.F2Gifts15
open TaxKernel TaxKernel.Global

def name : String := "4300 Impuesto a la renta sobre herencias, legados y donaciones (F2)"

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
  minAge : Nat := 0
  maxAge : Nat := 1000

def classes25 : List Cls :=
  [{ rels := [.child], kinds := [.inheritance], tax := "Impuesto a la renta sobre herencias, legados y donaciones", maxAge := 17, statute := "LRTI art. 36 d) Tabla No. 2: hijos del causante menores de edad, outside the tax" },
   { rels := [.child, .parent], kinds := [.inheritance], tax := "Impuesto a la renta sobre herencias, legados y donaciones", rate := some { bands := [{ upTo := 77708 }, { upTo := 155416, rateNum := 1 }, { upTo := 310833, rateNum := 2 }, { upTo := 466281, rateNum := 3 }, { upTo := 621718, rateNum := 4 }, { upTo := 777134, rateNum := 5 }, { upTo := 932529, rateNum := 6 }, { rateNum := 7 }], rateDen := 40 }, statute := "LRTI art. 36 d) Tabla No. 2, rates halved (primer grado de consanguinidad); bands of NAC-DGERCGC24-00000041 (2025)" },
   { rels := [.spouse, .grandchild, .sibling, .nieceNephew, .otherRelative, .unrelated], kinds := [.inheritance], tax := "Impuesto a la renta sobre herencias, legados y donaciones", rate := some { bands := [{ upTo := 77708 }, { upTo := 155416, rateNum := 1 }, { upTo := 310833, rateNum := 2 }, { upTo := 466281, rateNum := 3 }, { upTo := 621718, rateNum := 4 }, { upTo := 777134, rateNum := 5 }, { upTo := 932529, rateNum := 6 }, { rateNum := 7 }], rateDen := 20 }, statute := "LRTI art. 36 d) Tabla No. 2, bands of NAC-DGERCGC24-00000041 (2025)" },
   { rels := [.child, .parent, .spouse, .grandchild, .sibling, .nieceNephew, .otherRelative, .unrelated], kinds := [.gift], tax := "Impuesto a la renta sobre herencias, legados y donaciones", rate := some { bands := [{ upTo := 77708 }, { upTo := 155416, rateNum := 1 }, { upTo := 310833, rateNum := 2 }, { upTo := 466281, rateNum := 3 }, { upTo := 621718, rateNum := 4 }, { upTo := 777134, rateNum := 5 }, { upTo := 932529, rateNum := 6 }, { rateNum := 7 }], rateDen := 20 }, statute := "LRTI art. 36 d) Tabla No. 2 (donations: full table), bands of NAC-DGERCGC24-00000041 (2025)" },
   { rels := [.charity], kinds := [.inheritance, .gift], tax := "Impuesto a la renta sobre herencias, legados y donaciones", unpriced := some "the exemption of non-profit recipients was not read", statute := "LRTI art. 36 d) Tabla No. 2" }]

def classes26 : List Cls :=
  [{ rels := [.child], kinds := [.inheritance], tax := "Impuesto a la renta sobre herencias, legados y donaciones", maxAge := 17, statute := "LRTI art. 36 d) Tabla No. 2: hijos del causante menores de edad, outside the tax" },
   { rels := [.child, .parent], kinds := [.inheritance], tax := "Impuesto a la renta sobre herencias, legados y donaciones", rate := some { bands := [{ upTo := 78527 }, { upTo := 157053, rateNum := 1 }, { upTo := 314108, rateNum := 2 }, { upTo := 471193, rateNum := 3 }, { upTo := 628268, rateNum := 4 }, { upTo := 785321, rateNum := 5 }, { upTo := 942353, rateNum := 6 }, { rateNum := 7 }], rateDen := 40 }, statute := "LRTI art. 36 d) Tabla No. 2, rates halved (primer grado de consanguinidad); bands of NAC-DGERCGC25-00000043 (2026)" },
   { rels := [.spouse, .grandchild, .sibling, .nieceNephew, .otherRelative, .unrelated], kinds := [.inheritance], tax := "Impuesto a la renta sobre herencias, legados y donaciones", rate := some { bands := [{ upTo := 78527 }, { upTo := 157053, rateNum := 1 }, { upTo := 314108, rateNum := 2 }, { upTo := 471193, rateNum := 3 }, { upTo := 628268, rateNum := 4 }, { upTo := 785321, rateNum := 5 }, { upTo := 942353, rateNum := 6 }, { rateNum := 7 }], rateDen := 20 }, statute := "LRTI art. 36 d) Tabla No. 2, bands of NAC-DGERCGC25-00000043 (2026)" },
   { rels := [.child, .parent, .spouse, .grandchild, .sibling, .nieceNephew, .otherRelative, .unrelated], kinds := [.gift], tax := "Impuesto a la renta sobre herencias, legados y donaciones", rate := some { bands := [{ upTo := 78527 }, { upTo := 157053, rateNum := 1 }, { upTo := 314108, rateNum := 2 }, { upTo := 471193, rateNum := 3 }, { upTo := 628268, rateNum := 4 }, { upTo := 785321, rateNum := 5 }, { upTo := 942353, rateNum := 6 }, { rateNum := 7 }], rateDen := 20 }, statute := "LRTI art. 36 d) Tabla No. 2 (donations: full table), bands of NAC-DGERCGC25-00000043 (2026)" },
   { rels := [.charity], kinds := [.inheritance, .gift], tax := "Impuesto a la renta sobre herencias, legados y donaciones", unpriced := some "the exemption of non-profit recipients was not read", statute := "LRTI art. 36 d) Tabla No. 2" }]

def classOf (cs : List Cls) (t : Transfer) : Option Cls :=
  cs.find? fun c => c.rels.contains t.relation && c.kinds.contains t.kind && decide (c.minAge ≤ t.recipientAge) && decide (t.recipientAge ≤ c.maxAge)

def base (c : Cls) (t : Transfer) (x : TransferX) : Option Int := if c.real then realPropertyPart t x else some (pos t.statutoryValue)

def chargeOf (c : Cls) (t : Transfer) (x : TransferX) (i : Nat) : Option Charge :=
  match c.unpriced, c.rate, base c t x with
  | none, some r, some b =>
    some (charge .estate c.tax b (fun v => pos (v - c.exempt)) (fun v => r.due v)
      (event := (if t.kind == .gift then "gift " else "inheritance ") ++ toString (i + 1)) (statute := c.statute))
  | _, _, _ => none

/- SRI Ley de Régimen Tributario Interno article36(d), TableNo2 for2025, includes the
fixed amounts in cents (official codification last reform24October2025, read 2026-11-26;
copy; official authority https://www.sri.gob.ec/impuesto-renta).
Preserve those amounts and the halving of the first-degree inheritance tariff until final conversion. -/
def due25 (r : PropRate) (b : Int) : Int :=
  let b := pos b
  let cents :=
    if b < 77708 then 0
    else if b < 155416 then (b - 77708) * 5
    else if b < 310833 then 388539 + (b - 155416) * 10
    else if b < 466281 then 1942708 + (b - 310833) * 15
    else if b < 621718 then 4274433 + (b - 466281) * 20
    else if b < 777134 then 7383183 + (b - 621718) * 25
    else if b < 932529 then 11268576 + (b - 777134) * 30
    else 15930428 + (b - 932529) * 35
  cents / (if r.rateDen == 40 then 200 else 100)

/- Resolution NAC-DGERCGC25-00000043 art.3, signed29December2025; applicable01January2026.
Official SRI copy fetched26November2026, SHA2563752a86b7eef111dd4575d8c52d33b3edaa95156dcbef68b760dfc4a77c52269:
https://www.sri.gob.ec/o/sri-portlet-biblioteca-alfresco-internet/descargar?id=bb7aac3c-251d-4243-9477-10a3ba8e7355&nombre=NAC-DGERCGC25-00000043.pdf
"correspondientes al ejercicio fiscal2026, de conformidad con la siguiente tabla";
"Fracción Básica / Impuesto Fracción Básica / Impuesto Fracción Excedente":
0/0/0%;78.527/0/5%;157.053/3.926/10%;314.108/19.632/15%;471.193/43.195/20%;
628.268/74.609/25%;785.321/113.873/30%;942.353/160.982/35%.
The 2026 resolution publishes whole-dollar fixed quotas. Retain these published quotas;
LRTI36(d): "las tarifas de la tabla precedente serán reducidas a la mitad" for first-degree heirs only. -/
def due26 (r : PropRate) (b : Int) : Int :=
  let b := pos b
  let cents :=
    if b < 78527 then 0
    else if b < 157053 then (b - 78527) * 5
    else if b < 314108 then 392600 + (b - 157053) * 10
    else if b < 471193 then 1963200 + (b - 314108) * 15
    else if b < 628268 then 4319500 + (b - 471193) * 20
    else if b < 785321 then 7460900 + (b - 628268) * 25
    else if b < 942353 then 11387300 + (b - 785321) * 30
    else 16098200 + (b - 942353) * 35
  cents / (if r.rateDen == 40 then 200 else 100)

def charges (cs : List Cls) (g : CanonGlobal) : List Charge :=
  (transfersX g).zipIdx.filterMap fun ((t, x), i) => (classOf cs t).bind fun c =>
    (chargeOf c t x i).map fun ch =>
      match c.rate, base c t x with
      | some r, some b => if g.year == 2025 then { ch with due := due25 r (pos (b - c.exempt)) } else if g.year == 2026 then { ch with due := due26 r (pos (b - c.exempt)) } else ch
      | _, _ => ch

def noteOf (c : Cls) (t : Transfer) (x : TransferX) (i : Nat) : Option String :=
  match c.unpriced with
  | some why => some ("4300 " ++ c.tax ++ ": transfer " ++ toString (i + 1) ++ ": not computed: " ++ why)
  | none => if c.rate.isSome && (base c t x).isNone then
      some ("4300 " ++ c.tax ++ ": transfer " ++ toString (i + 1) ++ ": not computed: input absent (\"transfers\"[" ++ toString i ++ "].\"assetKind\")")
    else none

def notesOf (cs : List Cls) (g : CanonGlobal) : List String :=
  ((transfersX g).zipIdx.filterMap fun ((t, x), i) => (classOf cs t).bind fun c => noteOf c t x i).eraseDups
  ++ (if g.transfers.any (fun t => t.relation == .child) then ["4300 Impuesto a la renta sobre herencias, legados y donaciones: a child of the deceased with a disability is outside the tax (art. 36 d)): disability is not an input, computed as not disabled"] else [])

def family25 : Family := { name := name, covers := [.estate], run := fun _ g _ => charges classes25 g }
def family26 : Family := { name := name, covers := [.estate], run := fun _ g _ => charges classes26 g }
def notes25 (g : CanonGlobal) : List String := notesOf classes25 g
def notes26 (g : CanonGlobal) : List String := notesOf classes26 g

#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"child\",\"recipientAge\":17}]}") == []
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"child\"}]}") == [91459]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"spouse\"}]}") == [182919]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"child\"}]}") == [182919]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"charity\"}]}") == []
#guard (notes25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"charity\"}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"charity\"}]}") == []
#guard (notes25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"charity\"}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"child\",\"recipientAge\":17}]}") == []
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"child\"}]}") == [90579]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"spouse\"}]}") == [181158]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"child\"}]}") == [181158]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"charity\"}]}") == []
#guard (notes26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"charity\"}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"charity\"}]}") == []
#guard (notes26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"charity\"}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []

-- SRI 2025 table: USD3,885.39 at USD155,416; USD159,304.28 at USD932,529.
#guard due25 { rateDen := 20 } 155416 == 3885
#guard due25 { rateDen := 20 } 932529 == 159304
#guard due25 { rateDen := 40 } 932529 == 79652
end EcGlobal.F2Gifts15
