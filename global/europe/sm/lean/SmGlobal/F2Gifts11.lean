import TaxKernel.Global2

/-!
# SM 11: Imposta di successione (4300), generated (2026-11-23)

Kind `by_relation_table`, input `transfers`. Legge 84/1981 testo coordinato (3.6.2025).
2025: Imposta di successione (Legge 84/1981, testo coordinato updated to 3.6.2025, read in san-marino-law): the tax is levied on each heir's or legatee's net share, by bands (art. 2: "per ogni quota netta ... e per i singoli scaglioni"), with lifetime gifts to the heir counted for the rate and the gift tax paid credited. Tariff: direct line and spouse, and brothers and sisters, a fixed EUR 100; uncles/aunts and nephews/nieces 5 % to EUR 125,000 rising to 30 % above EUR 4,100,000; great-uncles and grand-nephews 8 % to 35 %; other relatives and unrelated persons 10 % to 45 % (bands 125,000 / 250,000 / 500,000 / 1,000,000 / 1,250,000 / 1,750,000 / 2,500,000 / 4,100,000). Minimum tax EUR 100 (Legge 171/2022 art. 23). The declaration of the estate also bears a stamp duty of 0.1 % of the net estate, minimum EUR 15 (DD 61/2021 art. 5). 2025 (text in force); 2026 B: no newer coordinated edition at 16.11.2026.
2026: Imposta di successione (Legge 84/1981, testo coordinato updated to 3.6.2025, read in san-marino-law): the tax is levied on each heir's or legatee's net share, by bands (art. 2: "per ogni quota netta ... e per i singoli scaglioni"), with lifetime gifts to the heir counted for the rate and the gift tax paid credited. Tariff: direct line and spouse, and brothers and sisters, a fixed EUR 100; uncles/aunts and nephews/nieces 5 % to EUR 125,000 rising to 30 % above EUR 4,100,000; great-uncles and grand-nephews 8 % to 35 %; other relatives and unrelated persons 10 % to 45 % (bands 125,000 / 250,000 / 500,000 / 1,000,000 / 1,250,000 / 1,750,000 / 2,500,000 / 4,100,000). Minimum tax EUR 100 (Legge 171/2022 art. 23). The declaration of the estate also bears a stamp duty of 0.1 % of the net estate, minimum EUR 15 (DD 61/2021 art. 5). 2025 (text in force); 2026 B: no newer coordinated edition at 16.11.2026.
Parameters:
* Imposta di successione: {'bands': [[-1, '0', 100]], 'whole': True} (2025) -> {'bands': [[-1, '0', 100]], 'whole': True} (2026); 
* Imposta di successione: {'bands': [[125000, '5'], [250000, '7'], [500000, '9'], [1000000, '12'], [1250000, '15'], [1750000, '18'], [2500000, '22'], [4100000, '25'], [-1, '30']], 'minimum': 100} (2025) -> {'bands': [[125000, '5'], [250000, '7'], [500000, '9'], [1000000, '12'], [1250000, '15'], [1750000, '18'], [2500000, '22'], [4100000, '25'], [-1, '30']], 'minimum': 100} (2026); 
* Imposta di successione: {'bands': [[125000, '10'], [250000, '12'], [500000, '15'], [1000000, '20'], [1250000, '25'], [1750000, '30'], [2500000, '35'], [4100000, '40'], [-1, '45']], 'minimum': 100} (2025) -> {'bands': [[125000, '10'], [250000, '12'], [500000, '15'], [1000000, '20'], [1250000, '25'], [1750000, '30'], [2500000, '35'], [4100000, '40'], [-1, '45']], 'minimum': 100} (2026); 
* Imposta di successione: None (2025) -> None (2026); 
* Imposta di successione: None (2025) -> None (2026); 

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace SmGlobal.F2Gifts11
open TaxKernel TaxKernel.Global

def name : String := "4300 Imposta di successione (F2)"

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
  [{ rels := [.spouse, .child, .grandchild, .parent, .sibling], kinds := [.inheritance], tax := "Imposta di successione", rate := some { bands := [{ fixed := 100 }], rateDen := 1, whole := true }, statute := "Legge 84/1981 (imposta di successione) art. 2, tariffa: direct line, spouse, brothers and sisters: EUR 100 fixed" },
   { rels := [.nieceNephew], kinds := [.inheritance], tax := "Imposta di successione", rate := some { bands := [{ upTo := 125000, rateNum := 5 }, { upTo := 250000, rateNum := 7 }, { upTo := 500000, rateNum := 9 }, { upTo := 1000000, rateNum := 12 }, { upTo := 1250000, rateNum := 15 }, { upTo := 1750000, rateNum := 18 }, { upTo := 2500000, rateNum := 22 }, { upTo := 4100000, rateNum := 25 }, { rateNum := 30 }], rateDen := 100, minimum := 100 }, statute := "Legge 84/1981 (imposta di successione) art. 2, tariffa: uncles, aunts, nephews, nieces: 5-30 % marginal, at least EUR 100" },
   { rels := [.unrelated], kinds := [.inheritance], tax := "Imposta di successione", rate := some { bands := [{ upTo := 125000, rateNum := 10 }, { upTo := 250000, rateNum := 12 }, { upTo := 500000, rateNum := 15 }, { upTo := 1000000, rateNum := 20 }, { upTo := 1250000, rateNum := 25 }, { upTo := 1750000, rateNum := 30 }, { upTo := 2500000, rateNum := 35 }, { upTo := 4100000, rateNum := 40 }, { rateNum := 45 }], rateDen := 100, minimum := 100 }, statute := "Legge 84/1981 (imposta di successione) art. 2, tariffa: other recipients: 10-45 % marginal, at least EUR 100" },
   { rels := [.otherRelative, .charity], kinds := [.inheritance], tax := "Imposta di successione", unpriced := some "the band of this recipient (great-uncle / grand-nephew or more distant relative; non-profit) is not settled", statute := "Legge 84/1981 (imposta di successione) art. 2, tariffa" },
   { rels := [.spouse, .child, .grandchild, .parent, .sibling, .nieceNephew, .otherRelative, .unrelated, .charity], kinds := [.gift], tax := "Imposta di successione", unpriced := some "the gift tax is not in the research", statute := "Legge 84/1981" }]

def classes26 : List Cls :=
  [{ rels := [.spouse, .child, .grandchild, .parent, .sibling], kinds := [.inheritance], tax := "Imposta di successione", rate := some { bands := [{ fixed := 100 }], rateDen := 1, whole := true }, statute := "Legge 84/1981 (imposta di successione) art. 2, tariffa: direct line, spouse, brothers and sisters: EUR 100 fixed" },
   { rels := [.nieceNephew], kinds := [.inheritance], tax := "Imposta di successione", rate := some { bands := [{ upTo := 125000, rateNum := 5 }, { upTo := 250000, rateNum := 7 }, { upTo := 500000, rateNum := 9 }, { upTo := 1000000, rateNum := 12 }, { upTo := 1250000, rateNum := 15 }, { upTo := 1750000, rateNum := 18 }, { upTo := 2500000, rateNum := 22 }, { upTo := 4100000, rateNum := 25 }, { rateNum := 30 }], rateDen := 100, minimum := 100 }, statute := "Legge 84/1981 (imposta di successione) art. 2, tariffa: uncles, aunts, nephews, nieces: 5-30 % marginal, at least EUR 100" },
   { rels := [.unrelated], kinds := [.inheritance], tax := "Imposta di successione", rate := some { bands := [{ upTo := 125000, rateNum := 10 }, { upTo := 250000, rateNum := 12 }, { upTo := 500000, rateNum := 15 }, { upTo := 1000000, rateNum := 20 }, { upTo := 1250000, rateNum := 25 }, { upTo := 1750000, rateNum := 30 }, { upTo := 2500000, rateNum := 35 }, { upTo := 4100000, rateNum := 40 }, { rateNum := 45 }], rateDen := 100, minimum := 100 }, statute := "Legge 84/1981 (imposta di successione) art. 2, tariffa: other recipients: 10-45 % marginal, at least EUR 100" },
   { rels := [.otherRelative, .charity], kinds := [.inheritance], tax := "Imposta di successione", unpriced := some "the band of this recipient (great-uncle / grand-nephew or more distant relative; non-profit) is not settled", statute := "Legge 84/1981 (imposta di successione) art. 2, tariffa" },
   { rels := [.spouse, .child, .grandchild, .parent, .sibling, .nieceNephew, .otherRelative, .unrelated, .charity], kinds := [.gift], tax := "Imposta di successione", unpriced := some "the gift tax is not in the research", statute := "Legge 84/1981" }]

def classOf (cs : List Cls) (t : Transfer) : Option Cls :=
  cs.find? fun c => c.rels.contains t.relation && c.kinds.contains t.kind && decide (c.minAge ≤ t.recipientAge) && decide (t.recipientAge ≤ c.maxAge)

def base (c : Cls) (t : Transfer) (x : TransferX) : Option Int := if c.real then realPropertyPart t x else some (pos t.statutoryValue)

def chargeOf (c : Cls) (t : Transfer) (x : TransferX) (i : Nat) : Option Charge :=
  match c.unpriced, c.rate, base c t x with
  | none, some r, some b =>
    some (charge .estate c.tax b (fun v => pos (v - c.exempt)) (fun v => r.due v)
      (event := (if t.kind == .gift then "gift " else "inheritance ") ++ toString (i + 1)) (statute := c.statute))
  | _, _, _ => none

def charges (cs : List Cls) (g : CanonGlobal) : List Charge :=
  (transfersX g).zipIdx.filterMap fun ((t, x), i) => (classOf cs t).bind fun c => chargeOf c t x i

def noteOf (c : Cls) (t : Transfer) (x : TransferX) (i : Nat) : Option String :=
  match c.unpriced with
  | some why => some ("4300 " ++ c.tax ++ ": transfer " ++ toString (i + 1) ++ ": not computed: " ++ why)
  | none => if c.rate.isSome && (base c t x).isNone then
      some ("4300 " ++ c.tax ++ ": transfer " ++ toString (i + 1) ++ ": not computed: input absent (\"transfers\"[" ++ toString i ++ "].\"assetKind\")")
    else none

def notesOf (cs : List Cls) (g : CanonGlobal) : List String :=
  ((transfersX g).zipIdx.filterMap fun ((t, x), i) => (classOf cs t).bind fun c => noteOf c t x i).eraseDups

def family25 : Family := { name := name, covers := [.estate], run := fun _ g _ => charges classes25 g }
def family26 : Family := { name := name, covers := [.estate], run := fun _ g _ => charges classes26 g }
def notes25 (g : CanonGlobal) : List String := notesOf classes25 g
def notes26 (g : CanonGlobal) : List String := notesOf classes26 g

#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"spouse\"}]}") == [100]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"nieceNephew\"}]}") == [97500]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"unrelated\"}]}") == [165000]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"otherRelative\"}]}") == []
#guard (notes25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"otherRelative\"}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"spouse\"}]}") == []
#guard (notes25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"spouse\"}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"spouse\"}]}") == [100]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"nieceNephew\"}]}") == [97500]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"unrelated\"}]}") == [165000]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"otherRelative\"}]}") == []
#guard (notes26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"otherRelative\"}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"spouse\"}]}") == []
#guard (notes26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"transfers\":[{\"kind\":\"gift\",\"value\":1000000,\"relation\":\"spouse\"}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []

end SmGlobal.F2Gifts11
