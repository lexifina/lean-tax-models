import R4Common

/-! # CG 2025: Other (P3-P7; generated from specs/pkgs/cg.json)

Taxe sur les véhicules de tourisme des sociétés (annual: 200 000 F up to 9 CV, 500 000 F above) (CGI tome 1 (finances.gouv.cg edition; edition date not established), l. 5001-5050 art. 171-A to 171-G (art. 171-F: Loi n° 05/96 du 2 mars 1996). The finance laws held (Journal officiel special editions 2022-2025 incl. LF 2025, Loi n° 47-2024) contain no amendment of art. 171-A to 171-G (searched); B as the code edition is undated): art. 171-F: 'deux cent mille (200.000) francs par voiture imposable dont la puissance est inférieure ou égale à 09 CV, et 500.000 francs par voiture imposable dont la puissance est supérieure à 09 CV'; art. 171-D: cars first put into circulation more than 10 years before 1 January exempt; art. 171-E: annual, 1 January - 31 December. Households: the communal taxe sur les véhicules à moteur (art. 355-359) at rates fixed by municipal deliberation (art. 358), not modelled (nil tariff here). Worked case (hand): a company with cars of 9 and 12 CV -> 200 000 + 500 000 = 700 000. -/

namespace CgGlobal
open TaxKernel TaxKernel.Global

def tvts : Family :=
  R4.vehicleFamily "Taxe sur les véhicules de tourisme des sociétés (annual: 200 000 F up to 9 CV, 500 000 F above)" { bands := [], top := 0 } (some { bands := [(9, 200000)], top := 500000 }) "CGI tome 1 (finances.gouv.cg edition; edition date not established), l. 5001-5050 art. 171-A to 171-G (art. 171-F: Loi n° 05/96 du 2 mars 1996). The finance laws held (Journal officiel special editions 2022-2025 incl. LF 2025, Loi n° 47-2024) contain no amendment of art. 171-A to 171-G (searched); B as the code edition is undated"

def tvtsT0 : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, raw := (Lean.Json.parse "{\"company\": {\"vehicles\": [{\"fiscalHp\": 9}, {\"fiscalHp\": 12}]}}").toOption.getD Lean.Json.null }
#guard ((tvts.run [] tvtsT0 []).map (·.due)) == [200000, 500000]
def tvtsT1 : CanonGlobal := { id := "h", household := { id := "h" }, raw := (Lean.Json.parse "{\"assets\": [{\"kind\": \"vehicle\", \"value\": 1, \"fiscalHp\": 9}]}").toOption.getD Lean.Json.null }
#guard ((tvts.run [] tvtsT1 []).map (·.due)) == [0]

/-- CGI tome 2, livre 1 (finances.gouv.cg edition), art. 238: gifts inter vivos bear the duties of art. 243 for
transfers on death; art. 239: earlier gifts by the same donor are added to place the new one in the higher bands;
art. 241: a manual gift is dutiable when an act holds the donee's declaration of it or its judicial recognition;
art. 243: duty on each heir's or donee's net share, by degree of kinship, in the bands 1-200 000, 200 001-1 000 000,
1 000 001-2 000 000 and above: direct line and spouses exempt; brothers and sisters 10/18/22/25 %; uncles, aunts,
nephews and nieces 13/22/25/27 %; great-uncles, great-aunts, grand-nephews and first cousins 15/24/26/30 % (here
`otherRelative`); kin beyond the fourth degree and non-relatives 18/28/30/35 %. LF 2026 (Loi 42-2025) amends
arts. 8 bis, 8 ter, 226, 259 and 263 of tome 2, not arts. 238-243. A gift record is dutiable when it carries
`cgDeclaredGift` true (a deed of gift, or a declared or judicially recognised manual gift); an inheritance always.
Not modelled: the reductions of art. 247 and the 25 % reduction for a gift by marriage contract. -/
def mgSched (r : Relation) : Option Schedule :=
  match r with
  | .spouse | .child | .grandchild | .parent => none
  | .sibling => some (Schedule.ofList [(0, 1000), (200000, 1800), (1000000, 2200), (2000000, 2500)])
  | .nieceNephew => some (Schedule.ofList [(0, 1300), (200000, 2200), (1000000, 2500), (2000000, 2700)])
  | .otherRelative => some (Schedule.ofList [(0, 1500), (200000, 2400), (1000000, 2600), (2000000, 3000)])
  | _ => some (Schedule.ofList [(0, 1800), (200000, 2800), (1000000, 3000), (2000000, 3500)])

def mutGratuit : Family :=
  { name := "4300 Droits de mutation à titre gratuit (CGI tome 2 arts. 238-243)", covers := [.estate],
    run := fun _ g _ => if g.entity == .company then [] else
      let raws := (arrField g.raw "transfers").toList
      (g.transfers.zipIdx.filter fun (t, i) =>
          t.kind != .gift || boolField ((raws[i]?).getD Lean.Json.null) "cgDeclaredGift").filterMap fun (t, i) =>
        match mgSched t.relation with
        | none => none
        | some s =>
          let prior := isum (t.prior.map (·.1))
          some (charge .estate (if t.kind == .gift then "Droit de donation" else "Droit de mutation par décès") (pos t.value) id
            (fun v => s.tax {} (prior + v) - s.tax {} prior) (event := s!"transfer {i + 1}")
            (statute := "CGI tome 2, livre 1, arts. 238, 239, 241, 243 (unchanged by LF 2026 Loi 42-2025)")) }

def otherNotes (g : CanonGlobal) : List String :=
  []

end CgGlobal
