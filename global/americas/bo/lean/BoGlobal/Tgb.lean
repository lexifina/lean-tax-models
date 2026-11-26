import BoGlobal.Pit
import TaxKernel.Global2

/-!
# BO: Impuesto a la Transmisión Gratuita de Bienes (TGB), Ley 843 Título VI (2026-11-23)

Source: Ley 843, Texto Ordenado of the SIN updated to 31.10.2026 (lines
27463-27530, read and R12). Título VI carries no amending note, so the same text holds in 2025 and 2026.
* art. 99: inheritances and gratuitous transfers of property; object "únicamente los bienes muebles, inmuebles, acciones,
  cuotas de capital y derechos sujetos a registro";
* art. 100: the beneficiary pays (natural or legal person);
* art. 101: base = the avalúo of the regulation (taken: the transfer's statutory value, `assessed` when given, else `value`);
* art. 102: a) ascendiente, descendiente y cónyuge 1 %; b) hermanos y sus descendientes 10 %; c) otros colaterales,
  legatarios y donatarios gratuitos 20 %;
* art. 103 b): non-profit institutions exempt (relation `charity`).
Asset kinds (the transfer's `"assetKind"`) in the object: home, realEstate, land, vehicle (registered movables),
listedShares, unlistedShares, business (cuotas de capital); deposits, bonds and pensionFund are outside it (no charge);
`other` or no `"assetKind"`: not computed, listed. The Impuesto a las Transacciones on the same transfer (art. 102
"independientemente") is heading 4400, not this family.
-/

namespace BoGlobal.Tgb
open TaxKernel TaxKernel.Global

def name : String := "Impuesto a la Transmisión Gratuita de Bienes (Ley 843 Título VI)"
def statute : String := "Ley 843 (Texto Ordenado SIN al 31.10.2026) arts. 99-103: 1 % ascendientes, descendientes y cónyuge; 10 % hermanos y sus descendientes; 20 % otros colaterales, legatarios y donatarios gratuitos; base: avalúo (art. 101), taken as the transfer's statutory value"

/-- art. 102: rate in basis points by relation; `none`: exempt (art. 103 b), non-profit institutions). -/
def rateBp : Relation → Option Int
  | .spouse | .child | .grandchild | .parent => some 100
  | .sibling | .nieceNephew => some 1000
  | .otherRelative | .unrelated => some 2000
  | .charity => none

/-- art. 99: in the object (`some true`), outside it (`some false`), not known (`none`). -/
def inObject : Option AssetKind → Option Bool
  | some .home | some .realEstate | some .land | some .vehicle | some .listedShares | some .unlistedShares
  | some .business => some true
  | some .deposits | some .bonds | some .pensionFund => some false
  | _ => none

def due (r v : Int) : Int := divR .down (r * pos v) BP

def charges (g : CanonGlobal) : List Charge :=
  (transfersX g).zipIdx.filterMap fun ((t, x), i) =>
    match rateBp t.relation, inObject x.assetKind with
    | some r, some true =>
      some (charge .estate name t.statutoryValue (fun b => pos b) (fun b => due r b)
        (event := s!"{if t.kind == .gift then "gift" else "inheritance"} {i + 1}") (statute := statute))
    | _, _ => none

def family : Family := { name := "4300 " ++ name, covers := [.estate], run := fun _ g _ => charges g }

def notes (g : CanonGlobal) : List String :=
  let unknown := (transfersX g).zipIdx.filterMap fun ((t, x), i) =>
    if (rateBp t.relation).isSome && (inObject x.assetKind).isNone then
      some s!"4300 {name}: transfer {i + 1} does not say what it transfers (give \"assetKind\"): not computed"
    else none
  let charity := if g.transfers.any (fun t => t.relation == .charity) then
    ["4300 " ++ name ++ ": a transfer to a non-profit institution taken as exempt (art. 103 b): its statutes must meet the condition)"] else []
  unknown ++ charity

def t (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def hh (y : Nat) (tr : String) : CanonGlobal :=
  t ("{\"id\":\"h\",\"year\":" ++ toString y ++ ",\"household\":{\"id\":\"h\",\"adults\":[{\"age\":40}]},\"transfers\":[" ++ tr ++ "]}")
def dues (g : CanonGlobal) : List Int := (family.run [] g []).map (·.due)

-- art. 102 a) 1 %: a home of 1 000 000 inherited by a child; a gift of shares to a spouse
#guard dues (hh 2025 "{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"child\",\"assetKind\":\"home\"}") == [10000]
#guard dues (hh 2026 "{\"kind\":\"gift\",\"value\":300000,\"relation\":\"spouse\",\"assetKind\":\"listedShares\"}") == [3000]
-- b) 10 %: a sibling's vehicle; the avalúo (assessed) is the base when given
#guard dues (hh 2025 "{\"kind\":\"gift\",\"value\":250000,\"assessed\":200000,\"relation\":\"sibling\",\"assetKind\":\"vehicle\"}") == [20000]
-- c) 20 %: land to an unrelated legatee
#guard dues (hh 2025 "{\"kind\":\"inheritance\",\"value\":500000,\"relation\":\"unrelated\",\"assetKind\":\"land\"}") == [100000]
-- outside the object (deposits), exempt (charity), not known (no assetKind: listed)
#guard dues (hh 2025 "{\"kind\":\"gift\",\"value\":500000,\"relation\":\"child\",\"assetKind\":\"deposits\"}") == []
#guard dues (hh 2025 "{\"kind\":\"gift\",\"value\":500000,\"relation\":\"charity\",\"assetKind\":\"home\"}") == []
#guard (notes (hh 2025 "{\"kind\":\"gift\",\"value\":500000,\"relation\":\"charity\",\"assetKind\":\"home\"}")).length == 1
#guard dues (hh 2025 "{\"kind\":\"gift\",\"value\":500000,\"relation\":\"child\"}") == []
#guard (notes (hh 2025 "{\"kind\":\"gift\",\"value\":500000,\"relation\":\"child\"}")).length == 1
#guard (notes (hh 2025 "{\"kind\":\"gift\",\"value\":500000,\"relation\":\"child\",\"assetKind\":\"home\"}")).length == 0
#guard dues (hh 2025 "") == []
-- two transfers: one charge each, rounded down (1 % of 1 234 567 = 12 345)
#guard dues (hh 2025 "{\"kind\":\"inheritance\",\"value\":1234567,\"relation\":\"parent\",\"assetKind\":\"realEstate\"},{\"kind\":\"inheritance\",\"value\":100000,\"relation\":\"nieceNephew\",\"assetKind\":\"unlistedShares\"}") == [12345, 10000]

end BoGlobal.Tgb
