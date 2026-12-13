/-!
# UsGlobal.Place (L057, reviewer D10 2026-12-12)
The places the US rules compare a line's `region` with (city and county transfer taxes CA-SM CA-SF CA-BK CA-CC
CA-LA-CONF, Los Angeles CA-LA, San Mateo County CA-San-Mateo, New Jersey NJ, Delaware DE, Washington WA, King County
WA-KING, Florida FL FL-Escambia FL-Miami-Dade, California CA / US-CA), read once by `UsPlace.ofText`; the rules compare
constructors (they compared the text). A `CA-…` or `US-CA-…` text not listed is `caLocality` (California for the
corporate rule, as its prefix test read it; no city rule); any other text is `other`, kept as given. Other US readers
still take the raw region text (NYC class keys, `US-NY-NYC`, local tables); the whole US place vocabulary (these places,
the USPS codes and those readers' places) is reported by UsGlobal/PlaceNotes.lean (reviewer D11): a region no US rule
reads is named in `assumedInputs`.
-/
namespace UsGlobal

inductive UsPlace where
  | unstated
  | «CA»
  | «US-CA»
  | «CA-SM»
  | «CA-SF»
  | «CA-BK»
  | «CA-CC»
  | «CA-LA-CONF»
  | «CA-LA»
  | «CA-San-Mateo»
  | «NJ»
  | «DE»
  | «WA»
  | «WA-KING»
  | «FL»
  | «FL-Escambia»
  | «FL-Miami-Dade»
  | caLocality (text : String)
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def UsPlace.ofText : String → UsPlace
  | "" => .unstated
  | "CA" => .«CA»
  | "US-CA" => .«US-CA»
  | "CA-SM" => .«CA-SM»
  | "CA-SF" => .«CA-SF»
  | "CA-BK" => .«CA-BK»
  | "CA-CC" => .«CA-CC»
  | "CA-LA-CONF" => .«CA-LA-CONF»
  | "CA-LA" => .«CA-LA»
  | "CA-San-Mateo" => .«CA-San-Mateo»
  | "NJ" => .«NJ»
  | "DE" => .«DE»
  | "WA" => .«WA»
  | "WA-KING" => .«WA-KING»
  | "FL" => .«FL»
  | "FL-Escambia" => .«FL-Escambia»
  | "FL-Miami-Dade" => .«FL-Miami-Dade»
  | r => if r.startsWith "CA-" || r.startsWith "US-CA-" then .caLocality r else .other r

/-- California, as the corporate rule's text test read it (`CA`, `US-CA`, any `CA-…` / `US-CA-…`). -/
def UsPlace.isCalifornia : UsPlace → Bool
  | .«CA» => true
  | .«US-CA» => true
  | .«CA-SM» => true
  | .«CA-SF» => true
  | .«CA-BK» => true
  | .«CA-CC» => true
  | .«CA-LA-CONF» => true
  | .«CA-LA» => true
  | .«CA-San-Mateo» => true
  | .caLocality _ => true
  | _ => false

-- provenance: regression (the reader against the text tests it replaced, on every listed form and on other text)
#guard ["", "CA", "US-CA", "CA-SM", "CA-SF", "CA-BK", "CA-CC", "CA-LA-CONF", "CA-LA", "CA-San-Mateo", "NJ", "DE", "WA", "WA-KING", "FL",
  "FL-Escambia", "FL-Miami-Dade", "CA-Fresno", "US-CA-SD", "ca", "US-CA", "WA-PIERCE", "NY", "US-NY-NYC", "CAX", "US-CAX"].all (fun r =>
  (UsPlace.ofText r).isCalifornia == (r == "CA" || r.startsWith "CA-" || r == "US-CA" || r.startsWith "US-CA-"))
#guard ["CA", "US-CA", "CA-SM", "CA-SF", "CA-BK", "CA-CC", "CA-LA-CONF", "CA-LA", "CA-San-Mateo", "NJ", "DE", "WA", "WA-KING", "FL",
  "FL-Escambia", "FL-Miami-Dade"].all (fun t => !(UsPlace.ofText t matches .other _ | .caLocality _ | .unstated))
  && UsPlace.ofText "" == .unstated && UsPlace.ofText "NY" == .other "NY" && UsPlace.ofText "CA-Fresno" == .caLocality "CA-Fresno"

end UsGlobal
