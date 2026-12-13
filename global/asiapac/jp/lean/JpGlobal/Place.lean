import TaxKernel.Global2.InputVocab
/-!
# JpGlobal.Place (L057, reviewer D9 2026-12-12)
The places this model's rules name in a line's `region` text (assets, purchases, vehicles, company), read once by
`JpPlace.ofText`; the rules compare constructors (they compared the text). The forms each constructor takes are the
forms the rules accepted; any other text is `other`, kept as given for messages: it is none
of these places, as before. `text` gives the text back (round trip checked on every form).
-/
namespace JpGlobal

inductive JpPlace where
  | unstated | tokyo
  /-- the ISO 3166-2 form "JP-13" that the Tokyo vehicle-tax rows declare (L057, reviewer D20: a constructor of its own, so
  the rules that read `tokyo` from "13" / "Tokyo" stay as they were) -/
  | tokyoIso
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def JpPlace.ofText (r : String) : JpPlace :=
  match r with
  | "" => .unstated
  | "13" => .tokyo
  | "Tokyo" => .tokyo
  | "JP-13" => .tokyoIso
  | _ => .other r

/-- L057 (reviewer D20): the text back (first accepted form). -/
def JpPlace.text : JpPlace → String
  | .unstated => "" | .tokyo => "13" | .tokyoIso => "JP-13" | .other t => t

-- provenance: regression (the reader on every form the rules accepted, and on other text)
#guard ["13", "JP-13"].all (fun t => (JpPlace.ofText t).text == t)
#guard ["13", "Tokyo", "JP-13"].all (fun t => !(JpPlace.ofText t matches .other _ | .unstated))
  && JpPlace.ofText "" == .unstated && JpPlace.ofText "elsewhere" == .other "elsewhere"

/-- L057 (reviewer D10 2026-12-12): a place the reader declares (not `other` text). -/
def JpPlace.declared : JpPlace → Bool
  | .other _ => false | _ => true

/-- L057 (reviewer D10 2026-12-12): every `region` of the line (assets, purchases, the company, its vehicles) that this
reader does not declare, named in `"assumedInputs"`: no rule of the model by place meets it (before, it was silently
none of the places). `tables`: the regions the model's kernel vehicle-tax tables name (they match the text). -/
def placeNotes (tables : List String) (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.regionNotes "JpPlace (the places this model's rules name: 13, Tokyo) or a region a vehicle-tax table of the model names" (fun r => (JpPlace.ofText r).declared || tables.contains r) g

-- provenance: regression (an undeclared region is reported, a declared one is not)
#guard (placeNotes [] { (default : TaxKernel.Global.CanonGlobal) with company := { region := "elsewhere-D10" } }).length == 1
  && (placeNotes [] { (default : TaxKernel.Global.CanonGlobal) with company := { region := "13" } }).isEmpty

end JpGlobal
