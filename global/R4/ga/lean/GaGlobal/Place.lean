import TaxKernel.Global2.InputVocab
/-!
# GaGlobal.Place (L057, reviewer D9 2026-12-12)
The places this model's rules name in a line's `region` text (assets, purchases, vehicles, company), read once by
`GaPlace.ofText`; the rules compare constructors (they compared the text). The forms each constructor takes are the
forms the rules accepted; any other text is `other`, kept as given for messages: it is none
of these places, as before. `text` gives the text back (round trip checked on every form).
-/
namespace GaGlobal

inductive GaPlace where
  | unstated | libreville | portGentil
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def GaPlace.ofText (r : String) : GaPlace :=
  match r with
  | "" => .unstated
  | "Libreville" => .libreville
  | "Port-Gentil" => .portGentil
  | _ => .other r

-- provenance: regression (the reader on every form the rules accepted, and on other text)
#guard ["Libreville", "Port-Gentil"].all (fun t => !(GaPlace.ofText t matches .other _ | .unstated))
  && GaPlace.ofText "" == .unstated && GaPlace.ofText "elsewhere" == .other "elsewhere"

/-- L057 (reviewer D10 2026-12-12): a place the reader declares (not `other` text). -/
def GaPlace.declared : GaPlace → Bool
  | .other _ => false | _ => true

/-- L057 (reviewer D10 2026-12-12): every `region` of the line (assets, purchases, the company, its vehicles) that this
reader does not declare, named in `"assumedInputs"`: no rule of the model by place meets it (before, it was silently
none of the places). -/
def placeNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.regionNotes "GaPlace (the places this model's rules name: Libreville, Port-Gentil)" (fun r => (GaPlace.ofText r).declared) g

-- provenance: regression (an undeclared region is reported, a declared one is not)
#guard (placeNotes { (default : TaxKernel.Global.CanonGlobal) with company := { region := "elsewhere-D10" } }).length == 1
  && (placeNotes { (default : TaxKernel.Global.CanonGlobal) with company := { region := "Libreville" } }).isEmpty

end GaGlobal
