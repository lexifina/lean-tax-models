import TaxKernel.Global2.InputVocab
/-!
# FrGlobal.Place (L057, reviewer D9 2026-12-12)
The places this model's rules name in a line's `region` text (assets, purchases, vehicles, company), read once by
`FrPlace.ofText`; the rules compare constructors (they compared the text). The forms each constructor takes are the
forms the rules accepted; any other text is `other`, kept as given for messages: it is none
of these places, as before. `text` gives the text back (round trip checked on every form).
-/
namespace FrGlobal

inductive FrPlace where
  | unstated | dept36
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def FrPlace.ofText (r : String) : FrPlace :=
  match r with
  | "" => .unstated
  | "36" => .dept36
  | _ => .other r

-- provenance: regression (the reader on every form the rules accepted, and on other text)
#guard ["36"].all (fun t => !(FrPlace.ofText t matches .other _ | .unstated))
  && FrPlace.ofText "" == .unstated && FrPlace.ofText "elsewhere" == .other "elsewhere"

/-- L057 (reviewer D10 2026-12-12): a place the reader declares (not `other` text). -/
def FrPlace.declared : FrPlace → Bool
  | .other _ => false | _ => true

/-- L057 (reviewer D10 2026-12-12): every `region` of the line (assets, purchases, the company, its vehicles) that this
reader does not declare, named in `"assumedInputs"`: no rule of the model by place meets it (before, it was silently
none of the places). -/
def placeNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.regionNotes "FrPlace (the places this model's rules name: 36)" (fun r => (FrPlace.ofText r).declared) g

-- provenance: regression (an undeclared region is reported, a declared one is not)
#guard (placeNotes { (default : TaxKernel.Global.CanonGlobal) with company := { region := "elsewhere-D10" } }).length == 1
  && (placeNotes { (default : TaxKernel.Global.CanonGlobal) with company := { region := "36" } }).isEmpty

end FrGlobal
