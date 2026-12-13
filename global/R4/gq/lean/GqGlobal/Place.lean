import TaxKernel.Global2.InputVocab
/-!
# GqGlobal.Place (L057, reviewer D9 2026-12-12)
The places this model's rules name in a line's `region` text (assets, purchases, vehicles, company), read once by
`GqPlace.ofText`; the rules compare constructors (they compared the text). The forms each constructor takes are the
forms the rules accepted (compared in lower case, as they were); any other text is `other`, kept as given for messages: it is none
of these places, as before. `text` gives the text back (round trip checked on every form).
-/
namespace GqGlobal

inductive GqPlace where
  | unstated | malabo | bata
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def GqPlace.ofText (r : String) : GqPlace :=
  match r.toLower with
  | "" => .unstated
  | "malabo" => .malabo
  | "bata" => .bata
  | _ => .other r

-- provenance: regression (the reader on every form the rules accepted, and on other text)
#guard ["malabo", "bata"].all (fun t => !(GqPlace.ofText t matches .other _ | .unstated))
  && GqPlace.ofText "" == .unstated && GqPlace.ofText "elsewhere" == .other "elsewhere"

/-- L057 (reviewer D10 2026-12-12): a place the reader declares (not `other` text). -/
def GqPlace.declared : GqPlace → Bool
  | .other _ => false | _ => true

/-- L057 (reviewer D10 2026-12-12): every `region` of the line (assets, purchases, the company, its vehicles) that this
reader does not declare, named in `"assumedInputs"`: no rule of the model by place meets it (before, it was silently
none of the places). -/
def placeNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.regionNotes "GqPlace (the places this model's rules name: malabo, bata)" (fun r => (GqPlace.ofText r).declared) g

-- provenance: regression (an undeclared region is reported, a declared one is not)
#guard (placeNotes { (default : TaxKernel.Global.CanonGlobal) with company := { region := "elsewhere-D10" } }).length == 1
  && (placeNotes { (default : TaxKernel.Global.CanonGlobal) with company := { region := "malabo" } }).isEmpty

end GqGlobal
