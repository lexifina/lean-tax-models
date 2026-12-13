/-!
# PsGlobal.Place (L057, reviewer D10 2026-12-12)
This model's rules test only whether a line's `region` is given (the text itself names no place a rule of the model
reads). The text is read once into `PsPlace`: `unstated` (empty) or `named` (kept as given, for messages); the rules
compare constructors (they compared the text with "").
-/
namespace PsGlobal

inductive PsPlace where
  | unstated
  | named (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def PsPlace.ofText (r : String) : PsPlace :=
  if r == "" then .unstated else .named r

-- provenance: regression (the reader on the empty text and on other text)
#guard PsPlace.ofText "" == .unstated && PsPlace.ofText "x" == .named "x" && PsPlace.ofText " " == .named " "

end PsGlobal
