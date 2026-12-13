/-!
# TwGlobal.Place (L057, reviewer D10 2026-12-12)
This model's rules test only whether a line's `region` is given (the text itself names no place a rule of the model
reads). The text is read once into `TwPlace`: `unstated` (empty) or `named` (kept as given, for messages); the rules
compare constructors (they compared the text with "").
-/
namespace TwGlobal

inductive TwPlace where
  | unstated
  | named (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def TwPlace.ofText (r : String) : TwPlace :=
  if r == "" then .unstated else .named r

-- provenance: regression (the reader on the empty text and on other text)
#guard TwPlace.ofText "" == .unstated && TwPlace.ofText "x" == .named "x" && TwPlace.ofText " " == .named " "

end TwGlobal
