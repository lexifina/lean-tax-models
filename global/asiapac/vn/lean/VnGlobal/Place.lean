/-!
# VnGlobal.Place (L057, reviewer D10 2026-12-12)
This model's rules test only whether a line's `region` is given (the text itself names no place a rule of the model
reads). The text is read once into `VnPlace`: `unstated` (empty) or `named` (kept as given, for messages); the rules
compare constructors (they compared the text with "").
-/
namespace VnGlobal

inductive VnPlace where
  | unstated
  | named (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def VnPlace.ofText (r : String) : VnPlace :=
  if r == "" then .unstated else .named r

-- provenance: regression (the reader on the empty text and on other text)
#guard VnPlace.ofText "" == .unstated && VnPlace.ofText "x" == .named "x" && VnPlace.ofText " " == .named " "

end VnGlobal
