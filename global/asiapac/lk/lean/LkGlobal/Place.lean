import TaxKernel.Global2.InputVocab
/-!
# LkGlobal.Place (L057, reviewer D9 2026-12-12)
The places the Sri Lankan rules name in a purchase's `region` text, read once by `LkPlace.ofText`: unstated (empty), the
Western Province (`Western Province`, `WP`, `Colombo`, `Gampaha`, `Kalutara`, as `isWesternProvince` read them); any
other text is `other`, kept as given.
-/
namespace LkGlobal

inductive LkPlace where
  | unstated | westernProvince
  | other (text : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def LkPlace.ofText : String → LkPlace
  | "" => .unstated
  | "Western Province" | "WP" | "Colombo" | "Gampaha" | "Kalutara" => .westernProvince
  | t => .other t

-- provenance: regression (the reader on the forms the rules accepted)
#guard ["", "Western Province", "WP", "Colombo", "Gampaha", "Kalutara", "Kandy", "colombo"].map LkPlace.ofText ==
  [.unstated, .westernProvince, .westernProvince, .westernProvince, .westernProvince, .westernProvince, .other "Kandy", .other "colombo"]

-- provenance: regression (the typed reads agree with the text tests they replaced)
#guard ["", " ", "Western Province", "western province", "WP", "wp", "Colombo", "Gampaha", "Kalutara", "Kandy", "Galle"].all fun r =>
  (["Western Province", "WP", "Colombo", "Gampaha", "Kalutara"].contains r == (LkPlace.ofText r == .westernProvince)) &&
  ((r == "") == (LkPlace.ofText r == .unstated))

/-- L057 (reviewer D10 2026-12-12): a place the reader declares (not `other` text). -/
def LkPlace.declared : LkPlace → Bool
  | .other _ => false | _ => true

/-- L057 (reviewer D10 2026-12-12): every `region` of the line (assets, purchases, the company, its vehicles) that this
reader does not declare, named in `"assumedInputs"`: no rule of the model by place meets it (before, it was silently
none of the places). -/
def placeNotes (g : TaxKernel.Global.CanonGlobal) : List String :=
  TaxKernel.Global.regionNotes "LkPlace (Western Province, WP, Colombo, Gampaha, Kalutara)" (fun r => (LkPlace.ofText r).declared) g

-- provenance: regression (an undeclared region is reported, a declared one is not)
#guard (placeNotes { (default : TaxKernel.Global.CanonGlobal) with company := { region := "elsewhere-D10" } }).length == 1
  && (placeNotes { (default : TaxKernel.Global.CanonGlobal) with company := { region := "Colombo" } }).isEmpty

end LkGlobal
