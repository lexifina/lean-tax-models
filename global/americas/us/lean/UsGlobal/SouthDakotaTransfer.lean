import UsGlobal.Pit

/-!
# South Dakota real estate transfer fee, 2026 (SDCL 43-4-21)

Official text read: South Dakota Codified Laws 43-4-21 (sdlegislature.gov/api/Statutes/43-4-21.html, sha256
4fc93456f63feef4, read 4 Dec 2026): "A fee is hereby imposed at the rate of fifty cents for each
five hundred dollars of value or fraction thereof upon the privilege of transferring title to real property in the State
of South Dakota, which fee shall be paid by the grantor." (Source: SL 1968, ch 27, § 2; no later amendment.)

Input (household, line or company): `sdRealEstateTransfer` {`value`, `exempt` (a transfer exempt under SDCL 43-4-22,
stated)}. The fee is charged to the grantor (the line that gives the key).
-/
namespace UsGlobal.SouthDakotaTransfer
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

def input (g : CanonGlobal) (k : String) : Option Json :=
  if has g.household.raw k then some (g.household.raw.getObjValD k)
  else if has g.raw k then some (g.raw.getObjValD k)
  else
    let c := g.raw.getObjValD "company"
    if has c k then some (c.getObjValD k) else none

/-- 50 cents for each $500 of value or fraction, in cents. -/
def feeCents (value : Int) : Int := ((pos value + 499) / 500) * 50

#guard feeCents 400000 == 40000
#guard feeCents 400001 == 40050
#guard feeCents 0 == 0

def charges (g : CanonGlobal) : List Charge :=
  match input g "sdRealEstateTransfer" with
  | none => []
  | some o =>
    if g.year != 2026 || boolField o "exempt" false then [] else
    let v := pos (intField o "value")
    if v == 0 then [] else
    let c := feeCents v
    [charge .transactions "South Dakota real estate transfer fee" v id (fun _ => divR .halfUp c 100) (level := .state)
      (statute := s!"SDCL 43-4-21: fifty cents for each $500 of value or fraction, paid by the grantor; value {v} -> {c} cents; 2026")]

def family : Family :=
  { name := "1331 South Dakota real estate transfer fee (us1)",
    covers := [],
    run := fun _ g _ => charges g }

def families : List Family := [family]

end UsGlobal.SouthDakotaTransfer
