import UsGlobal.Pit

/-!
# TX, TN: rules added (30 Nov 2026)

Rows from uscov/TODO.tsv. Every rule here charges only when its input key is present on the household, the
line or the company, so lines without the key are unchanged. Quote each provision in a comment above its rule.

| Key | Provision |
|---|---|
-/
namespace UsGlobal.Usb3gTaxes
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

def arr (j : Json) : List Json := match j with | .arr a => a.toList | _ => []

def yearOk (g : CanonGlobal) : Bool := g.year == 2025 || g.year == 2026

/-- The object under `k`: household first, then the line's top level, then the company record. -/
def input (g : CanonGlobal) (k : String) : Option Json :=
  if has g.household.raw k then some (g.household.raw.getObjValD k)
  else if has g.raw k then some (g.raw.getObjValD k)
  else
    let c := g.raw.getObjValD "company"
    if has c k then some (c.getObjValD k) else none

/-- `x` times a rate in basis points (100 = 1 %), rounded half up; negative bases count as 0. -/
def bpOf (x r : Int) : Int := divR .halfUp (pos x * r) 10000

/-! ## Rules: assembled by uscov/assemble.py; snippets in rowtasks/usb3g/ -/

-- snippet 9ee483fa
-- USC-TN-9ee483fa | Tenn. Code Ann. § 67-4-409(a)(6)
def r_9ee483fa (g : CanonGlobal) : List Charge :=
  match input g "tnQuitclaimTransfer" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Tennessee quitclaim deed transfer tax" (pos (intField o "actualConsideration")) id
       (fun x => x * 37 / 10000)
       (level := .state) (statute := s!"Tenn. Code Ann. § 67-4-409(a)(6); {g.year}")]

-- snippet aefba536
-- USC-TN-aefba536 | Tenn. Code Ann. § 55-4-116(a)(1)(A)-(B)
def r_aefba536 (g : CanonGlobal) : List Charge :=
  match input g "tnEvSupplementalFee" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .other s!"Tennessee electric vehicle supplemental fee" (pos (intField o "vehicles")) id
       (fun n => n * (if g.year == 2025 then 200 else 274))
       (level := .state) (statute := s!"Tenn. Code Ann. § 55-4-116(a)(1)(A)-(B); {g.year}")]

-- snippet b07012a9
-- USC-TN-b07012a9 | Tenn. Code Ann. § 67-7-203
def r_b07012a9 (g : CanonGlobal) : List Charge :=
  match input g "tnMineralSeverance" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Tennessee county mineral severance tax" (pos (intField o "tons")) id
       (fun x => x * min (pos (intField o "centsPerTon")) 15 / 100)
       (level := .local) (statute := s!"Tenn. Code Ann. § 67-7-203; {g.year}")]

-- snippet d99885dc
-- USC-TN-d99885dc | Tenn. Code Ann. §§ 55-4-111(a)(1), 55-4-103
def r_d99885dc (g : CanonGlobal) : List Charge :=
  match input g "tnPassengerVehicleReg" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .other s!"Tennessee passenger vehicle registration fee" (pos (intField o "vehicles")) id
       (fun n => n * 2650 / 100)
       (level := .state) (statute := s!"Tenn. Code Ann. §§ 55-4-111(a)(1), 55-4-103; {g.year}")]

-- snippet e020b50a
-- USC-TN-e020b50a | Tenn. Code Ann. § 55-4-111(a)(1) Class (A)
def r_e020b50a (g : CanonGlobal) : List Charge :=
  match input g "tnMotorcycleReg" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .other s!"Tennessee motorcycle registration fee" (pos (intField o "vehicles")) id
       (fun n => n * 1675 / 100)
       (level := .state) (statute := s!"Tenn. Code Ann. § 55-4-111(a)(1) Class (A); {g.year}")]

def family : Family :=
  { name := "1200 usb3g rules (stated amounts)",
    covers := [],
    run := fun _ g _ => r_9ee483fa g ++ r_aefba536 g ++ r_b07012a9 g ++ r_d99885dc g ++ r_e020b50a g }

def families : List Family := [family]

end UsGlobal.Usb3gTaxes
