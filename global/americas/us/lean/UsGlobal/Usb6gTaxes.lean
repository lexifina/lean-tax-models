import UsGlobal.Pit

/-!
# MD, NC: rules added (30 Nov 2026)

Rows from uscov/TODO.tsv. Every rule here charges only when its input key is present on the household, the
line or the company, so lines without the key are unchanged. Quote each provision in a comment above its rule.

| Key | Provision |
|---|---|
-/
namespace UsGlobal.Usb6gTaxes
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

/-! ## Rules: assembled by uscov/assemble.py; snippets in rowtasks/usb6g/ -/

-- snippet 7e2bbc98
-- USC-MD-7e2bbc98 | Md. Code, Tax-Gen. § 11-104(a)(1)-(2)
def r_7e2bbc98 (g : CanonGlobal) : List Charge :=
  match input g "mdSalesUseTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Maryland sales and use tax" (pos (intField o "taxablePrice")) id (fun x => bpOf x 600)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 11-104(a)(1)-(2); {g.year}")]

def family : Family :=
  { name := "1200 usb6g rules (stated amounts)",
    covers := [],
    run := fun _ g _ => r_7e2bbc98 g }

def families : List Family := [family]

end UsGlobal.Usb6gTaxes
