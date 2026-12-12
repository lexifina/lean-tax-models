import UsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Indiana sales disclosure form filing fee on a real property conveyance, 2026 (Ind. Code § 6-1.1-5.5-4)


Indiana levies no real estate transfer tax; a conveyance for valuable consideration needs a sales disclosure form, and
the person filing it pays a flat fee to the county auditor.

Official text read: Indiana Department of Local Government Finance, "Sales Disclosure Form Overview" (20 Aug 2025,
in.gov/dlgf/files/2025-presentations/250820-Crisler-Marusaraz-Presentation-Sales-Disclosure-Form-Overview.pdf, sha256
f1ff978efe981be4, read 4 Dec 2026 from the laptop route; iga.in.gov is a script-only site): "A person filing a Sales
Disclosure Form is required to pay a fee of $20 to the county auditor. However, no fee is due if the conveyance is:
1) To a charity. 2) A compulsory transaction as a result for foreclosure or express threat of foreclosure, divorce,
court order, condemnation, or probate. 3) A partition of land between tenants in common, joint tenants, or tenants by
the entirety." (Ind. Code § 6-1.1-5.5-4); "If multiple contiguous parcels are included on one Sales Disclosure Form,
only one filing fee should be collected."

Input (household, line or company): `inSalesDisclosure` {`value` (consideration), `forms` (sales disclosure forms
filed, default 1), `exemptConveyance` true for a charity, compulsory or partition conveyance}.
-/
namespace UsGlobal.IndianaSalesDisclosure
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

def inputByName (g : CanonGlobal) (k : String) : Option Json :=
  if has g.household.raw k then some (g.household.raw.getObjValD k)
  else if has g.raw k then some (g.raw.getObjValD k)
  else
    let c := g.raw.getObjValD TaxKernel.K.«company».name
    if has c k then some (c.getObjValD k) else none

/-- `inputByName` on a declared key of kind `object` (kind-checked; `inputByName` is for keys computed at run time). -/
def input (g : CanonGlobal) (key : TaxKernel.InputKey) (_h : key.kind ∈ TaxKernel.objKinds := by decide) :
    Option Json :=
  inputByName g key.name

def charges (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«inSalesDisclosure» with
  | none => []
  | some o =>
    if g.year != 2026 || TaxKernel.K.«exemptConveyance».bool o false then [] else
    let v := pos (TaxKernel.K.«value».int o)
    let n := if TaxKernel.K.«forms».has o then pos (TaxKernel.K.«forms».int o) else 1
    if n == 0 then [] else
    [flatCharge .transactions "Indiana sales disclosure filing fee" (20 * n) (level := .local)
      (statute := s!"Ind. Code § 6-1.1-5.5-4; DLGF Sales Disclosure Form Overview (2025): $20 per sales disclosure form x {n} to the county auditor; consideration {v}; no Indiana real estate transfer tax; 2026") (base := v)]

def family : Family :=
  { name := "1343 Indiana sales disclosure filing fee 2026",
    covers := [],
    run := fun _ g _ => charges g }

def families : List Family := [family]

end UsGlobal.IndianaSalesDisclosure
