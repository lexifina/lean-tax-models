import UsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Illinois property tax outside Cook County: assessment at one-third of fair cash value, equalization, general
homestead and senior exemptions (35 ILCS 200/9-145, 15-170, 15-175, 17-5), 2026 

Official text read: Illinois Department of Revenue, "A comprehensive study of the Illinois Property Tax System FY 2026"
(PTAX-1500, tax.illinois.gov/.../localgovernment/ptax-1500.pdf, sha256 c821f0fc74e0beb1, read 4 Dec 2026 from the laptop
route; ilga.gov does not answer):
- "Because Illinois assesses real property for tax purposes at one-third of its fair cash value"; "in all counties except
  for Cook County, the CCAO has statutory authority to apply equalization factors ... to achieve a uniform level of
  assessments at 33 1/3% of market value"; "When the State issues an equalization factor, all property that is subject
  to equalization receives the same percent increase or decrease."
- General homestead exemption: "the increase in the current year's EAV, above the 1977 EAV, up to a maximum of $10,000 in
  Cook County, $8,000 in counties contiguous to Cook County, and $6,000 in all other counties" ("For assessment years
  2023 and thereafter ... The collar counties increased to $8,000").
- Senior citizens homestead exemption: "The maximum amount of the reduction in EAV is $8,000 in Cook County and counties
  contiguous to Cook County and $5,000 in all other counties."

Input (household, line or company), for property outside Cook County: `ilPropertyNonCook` {`fairCashValue`, `county`,
`multiplier` (state equalization factor, default 1), `taxRatePct` (the composite local rate, stated), `ownerOccupied`
(general homestead exemption, at the county maximum unless `homesteadExemption` gives the amount), `senior` (aged 65 or
more, owner-occupied)}. Counties contiguous to Cook: DuPage, Kane, Lake, McHenry, Will.
-/
namespace UsGlobal.IllinoisPropertyNonCook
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

/-- A JSON number scaled by 10^4, half up. -/
def scaled4 (j : Json) (k : String) (d : Int) : Int :=
  match (j.getObjVal? k).toOption with
  | some (.num n) =>
    if n.exponent ≤ 4 then n.mantissa * ((10 : Int) ^ (4 - n.exponent))
    else divR .halfUp n.mantissa ((10 : Int) ^ (n.exponent - 4))
  | _ => d

def collar (county : String) : Bool :=
  ["dupage", "du page", "kane", "lake", "mchenry", "will"].contains county.toLower

def charges (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilPropertyNonCook» with
  | none => []
  | some o =>
    if g.year != 2026 then [] else
    let county := TaxKernel.K.«county».str o
    if county.toLower == "cook" then [] else
    let fcv := pos (TaxKernel.K.«fairCashValue».int o)
    let mult := scaled4 o "multiplier" 10000          -- x 10^4
    let rate := pos (scaled4 o "taxRatePct" 0)        -- percent x 10^4
    if fcv == 0 || rate == 0 then [] else
    let av := divR .halfUp fcv 3
    let eav := divR .halfUp (av * mult) 10000
    let owner := TaxKernel.K.«ownerOccupied».bool o false
    let gheMax : Int := if collar county then 8000 else 6000
    let ghe := if !owner then 0 else if TaxKernel.K.«homesteadExemption».has o then min gheMax (pos (TaxKernel.K.«homesteadExemption».int o)) else gheMax
    let sen := if owner && TaxKernel.K.«senior».bool o false then (if collar county then 8000 else 5000) else 0
    let taxable := pos (eav - ghe - sen)
    let tax := divR .halfUp (taxable * rate) 1000000
    [charge .propertyRecurrent s!"Illinois property tax ({county} County)" fcv (fun _ => taxable) (fun _ => tax) (level := .local)
      (statute := s!"35 ILCS 200/9-145, 17-5, 15-175, 15-170 (IDOR PTAX-1500 FY 2026): fair cash value {fcv} / 3 = {av}, x multiplier {mult}/10000 = EAV {eav}, less general homestead {ghe} and senior {sen} = {taxable}, x stated rate {rate}/10^6; 2026")]

def family : Family :=
  { name := "1336 Illinois property tax outside Cook County",
    covers := [],
    run := fun _ g _ => charges g }

def families : List Family := [family]

end UsGlobal.IllinoisPropertyNonCook
