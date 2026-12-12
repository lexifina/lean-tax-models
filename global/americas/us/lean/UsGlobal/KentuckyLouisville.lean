import UsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Louisville Metro occupational license taxes on wages, 2026 (KRS 91.200, 92.281, 67C; school board tax KRS 160.605)


Official text read: Louisville Metro Revenue Commission, "Employers Quarterly Return of Occupational Fees Withheld",
Form W-1, tax year 2026 (louisvilleky.gov/sites/default/files/2026-01/W-1_Form_2026_2.pdf, read 4 Dec 2026 in the laptop
browser): "1. Total wages earned by employees for work that was performed within Louisville Metro, KY ... .0145";
"2. Wages earned by non-resident employees for work that was performed within Louisville Metro, KY"; "3. Total wages
earned by resident employees for work performed within Louisville Metro, KY (Line 1 minus Line 2)"; "5. Total wages
subject to the school board tax (Line 3 - Line 4 [resident ministers]) ... .0075"; "6. Total Tax Due".

So wages for work in Louisville Metro bear 1.45 % (Metro and transit), and a resident's also the 0.75 % school board tax
(2.2 % in all). The generic `kyLocalOccupational` and `kySchoolOltRateBp` inputs (KentuckyTaxes, LocalTaxes) take
stated rates; this module gives the Louisville rates when neither is stated.

Inputs (household, usState "KY", 2026): `workCity` (where the work is done; else `city`) "Louisville"; `city`
"Louisville" (else `resident` false) makes the adults Louisville residents for the school board tax; adult `minister`
true leaves out the school board tax.
-/
namespace UsGlobal.KentuckyLouisville
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

def arr (j : Json) : List Json := match j with | .arr a => a.toList | _ => []

def isLou (s : String) : Bool := let l := s.toLower; l == "louisville" || l == "louisville metro" || l == "louisville/jefferson county"

def charges (g : CanonGlobal) : List Charge :=
  let h := g.household.raw
  if g.entity == .company || g.year != 2026 || TaxKernel.K.«usState».str h != "KY" then [] else
  if TaxKernel.K.«kyLocalOccupational».has h || TaxKernel.K.«kySchoolOltRateBp».has h then [] else
  let work := if TaxKernel.K.«workCity».has h then TaxKernel.K.«workCity».str h else TaxKernel.K.«city».str h
  if !isLou work then [] else
  let resident := isLou (TaxKernel.K.«city».str h) && TaxKernel.K.«resident».bool h true
  let raws := arr (h.getObjValD TaxKernel.K.«adults».name)
  (g.household.adults.zipIdx).filterMap fun (a, i) =>
    if a.wages ≤ 0 then none else
    let j := (raws[i]?).getD Json.null
    let school := resident && !TaxKernel.K.«minister».bool j false
    let rate : Int := 145 + (if school then 75 else 0)   -- basis points
    let tax := divR .halfUp (pos a.wages * rate) 10000
    some (charge .pit "Louisville Metro occupational license tax" (pos a.wages) id (fun _ => tax) (level := .local)
      (event := s!"adult {i + 1}")
      (statute := s!"KRS 91.200, 92.281, 160.605; Louisville Metro Revenue Commission Form W-1 (2026): 1.45 % on wages for work in Louisville Metro{if school then " + 0.75 % school board tax (resident)" else " (non-resident: no school board tax)"} = {rate} bp of {a.wages}"))

def family : Family :=
  { name := "1335 Louisville Metro occupational license taxes",
    covers := [],
    run := fun _ g _ => charges g }

def families : List Family := [family]

end UsGlobal.KentuckyLouisville
