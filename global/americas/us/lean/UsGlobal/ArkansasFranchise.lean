import UsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Arkansas corporation franchise tax, 2026 (Ark. Code § 26-54-104) 

Official text read: Arkansas Secretary of State, "Annual Corporation Franchise Tax Report 2026" with instructions
(sos.arkansas.gov/uploads/bcs/Corp1_FT_2026.pdf, sha256 7bb8edbb54ce8041, read 4 Dec 2026 from the laptop route):
"8. Assets and Tax Calculation (A.C.A. § 26-54-104(6)(A)) ... b) Tax Calculation: The minimum tax due is $150.
Corporations without authorized stock pay $300. c) Tax Calculation Formula: Step #1: (ARKANSAS ASSETS) / (TOTAL ASSETS)
= (PERCENTAGE) Step #2: (PERCENTAGE) X (AMOUNT FROM LINE 7d) = (ARKANSAS CAPITAL STOCK) Step #3: (ARKANSAS CAPITAL
STOCK) X (.003) = TAX DUE"; line 7 issued and outstanding capital stock at par ("NO PAR VALUE = $25 PER SHARE").

Input (company, `usState` "AR", 2026, a corporation): `capitalStock` (issued and outstanding stock at par, no-par
shares at $25), optional `arkansasAssets` and `totalAssets` (the apportionment; all in Arkansas when absent),
`noAuthorizedStock` true for a corporation without authorized stock. Partnerships and LLCs are left out.
-/
namespace UsGlobal.ArkansasFranchise
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

/-- Tax in cents: 0.3 % of Arkansas capital stock, at least $150; $300 without authorized stock. -/
def taxCents (stock arAssets totAssets : Int) (noStock : Bool) : Int :=
  if noStock then 30000 else
  let arStock := if totAssets > 0 then divR .halfUp (pos stock * min (pos arAssets) totAssets) totAssets else pos stock
  max 15000 (divR .halfUp (arStock * 3) 10)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard taxCents 100000 0 0 false == 30000
#guard taxCents 20000 0 0 false == 15000
#guard taxCents 1000000 500000 1000000 false == 150000
#guard taxCents 0 0 0 true == 30000

def charges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.year != 2026 then [] else
  let c := g.raw.getObjValD TaxKernel.K.«company».name
  if TaxKernel.K.«usState».str c != "AR" || !(TaxKernel.K.«capitalStock».has c || TaxKernel.K.«noAuthorizedStock».bool c false) then [] else
  let et := (TaxKernel.K.«entityType».str c).toLower
  if et == "llc" || et == "partnership" || et == "lp" || et == "llp" then [] else
  let stock := pos (TaxKernel.K.«capitalStock».int c)
  let ar := if TaxKernel.K.«arkansasAssets».has c then pos (TaxKernel.K.«arkansasAssets».int c) else 0
  let tot := if TaxKernel.K.«totalAssets».has c then pos (TaxKernel.K.«totalAssets».int c) else 0
  let noStock := TaxKernel.K.«noAuthorizedStock».bool c false
  let cents := taxCents stock ar tot noStock
  [charge .cit "Arkansas corporation franchise tax" stock id (fun _ => divR .halfUp cents 100) (level := .state)
    (statute := s!"Ark. Code § 26-54-104(6)(A); SOS Annual Corporation Franchise Tax Report 2026: {if noStock then "no authorized stock: $300" else s!"capital stock {stock} x Arkansas assets {ar} / total assets {tot} x .003, minimum $150"} = {cents} cents")]

def family : Family :=
  { name := "1340 Arkansas corporation franchise tax 2026",
    covers := [],
    run := fun _ g _ => charges g }

def families : List Family := [family]

end UsGlobal.ArkansasFranchise
