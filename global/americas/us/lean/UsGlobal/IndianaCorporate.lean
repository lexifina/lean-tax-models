import UsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Indiana corporate adjusted gross income tax and financial institutions tax, 2026 (IC 6-3-2-1 (b), IC 6-5.5-2-1)


Official text read (Indiana Department of Revenue, read 4 Dec 2026 from the laptop route; iga.in.gov serves a script
shell only):
- "Tax Types" (in.gov/dor/about/news-publications/our-team/tax-types/, sha256 6c132a479b30855e): "The corporate adjusted
  gross income tax is imposed on a corporation's adjusted gross income. The rate is 4.9%."; "The financial institutions
  tax is imposed on the federal adjusted gross income at the rate of 4.9% for businesses that are engaged in extending
  credit, leasing (when it is the economic equivalent of extending credit) or credit card operations." The page
  describes no utility receipts tax (only its old forms are linked).
- Income Tax Information Bulletin #12 (in.gov/dor/files/ib12.pdf, sha256 a084348c277822e1): corporate rate "After June
  30, 2021 ... 4.9%".

Input (company, `usState` "IN", 2026): `inAdjustedGrossIncome` (apportioned Indiana adjusted gross income) or
`corporateIncome`; `financialInstitution` true charges the financial institutions tax instead (a financial institution
pays that tax in place of the corporate income tax, IC 6-5.5-2-1).
-/
namespace UsGlobal.IndianaCorporate
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

def charges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.year != 2026 then [] else
  let c := g.raw.getObjValD TaxKernel.K.«company».name
  if TaxKernel.K.«usState».str c != "IN" || !(TaxKernel.K.«inAdjustedGrossIncome».has c || TaxKernel.K.«corporateIncome».has c) then [] else
  let et := (TaxKernel.K.«entityType».str c).toLower
  if et == "s_corp" || et == "scorp" || et == "partnership" then [] else
  let base := pos (if TaxKernel.K.«inAdjustedGrossIncome».has c then TaxKernel.K.«inAdjustedGrossIncome».int c else TaxKernel.K.«corporateIncome».int c)
  if base == 0 then [] else
  let fi := TaxKernel.K.«financialInstitution».bool c false
  let name := if fi then "Indiana financial institutions tax" else "Indiana corporate adjusted gross income tax"
  [charge .cit name base id (fun x => divR .halfUp (x * 49) 1000) (level := .state)
    (statute := s!"{if fi then "IC 6-5.5-2-1" else "IC 6-3-2-1 (b)"}; Indiana DOR Tax Types (rate 4.9 %), IB #12: 4.9 % of {base}; tax year 2026")]

def family : Family :=
  { name := "1333 Indiana corporate adjusted gross income and financial institutions taxes",
    covers := [],
    run := fun _ g _ => charges g }

def families : List Family := [family]

end UsGlobal.IndianaCorporate
