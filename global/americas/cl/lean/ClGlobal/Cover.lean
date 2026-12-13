import ClGlobal.Capital
import ClGlobal.Corporate
import ClGlobal.Transfers
import TaxKernel.Keys
import TaxKernel.KeyRead
import ClGlobal.FamilyIds

/-!
# Chile: optional inputs read by the 2025 model and the 2026 key (absent by default)

| Key | Provision |
|---|---|
| disposals[] `marketPresence` | LIR art. 107 N° 1-2 (shares with stock-market presence: 10 % single tax, Ley 21.420); otherwise art. 17 N° 8 (global complementario) |
| disposals[] `bareOwnership`, `usufructBp`, `relatedBuyer`, `marketValue` | LIR art. 17 N° 8 (cost of what is sold; b): sales to related parties outside the 8,000 UF / 10 % regime), Código Tributario art. 64 (appraisal of a price below market value) |
| incomes[] kind "capitalDistribution" {amount, payerRai, payerRex} | LIR art. 14 A N° 2 (imputation order: taxable retained profits first, then exempt, then capital), art. 17 N° 7 (return of paid-in capital) |
| household `dfl2Rent` {amount, homes} | DFL N° 2 (1959) art. 15 as amended by Ley 21.420 (rent of up to two DFL-2 homes per person exempt) |
| transfers[] `bookValue` (unlisted shares or company rights) | Ley 16.271 art. 46 bis (shares and rights valued by their book value) |
| company `mergerStepUp` {amount, marketValue, taxCost, legitimateBusinessReason} | LIR art. 31 N° 9 (goodwill of a merger allocated to non-monetary assets up to their market value), Código Tributario art. 64 last paragraph, arts. 4 bis-4 quinquies |
| company `ivaFixedAssetCredit` {amount, monthsAccumulated} | DL 825 art. 27 bis (refund of the VAT credit on fixed assets accumulated for six consecutive months) |
-/

namespace ClGlobal.Cover
open TaxKernel TaxKernel.Global ClGlobal Lean

def arr (j : Json) : List Json := match j with | .arr a => a.toList | _ => []
def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok .null => false | .ok _ => true | .error _ => false
def co (g : CanonGlobal) : Json := g.raw.getObjValD TaxKernel.K.«company».name
def bp (x r : Int) : Int := divR .down (x * r) BP

def dispKeys : List String := ["marketPresence", "bareOwnership", "relatedBuyer"]

/-- The disposals as the statute reads them. -/
def statDisposal (d : Disposal) (j : Json) : Disposal :=
  let d := if TaxKernel.K.«marketPresence».has j then
      (if TaxKernel.K.«marketPresence».bool j then { d with kind := .listedShares, listed := true } else { d with listed := false }) else d
  let d := if TaxKernel.K.«bareOwnership».bool j then
      let u := clamp 0 BP (TaxKernel.K.«usufructBp».int j)
      let cost := d.cost - bp d.cost u
      let floor := if TaxKernel.K.«marketValue».has j then TaxKernel.K.«marketValue».int j - bp (TaxKernel.K.«marketValue».int j) u else 0
      { d with cost, proceeds := if TaxKernel.K.«relatedBuyer».bool j then max d.proceeds floor else d.proceeds } else d
  if TaxKernel.K.«relatedBuyer».bool j && d.kind.isRealEstate then { d with kind := .other } else d

def forCapital (g : CanonGlobal) : CanonGlobal :=
  let js := arr (g.raw.getObjValD TaxKernel.K.«disposals».name)
  if js.length != g.disposals.length || !(js.any fun j => dispKeys.any (has j ·)) then g else
  { g with disposals := (g.disposals.zip js).map fun (d, j) => statDisposal d j }

/-- Ley 16.271 art. 46 bis: unlisted shares and company rights at book value. -/
def forTransfers (g : CanonGlobal) : CanonGlobal :=
  let js := arr (g.raw.getObjValD TaxKernel.K.«transfers».name)
  if js.length != g.transfers.length || !(js.any fun j => TaxKernel.K.«bookValue».has j) then g else
  { g with transfers := (g.transfers.zip js).map fun (t, j) => if TaxKernel.K.«bookValue».has j then { t with assessed := pos (TaxKernel.K.«bookValue».int j) } else t }

/-- LIR art. 31 N° 9: goodwill allocated to the asset sold, up to its market value less its tax cost, deducted when the
reorganisation has a legitimate business reason (Código Tributario art. 64 last paragraph). -/
def stepUp (g : CanonGlobal) : Int :=
  let s := (co g).getObjValD TaxKernel.K.«mergerStepUp».name
  if !TaxKernel.K.«mergerStepUp».has (co g) || !TaxKernel.K.«legitimateBusinessReason».bool s true then 0 else
  min (pos (TaxKernel.K.«amount».int s)) (pos (TaxKernel.K.«marketValue».int s (TaxKernel.K.«amount».int s + TaxKernel.K.«taxCost».int s) - TaxKernel.K.«taxCost».int s))

def forCorporate (g : CanonGlobal) : CanonGlobal :=
  let d := stepUp g
  if d == 0 then g else { g with company := { g.company with profit := g.company.profit - d } }

def keyed (g : CanonGlobal) : Bool :=
  (arr (g.raw.getObjValD TaxKernel.K.«disposals».name)).any (fun j => dispKeys.any (has j ·))
  || (arr (g.raw.getObjValD TaxKernel.K.«transfers».name)).any (fun j => TaxKernel.K.«bookValue».has j)
  || (arr (g.raw.getObjValD TaxKernel.K.«incomes».name)).any (fun j => TaxKernel.K.«kind».str j == "capitalDistribution" || TaxKernel.K.«firstCategoryRateBp».has j)
  || TaxKernel.K.«dfl2Rent».has (g.raw.getObjValD TaxKernel.K.«household».name) || TaxKernel.K.«mergerStepUp».has (co g) || TaxKernel.K.«ivaFixedAssetCredit».has (co g)

def dfl2ExemptRent (g : CanonGlobal) : Int :=
  let household := g.raw.getObjValD TaxKernel.K.«household».name
  let rent := household.getObjValD TaxKernel.K.«dfl2Rent».name
  let homes := TaxKernel.K.«homes».int rent 1
  if !TaxKernel.K.«dfl2Rent».has household || homes ≤ 0 then 0
  else divR .down (pos (TaxKernel.K.«amount».int rent) * min 2 homes) homes

def coverF (pitOf : List String → HouseholdLine → Int) : Family :=
  { name := "1100/5111 optional inputs (distributions, DFL-2 rent, VAT refunds)", covers := [],
    run := fun args g _ =>
      if !keyed g then [] else
      if g.entity == .company then
        let v := (co g).getObjValD TaxKernel.K.«ivaFixedAssetCredit».name
        if TaxKernel.K.«ivaFixedAssetCredit».has (co g) && TaxKernel.K.«monthsAccumulated».int v 0 ≥ 6 then
          [flatCharge .vat "IVA: refund of the credit on fixed assets" (-(pos (TaxKernel.K.«amount».int v)))
            (statute := "DL 825 art. 27 bis: a VAT credit from the purchase or import of fixed assets accumulated for six consecutive months is refunded")]
        else []
      else
        let incs := arr (g.raw.getObjValD TaxKernel.K.«incomes».name)
        let dist := incs.filter fun j => TaxKernel.K.«kind».str j == "capitalDistribution"
        let divs := incs.filter fun j => TaxKernel.K.«kind».str j != "capitalDistribution" && TaxKernel.K.«firstCategoryRateBp».has j
        -- (amount taxed, first-category rate it bore)
        let items : List (Int × Int) := dist.map (fun j => (min (pos (TaxKernel.K.«amount».int j)) (pos (TaxKernel.K.«payerRai».int j)), TaxKernel.K.«firstCategoryRateBp».int j 2700))
          ++ divs.map (fun j => (pos (TaxKernel.K.«amount».int j), TaxKernel.K.«firstCategoryRateBp».int j))
        let taxable := isum (items.map (·.1))
        let gross := isum (items.map fun (d, t) => divR .down (d * BP) (BP - clamp 0 9000 t))
        let credit := gross - taxable
        let rest := isum (dist.map fun j => pos (TaxKernel.K.«amount».int j)) - isum ((dist.map fun j => min (pos (TaxKernel.K.«amount».int j)) (pos (TaxKernel.K.«payerRai».int j))))
        let exempt := dfl2ExemptRent g
        (if items.isEmpty then [] else
          [charge .pit "Global complementario: dividends and distributions imputed to taxable retained profits" (taxable + rest) (fun _ => gross)
            (fun _ => stackedTax (pitOf args) g.household { rentalIncome := gross } - divR .down (credit * 6500) BP)
            (statute := "LIR art. 54 N° 1 (dividends in the global complementario, grossed up by the first-category tax), art. 56 N° 3 (first-category credit; 35 % of it restored under the art. 14 A regime); art. 14 A N° 2 (distributions imputed first to the taxable retained profits, RAI, then to exempt income, then to capital), art. 17 N° 7 (return of capital not income); stacked on the 1.x global complementario")])
        ++ (if exempt == 0 then [] else
          [charge .pit "Global complementario: DFL-2 rent exempt" exempt id
            (fun _ => stackedTax (pitOf args) g.household { rentalIncome := -exempt })
            (statute := "DFL N° 2 (1959) art. 15 as amended by Ley 21.420 (2022): rent of up to two DFL-2 homes per person exempt (the given rent is included in rentalIncome)")]) }

def wrapFam (f : Family) : Family :=
  if f.id == some ClGlobal.FamilyIds.fam1100MayorValor then { f with run := fun a g p => if !keyed g then f.run a g p else f.run a (forCapital g) p }
  else if f.covers.contains .estate then { f with run := fun a g p => if !keyed g then f.run a g p else f.run a (forTransfers g) p }
  else if f.id == some ClGlobal.FamilyIds.fam1200PrimeraCategoriaImpuestoAdicional then { f with run := fun a g p => if !keyed g then f.run a g p else f.run a (forCorporate g) p }
  else f

def unsupported (g : CanonGlobal) : List String :=
  if !keyed g then [] else
  ["optional inputs: market presence, bare ownership and related-party sales read per disposal; capital distributions imputed to RAI only (REX, the SAC credit balance and the art. 14 A N° 2 order within the year simplified)"]

def wrapModel (pitOf : List String → HouseholdLine → Int) (m : GlobalModel) : GlobalModel :=
  { m with families := m.families.map wrapFam ++ [coverF pitOf],
           unsupported := fun a g => m.unsupported a g ++ unsupported g }

end ClGlobal.Cover


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: 10000 bp = 100 %, so 2,000 bp of 250,000 is 50,000)
example : ClGlobal.Cover.bp 250000 2000 = 50000 := by decide
-- provenance: property (independent expected value: 10000 bp = 100 % leaves the amount unchanged)
example : ClGlobal.Cover.bp 12345 10000 = 12345 := by decide
-- provenance: property (independent expected value: 1 bp of 10,000 is 1)
example : ClGlobal.Cover.bp 10000 1 = 1 := by decide
-- B1 helper tests: end
