import ItGlobal.Pit
import ItGlobal.Corporate
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Italy: optional inputs read by the 2025 model and the 2026 key (absent by default)

| Key | Provision |
|---|---|
| household `buildingBonus` {spending, rateBp, instalments, transferred} | DL 34/2020 art. 119 (as amended by L. 213/2023 and L. 207/2024: 65 % in 2025), art. 121 (transfer of the credit) |
| disposals[] `stepUpValue`, `stepUpThisYear` | L. 448/2001 arts. 5, 7 and L. 207/2024 art. 1 c. 778 (substitute tax of 18 % on the appraised value of shares and land, which becomes the cost) |
| transfers[] `governmentBondsValue` | D.Lgs. 346/1990 art. 12 c. 1 h) (government securities outside the inheritance and gift tax base) |

A line without these keys gives the same output as before (compat evidence: cover/WA/compat/IT.txt). "As if" amounts
are the released model's own total on the line with the stated change, less its total on the line as given.
-/

namespace ItGlobal.Cover
open TaxKernel TaxKernel.Global Lean

def arr (j : Json) : List Json := match j with | .arr a => a.toList | _ => []
def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok .null => false | .ok _ => true | .error _ => false
def co (g : CanonGlobal) : Json := g.raw.getObjValD TaxKernel.K.«company».name
def bp (x r : Int) : Int := divR .down (x * r) BP
def adultsOf (g : CanonGlobal) : List Json := arr (g.household.raw.getObjValD TaxKernel.K.«adults».name)
def flagged (g : CanonGlobal) (f : String) : Bool := (strList (co g) "flags").contains f

/-- The line with adult `i`'s `wages` / `selfEmployment` / `pension` set by `f` (the HouseholdLine, its raw line and the
household object of the global line). -/
def setAdult (g : CanonGlobal) (i : Nat) (k : String) (f : Int → Int) : CanonGlobal :=
  let upd (a : Adult) : Adult :=
    if k == "wages" then { a with wages := f a.wages } else if k == "selfEmployment" then { a with selfEmployment := f a.selfEmployment }
    else { a with pension := f a.pension }
  let rawAdults (j : Json) : Json := match j.getObjValD TaxKernel.K.«adults».name with
    | .arr xs => j.setObjVal! TaxKernel.K.«adults».name (Json.arr (xs.toList.zipIdx.map (fun (aj, n) =>
        if n == i then aj.setObjVal! k (toJson (f (intField aj k))) else aj)).toArray)
    | _ => j
  let c := g.household
  let c := { c with adults := c.adults.zipIdx.map (fun (a, n) => if n == i then upd a else a), raw := rawAdults c.raw }
  let r := match g.raw.getObjVal? TaxKernel.K.«household».name with
    | .ok h => g.raw.setObjVal! TaxKernel.K.«household».name (rawAdults h)
    | .error _ => g.raw
  { g with household := c, raw := r }

/-- The released model's total on `g'` less its total on `g`. -/
def asIf (m : GlobalModel) (args : List String) (g g' : CanonGlobal) : Int :=
  (m.computeGlobal args g').total - (m.computeGlobal args g).total

def withProfit (g : CanonGlobal) (p : Int) : CanonGlobal :=
  { g with company := { g.company with profit := p }, raw := match g.raw.getObjVal? TaxKernel.K.«company».name with
    | .ok c => g.raw.setObjVal! TaxKernel.K.«company».name (c.setObjVal! TaxKernel.K.«profit».name (toJson p)) | .error _ => g.raw }


def keyed (g : CanonGlobal) : Bool :=
  TaxKernel.K.«buildingBonus».has g.household.raw || (arr (g.raw.getObjValD TaxKernel.K.«disposals».name)).any (has · "stepUpValue")
  || (arr (g.raw.getObjValD TaxKernel.K.«transfers».name)).any (has · "governmentBondsValue")

def coverF (m : GlobalModel) (y : Nat) : Family :=
  { name := "1100 optional inputs (building works deduction, step-up)", covers := [],
    run := fun args g _ =>
      if g.entity == .company || !keyed g then [] else
      let b := g.household.raw.getObjValD TaxKernel.K.«buildingBonus».name
      let irpef := jsonIncomeTax (m.pit args g.household)
      let det := if !TaxKernel.K.«buildingBonus».has g.household.raw || TaxKernel.K.«transferred».bool b then 0 else
        min irpef (divR .down (pos (TaxKernel.K.«spending».int b) * TaxKernel.K.«rateBp».int b 6500) (BP * max 1 (TaxKernel.K.«instalments».int b 4)))
      (if det == 0 then [] else [flatCharge .pit "Detrazione per interventi edilizi (DL 34/2020 art. 119)" (-det)
        (statute := s!"DL 34/2020 art. 119 c. 8-bis as amended (65 % for 2025; {y}: rate from the line or 65 %), in equal annual instalments (art. 119 c. 1), within the IRPEF due; art. 121: a credit transferred is not deducted")])
      ++ ((arr (g.raw.getObjValD TaxKernel.K.«disposals».name)).zipIdx.filter (fun (d, _) => TaxKernel.K.«stepUpValue».has d)).flatMap fun (d, i) =>
        let v := pos (TaxKernel.K.«stepUpValue».int d)
        let gain := TaxKernel.K.«proceeds».int d - TaxKernel.K.«cost».int d
        let cut := min (pos gain) (pos (v - TaxKernel.K.«cost».int d))
        [flatCharge .pit "Imposta sostitutiva: rivalutazione" (if TaxKernel.K.«stepUpThisYear».bool d true then bp v 1800 else 0) (event := s!"disposal {i + 1}") (onDisposal := true)
           (statute := "L. 448/2001 arts. 5, 7; L. 207/2024 art. 1 c. 778: 18 % of the appraised value (perizia)"),
         flatCharge .pit "Imposta sostitutiva sui redditi diversi: gain on the stepped-up cost" (-(bp cut 2600)) (event := s!"disposal {i + 1}") (onDisposal := true)
           (statute := "TUIR art. 68 c. 6 (cost = the appraised value), D.Lgs. 461/1997 art. 5 (26 %)")] }

def forTransfers (g : CanonGlobal) : CanonGlobal :=
  let js := arr (g.raw.getObjValD TaxKernel.K.«transfers».name)
  if js.length != g.transfers.length then g else
  { g with transfers := (g.transfers.zip js).map fun (t, j) =>
      if TaxKernel.K.«governmentBondsValue».has j then { t with assessed := pos (t.statutoryValue - TaxKernel.K.«governmentBondsValue».int j) } else t }

def wrapFam (f : Family) : Family :=
  if f.covers.contains .estate then { f with run := fun a g p => if keyed g then f.run a (forTransfers g) p else f.run a g p } else f


/-- A 2025 acquirer share transfer with explicit issuer, market and transaction facts. -/
def financialTransferCharges25 (g : CanonGlobal) : List Charge :=
  let js := arr (g.raw.getObjValD TaxKernel.K.«purchases».name)
  if g.entity == .company || js.length != 1 then [] else
  js.zipIdx.flatMap fun (j, i) =>
    let kind := TaxKernel.K.«kind».str j
    let tr := TaxKernel.K.«transactionType».str j
    let market := TaxKernel.K.«regulatedMarket».bool j
    if !(kind == "listedShares" || kind == "unlistedShares") ||
       !TaxKernel.K.«issuerCountry».has j || !(TaxKernel.K.«transactionDate».str j).startsWith "2025-" ||
       !["sale", "gift", "inheritance", "newIssue", "cancellation"].contains tr ||
       (kind == "listedShares" && market && !TaxKernel.K.«issuerNovemberCapitalizationEUR».has j) then [] else
    let price := pos (TaxKernel.K.«price».int j)
    let exempt := tr != "sale" || TaxKernel.K.«issuerCountry».str j != "IT" ||
      (kind == "listedShares" && market && TaxKernel.K.«issuerNovemberCapitalizationEUR».int j < 500000000)
    let due := if exempt then 0 else bp price (if market then 10 else 20)
    [flatCharge .transactions "Imposta sulle transazioni finanziarie" due
      (event := s!"purchase {i + 1}") (base := price)
      (statute := "L. 228/2012 art. 1 cc. 491, 494, in force 2025-06-15: 0.2% on an Italian issuer's shares; half on qualifying markets; specified transfer and issuer exclusions; acquirer liable. https://www.normattiva.it/uri-res/N2Ls?urn:nir:stato:legge:2012-12-24;228!vig=2025-06-15")]

def financialTransferFamily25 : Family :=
  { name := "4400 Imposta sulle transazioni finanziarie (2025)", covers := [.transactions],
    run := fun _ g _ => financialTransferCharges25 g }

def wrapModel (y : Nat) (m : GlobalModel) : GlobalModel :=
  { m with families := m.families.map wrapFam ++ [coverF m y] ++ (if y == 2025 then [financialTransferFamily25] else []) }

end ItGlobal.Cover


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: 10000 bp = 100 %, so 2,000 bp of 250,000 is 50,000)
example : ItGlobal.Cover.bp 250000 2000 = 50000 := by decide
-- provenance: property (independent expected value: 10000 bp = 100 % leaves the amount unchanged)
example : ItGlobal.Cover.bp 12345 10000 = 12345 := by decide
-- provenance: property (independent expected value: 1 bp of 10,000 is 1)
example : ItGlobal.Cover.bp 10000 1 = 1 := by decide
-- B1 helper tests: end
