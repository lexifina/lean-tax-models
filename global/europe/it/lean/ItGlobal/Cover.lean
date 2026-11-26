import ItGlobal.Pit
import ItGlobal.Corporate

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
def co (g : CanonGlobal) : Json := g.raw.getObjValD "company"
def bp (x r : Int) : Int := divR .down (x * r) BP
def adultsOf (g : CanonGlobal) : List Json := arr (g.household.raw.getObjValD "adults")
def flagged (g : CanonGlobal) (f : String) : Bool := (strList (co g) "flags").contains f

/-- The line with adult `i`'s `wages` / `selfEmployment` / `pension` set by `f` (the Canon, its raw line and the
household object of the global line). -/
def setAdult (g : CanonGlobal) (i : Nat) (k : String) (f : Int → Int) : CanonGlobal :=
  let upd (a : Adult) : Adult :=
    if k == "wages" then { a with wages := f a.wages } else if k == "selfEmployment" then { a with selfEmployment := f a.selfEmployment }
    else { a with pension := f a.pension }
  let rawAdults (j : Json) : Json := match j.getObjValD "adults" with
    | .arr xs => j.setObjVal! "adults" (Json.arr (xs.toList.zipIdx.map (fun (aj, n) =>
        if n == i then aj.setObjVal! k (toJson (f (intField aj k))) else aj)).toArray)
    | _ => j
  let c := g.household
  let c := { c with adults := c.adults.zipIdx.map (fun (a, n) => if n == i then upd a else a), raw := rawAdults c.raw }
  let r := match g.raw.getObjVal? "household" with
    | .ok h => g.raw.setObjVal! "household" (rawAdults h)
    | .error _ => g.raw
  { g with household := c, raw := r }

/-- The released model's total on `g'` less its total on `g`. -/
def asIf (m : GlobalModel) (args : List String) (g g' : CanonGlobal) : Int :=
  (m.computeGlobal args g').total - (m.computeGlobal args g).total

def withProfit (g : CanonGlobal) (p : Int) : CanonGlobal :=
  { g with company := { g.company with profit := p }, raw := match g.raw.getObjVal? "company" with
    | .ok c => g.raw.setObjVal! "company" (c.setObjVal! "profit" (toJson p)) | .error _ => g.raw }


def keyed (g : CanonGlobal) : Bool :=
  has g.household.raw "buildingBonus" || (arr (g.raw.getObjValD "disposals")).any (has · "stepUpValue")
  || (arr (g.raw.getObjValD "transfers")).any (has · "governmentBondsValue")

def coverF (m : GlobalModel) (y : Nat) : Family :=
  { name := "1100 optional inputs (building works deduction, step-up)", covers := [],
    run := fun args g _ =>
      if g.entity == .company || !keyed g then [] else
      let b := g.household.raw.getObjValD "buildingBonus"
      let irpef := jsonIncomeTax (m.pit args g.household)
      let det := if !has g.household.raw "buildingBonus" || boolField b "transferred" then 0 else
        min irpef (divR .down (pos (intField b "spending") * intField b "rateBp" 6500) (BP * max 1 (intField b "instalments" 4)))
      (if det == 0 then [] else [flatCharge .pit "Detrazione per interventi edilizi (DL 34/2020 art. 119)" (-det)
        (statute := s!"DL 34/2020 art. 119 c. 8-bis as amended (65 % for 2025; {y}: rate from the line or 65 %), in equal annual instalments (art. 119 c. 1), within the IRPEF due; art. 121: a credit transferred is not deducted")])
      ++ ((arr (g.raw.getObjValD "disposals")).zipIdx.filter (fun (d, _) => has d "stepUpValue")).flatMap fun (d, i) =>
        let v := pos (intField d "stepUpValue")
        let gain := intField d "proceeds" - intField d "cost"
        let cut := min (pos gain) (pos (v - intField d "cost"))
        [flatCharge .pit "Imposta sostitutiva: rivalutazione" (if boolField d "stepUpThisYear" true then bp v 1800 else 0) (event := s!"disposal {i + 1}")
           (statute := "L. 448/2001 arts. 5, 7; L. 207/2024 art. 1 c. 778: 18 % of the appraised value (perizia)"),
         flatCharge .pit "Imposta sostitutiva sui redditi diversi: gain on the stepped-up cost" (-(bp cut 2600)) (event := s!"disposal {i + 1}")
           (statute := "TUIR art. 68 c. 6 (cost = the appraised value), D.Lgs. 461/1997 art. 5 (26 %)")] }

def forTransfers (g : CanonGlobal) : CanonGlobal :=
  let js := arr (g.raw.getObjValD "transfers")
  if js.length != g.transfers.length then g else
  { g with transfers := (g.transfers.zip js).map fun (t, j) =>
      if has j "governmentBondsValue" then { t with assessed := pos (t.statutoryValue - intField j "governmentBondsValue") } else t }

def wrapFam (f : Family) : Family :=
  if f.name.startsWith "4300" then { f with run := fun a g p => if keyed g then f.run a (forTransfers g) p else f.run a g p } else f


/-- A 2025 acquirer share transfer with explicit issuer, market and transaction facts. -/
def financialTransferCharges25 (g : CanonGlobal) : List Charge :=
  let js := arr (g.raw.getObjValD "purchases")
  if g.entity == .company || js.length != 1 then [] else
  js.zipIdx.flatMap fun (j, i) =>
    let kind := strField j "kind"
    let tr := strField j "transactionType"
    let market := boolField j "regulatedMarket"
    if !(kind == "listedShares" || kind == "unlistedShares") ||
       !has j "issuerCountry" || !(strField j "transactionDate").startsWith "2025-" ||
       !["sale", "gift", "inheritance", "newIssue", "cancellation"].contains tr ||
       (kind == "listedShares" && market && !has j "issuerNovemberCapitalizationEUR") then [] else
    let price := pos (intField j "price")
    let exempt := tr != "sale" || strField j "issuerCountry" != "IT" ||
      (kind == "listedShares" && market && intField j "issuerNovemberCapitalizationEUR" < 500000000)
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
