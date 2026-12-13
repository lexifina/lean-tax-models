import MhGlobal.Pit
import TaxKernel.Global2.Customs
import MhGlobal.FoodEntry
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Marshall Islands 2025: import duties (5120); consumption tax and excise tax not yet applicable

Sources (rmiparliament.org consolidations, Internet Archive captures; `mh/law/`):
* **Import Duties Act 1989** (48 MIRC Ch. 2), consolidation `1989-0049_9` (captured 2024-11-26) and `1989-0049_10`
  (captured 2026-02-27, adds P.L. 2025-31, which amends § 227 only): Schedule 1 is the same in both, so it is the 2025 text.
  **§ 204**: import duty at the rates of Schedule 1. **Schedule 1 (5)**: a uniform tax on all imports at 8 % of the
  C.I.F. value except: foodstuffs 5 %; gasoline "0.25 cents per gallon", diesel "0.08 cents per gallon"; tobacco and
  cigarettes $1.00 per pack of 20; cigars 151 %; other tobacco $2.75 per 34.2 g; beer $0.35 per can or 12 oz unit; wine
  $2.75 per gallon; spirits $15.00 per gallon; mixed drinks 26 %; carbonated soft drinks 0.01666 per oz; non-carbonated
  flavoured beverages 10 %. **(2) (b)**: milk, soy milk, rice, flour, vegetables, fruit, baby food, poultry and canned fish
  exempt.
  Modelled: ordinary specific duties on imported cigarettes, beer, wine, spirits, petrol and diesel (per unit).
  The fuel rates are read as printed (US$ 0.0025 and 0.0008 per gallon). Not modelled: the 8 % and
  residual foodstuffs ad valorem duties outside the separately identified sugar customs entry and the per-ounce soft-drink duty (the basket's non-alcoholic
  class mixes carbonated and other drinks).
* **Consumption Tax Act 2025** (P.L. 2025-47, 48 MIRC Ch. 9, commenced 7 October 2025) **§ 959 (2)**: "This Chapter
  applies to supplies and imports made on or after October 1, 2026" (12 %, threshold $300,000: not 2025).
* **Excise Tax Act 2025** (P.L. 2025-46, 11 MIRC Ch. 20) **§ 2043**: applies to supplies and imports made on or after
  1 October 2026.
-/

namespace MhGlobal.Consumption
open TaxKernel TaxKernel.Global

/-- Specific import duty per canonical unit as a fraction (num, den) of dollars: Import Duties Act 1989 Schedule 1 (5).
Cigarettes $1.00 per pack of 20 (per stick 5/100); beer $0.35 per 12 US fl oz (354.882 ml); wine $2.75 and spirits $15.00 per
US gallon (3.785412 l); gasoline 0.25 and diesel 0.08 cents per gallon as printed. -/
def dutySpecific (g : Good) : Int × Int :=
  match g with
  | .cigarettes => (5, 100)
  | .beer => (350000, 354882)
  | .wine => (2750000, 3785412)
  | .spirits => (15000000, 3785412)
  | .petrol => (2500, 3785412)
  | .diesel => (800, 3785412)
  | _ => (0, 1)

def dutyIn (s : Spend) : Int :=
  let (n, d) := dutySpecific s.good
  divR .down (s.quantity * n) (d * 1000)

def importStatus (line : Lean.Json) (declaredGoods : List String) (good : Good) : Option Bool :=
  match line.getObjVal? TaxKernel.K.«imported».name with
  | .ok (.bool imported) => some imported
  | .ok _ => none
  | .error _ =>
    if declaredGoods.contains good.name then some true else
    let origin := (CustomsX.ofJson line).origin
    -- L057 (reviewer D6 2026-12-12): read as OriginIn (the kernel reads "MHL" as MH); text that is not a code: none, as before
    match origin with
    | .domestic | .code .MH => some false
    | .code _ => some true
    | _ => none

def specificLines (g : CanonGlobal) : List (Spend × Option Bool) :=
  let raw := (TaxKernel.K.«consumption».arr g.raw).toList
  let declared := strList g.raw "importedGoods"
  (g.consumption.zip raw).filterMap fun (spend, line) =>
    if (dutySpecific spend.good).1 > 0 then some (spend, importStatus line declared spend.good) else none

def basketCharges (g : CanonGlobal) : List Charge :=
  ((specificLines g).filterMap fun (spend, status) => if status == some true then some spend else none).map fun s =>
    charge .goodsOther "RMI import duty (specific)" s.amount id (fun _ => dutyIn s) (event := s.good.name) (bearer := .consumer)
      (statute := "Import Duties Act 1989 (48 MIRC Ch. 2) § 204, Schedule 1 (5) items 2, 4, 8, 11-13")

def families : List Family :=
  [{ name := "5120 import duties (specific)", covers := [.goodsOther],
     run := fun _ g _ => basketCharges g ++ FoodEntry.charges g }]

def absent : List Absent :=
  [{ oecd := .vat, why := "no VAT or general consumption tax in 2025: Consumption Tax Act 2025 (P.L. 2025-47, 48 MIRC Ch. 9) § 959 (2) applies it to supplies and imports made on or after 1 October 2026" },
   { oecd := .excise, why := "no excise tax in 2025: Excise Tax Act 2025 (P.L. 2025-46, 11 MIRC Ch. 20) § 2043 applies it to supplies and imports made on or after 1 October 2026; the 2025 duties on tobacco, alcohol and fuel are import duties (5120, modelled)" }]

def notes : List String := ["MH 5120: Import Duties Act 1989 Schedule 1 (consolidations 1989-0049_9 and _10, same schedule); 5111/5121 cited absent for 2025 (P.L. 2025-47 \u00a7 959 (2), P.L. 2025-46 \u00a7 2043)"]

def importNotes (g : CanonGlobal) : List String :=
  let lines := specificLines g
  FoodEntry.notes g ++ (if lines.any (fun (_, status) => status.isNone) then ["Import duty (§204): import status missing or unreadable; specific duty not computed for those lines"] else []) ++
  (if lines.any (fun (spend, status) => status == some true && dutyIn spend ≤ 20) then ["Import duty (§206(1)(c)): ordinary tariff shown; the $20 exemption depends on total duties or taxes for one consignment, not on a basket line"] else [])

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  importNotes g ++ (if !g.consumption.isEmpty then
    (if !(FoodEntry.entryList g).isEmpty || (TaxKernel.K.«consumption».arr g.raw).any (fun line => (line.getObjVal? TaxKernel.K.«customsValue».name).isOk) then
      ["Import duty: a retail price is not the declared CIF value (air: FOB). Ordinary sugar consignments are assessed separately; the general duty and remaining food classifications are not computed from retail purchases."]
    else ["import duty: the uniform 8 % and the 5 % on foodstuffs are levied on the C.I.F. value (Schedule 1 (4)-(5)): not in the basket, not modelled"]) else [])
  ++ (if g.consumption.any (fun s => s.good == .nonAlcoholic || s.good == .tobaccoOther) then ["carbonated soft drinks 0.01666 per oz and other tobacco $2.75 per 34.2 g (Schedule 1 items 10, 15): the basket's classes mix taxed and other goods: not modelled"] else [])
  ++ (if g.consumption.any (fun s => s.good == .petrol || s.good == .diesel) then ["fuel duties read as printed (gasoline 0.25 and diesel 0.08 cents per gallon)"] else [])

-- 20 sticks: $1.00
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dutyIn { good := .cigarettes, amount := 10, quantity := 20000 } == 1
-- 10 US gallons of spirits: $150
#guard dutyIn { good := .spirits, amount := 400, quantity := 37854 } == 149
#guard dutyIn { good := .clothing, amount := 100 } == 0
#guard absent.length == 2

end MhGlobal.Consumption
