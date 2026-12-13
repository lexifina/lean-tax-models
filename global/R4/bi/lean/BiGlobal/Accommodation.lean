import BiGlobal.Sub
import BiGlobal.VehicleAnnual
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
Burundi national accommodation consumption tax. Handwritten extension.
Sources, hashes, original French and conditions: owners/BI/ACCOMMODATION_LAW.md.
LF2025/26 arts69/240; modified LF arts75/252; LF2026/27 arts74/277.
Existing hotels basket represents accommodation; no additional selector.
-/
namespace BiGlobal.Accommodation
open TaxKernel TaxKernel.Global

def validDate (year : Nat) (date : String) : Bool :=
  match date.splitOn "-" with
  | [ys, ms, ds] =>
    match ys.toNat?, ms.toNat?, ds.toNat? with
    | some y, some m, some d =>
      let feb := if isLeapYear y then 29 else 28
      let last := ([31, feb, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31] : List Nat).getD (m - 1) 0
      ys.length == 4 && ms.length == 2 && ds.length == 2 && y == year &&
        decide (1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧ d ≤ last)
    | _, _, _ => false
  | _ => false

/-- Explicit basket facts must keep their declared JSON type before defaults are applied. -/
def optionalType (j : Lean.Json) (key : String) (accept : Lean.Json → Bool) : Bool :=
  match j.getObjVal? key with
  | .error _ => true
  | .ok value => accept value

def rawFactsSupported (g : CanonGlobal) (i : Nat) : Bool :=
  let row := (TaxKernel.K.«consumption».arr g.raw).getD i Lean.Json.null
  optionalType row "amount" (fun v => match v with | .num _ => true | _ => false) &&
  optionalType row "date" (fun v => match v with | .str _ => true | _ => false) &&
    optionalType row "sub" (fun v => match v with | .str _ => true | _ => false) &&
    optionalType row "imported" (fun v => match v with | .bool _ => true | _ => false) &&
    (match row.getObjVal? TaxKernel.K.«imported».name with
     | .ok _ => true
     | .error _ => optionalType g.raw "importedGoods" (fun v => match v with
         | .arr xs => xs.all (fun x => match x with | .str _ => true | _ => false)
         | _ => false))

def inputSupported (g : CanonGlobal) (s : Spend) (x : SpendX) : Bool :=
  (g.year == 2025 || g.year == 2026) && s.amount >= 0 && !x.imported && BiGlobal.BiSub.ofText x.sub == BiGlobal.BiSub.unstated &&
    (x.date == TaxKernel.Global.DateIn.absent || validDate g.year x.date.text)

def rule (g : CanonGlobal) : ExciseRule :=
  -- « taxe de consommation de services de5% ... tarifs d'hébergement hors toute taxe »;
  -- TVA art19: « dix pour cent (10%) ... services ... établissements hôteliers ».
  { good := .hotels, name := "Taxe de consommation des services d'hébergement",
    adValoremBp := 500, valueBase := .beforeTax, vatBp := 1000, roundOnce := true,
    validFrom := if g.year == 2025 then (some (TaxKernel.Global.CalDay.ymd 2025 7 1)) else none,
    statute := if g.year == 2025 then
      "Loi1/12du24June2025 arts69/84/240: accommodation tariff excluding every tax,5%; effective1July2025; VAT law1/10du16November2020 arts16/19:10% on levy-inclusive tariff; owners/BI/ACCOMMODATION_LAW.md"
    else
      "Calendar2026: Loi1/09du31December2025 arts75/91/252 and Loi1/10du30June2026 arts74/90/277: accommodation tariff excluding every tax,5%; VAT law1/10du16November2020 arts16/19:10% on levy-inclusive tariff; owners/BI/ACCOMMODATION_LAW.md" }

def charges (g : CanonGlobal) : List Charge :=
  (consumptionX g).zipIdx.flatMap fun ((s, x), i) =>
    if s.good == .hotels && rawFactsSupported g i && inputSupported g s x && (rule g).appliesTo g.year s x then
      [(rule g).toCharge g.year s x]
    else []

def notes (g : CanonGlobal) : List String :=
  (consumptionX g).zipIdx.flatMap fun ((s, x), i) =>
    if s.good != .hotels then [] else
    if !rawFactsSupported g i || !inputSupported g s x then
      ["Accommodation consumption tax: year, date, amount, location or subclass outside supported domestic accommodation; not computed"]
    else if g.year == 2025 && (x.date == TaxKernel.Global.DateIn.absent || x.date.text < "2025-07-01") then
      ["Accommodation consumption tax: January-June2025 law unread; that period not computed. An undated2025 basket allocates184/365 to the read July-December period by convention"]
    else []

def extend (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families.map fun f =>
      if f.isFamily BiGlobal.excise then
        { f with run := fun a g p => f.run a g p ++ charges g }
      else f
    unsupported := fun a g => m.unsupported a g ++ notes g }

def dated : DatedModel :=
  { base := extend VehicleAnnual.model2025, years := [extend VehicleAnnual.model2026] }

end BiGlobal.Accommodation
