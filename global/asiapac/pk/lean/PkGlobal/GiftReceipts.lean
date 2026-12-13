import PkGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
Pakistan, federal income tax, TY2026 and TY2027: ITO ss.39(1)(la),(3),(5),85(5).
"any amount or fair market value of any property received without consideration or received as gift,
other than gift received from ... relative as defined in sub-section (5) of section 85".
FBR 31 July 2025: https://download1.fbr.gov.pk/Docs/2025881983148210Income-Tax-Ordinance,-2001-Amended-upto-31.07.2025.pdf
SHA256 3eb83defefad0930b5d35dbbf6f3961f967a9330114f70058dac2f096a0b6812.
FBR 30 June 2026: https://download1.fbr.gov.pk/Docs/2026724177725705IncomeTaxOrdinanace2001.pdf
SHA256 1b611d31c667107a65d3d47a97e163df2ee8ba403952930f527db11d40b32c8b.
Global.Transfer describes completed receipts by the entity; explicit relation and recipient are used.
An explicit nonnegative adult.pkTaxableGiftReceipts is the adjudicated complete amount and overrides transfers.
-/
namespace PkGlobal.GiftReceipts
open Lean TaxKernel TaxKernel.Global

/-- The sole adult is the recipient unless a different index is supplied; multiple adults require an index. -/
def recipient? (g : CanonGlobal) (t : Json) : Option Nat :=
  let n := g.household.adults.length
  -- ITO s.39(1)(la): receipt attribution is a fact; a supplied invalid index is not a missing index.
  match (t.getObjVal? TaxKernel.K.«person».name).toOption with
  | some _ =>
    match (t.getObjValAs? Nat "person").toOption with
    | some k => if k < n then some k else none
    | none => none
  | none => if n == 1 then some 0 else none

/-- Ordinary non-relative receipts; exemption and other-head duplication are declared exclusions. -/
def eligible (g : CanonGlobal) (t : Json) : Bool :=
  TaxKernel.K.«kind».str t == "gift" && TaxKernel.K.«relation».str t == "unrelated" &&
  TaxKernel.K.«value».int t > 0 && (recipient? g t).isSome &&
  !TaxKernel.K.«pkGiftTaxExempt».bool t && !TaxKernel.K.«pkGiftIncludedInOtherIncome».bool t

/-- ITO39(1)(la): "any amount or fair market value ... received ... as gift".
Each supplied qualifying completed transfer is a receipt; identifier metadata does not determine the amount.
Actual duplicated data and beneficial-receipt reconciliation require further facts. -/
def receiptAmount (g : CanonGlobal) (i : Nat) : Int :=
  let cs := ((TaxKernel.K.«transfers».arr g.raw).toList).filter (eligible g)
  let usable := cs.filter fun t => recipient? g t == some i
  usable.foldl (fun total t => total + TaxKernel.K.«value».int t) 0

/-- ITO s.39(1)(la): route received gifts into the existing per-adult ordinary income declaration.
Raw FMV, relationship, completed receipt, exemptions and no other-head duplication are input facts.
Related gifts potentially charged by s.39(3), loans/deposits, unknown relations and ambiguous records
require an explicit adjudicated adult total; they are not inferred here. -/
def route (g : CanonGlobal) : HouseholdLine :=
  -- ITO39(1)(la): the flat global compatibility parser preserves raw received-gift facts,
  -- although it does not populate typed transfers. Apply the same bounded eligibility checks.
  if g.entity != .household || (TaxKernel.K.«transfers».arr g.raw).isEmpty then g.household else
    let c := g.household
    let adults := TaxKernel.K.«adults».arr c.raw
    let routed := (List.range c.adults.length).map fun i =>
      let a := (adults[i]?).getD Json.null
      match (a.getObjValAs? Int "pkTaxableGiftReceipts").toOption with
      -- ITO s.39(1)(la): a negative amount is not a completed receipt total.
      | some declared => if declared >= 0 then a else
          a.setObjVal! TaxKernel.K.«pkTaxableGiftReceipts».name (toJson (receiptAmount g i))
      | none =>
        let amount := receiptAmount g i
        if amount == 0 then a else a.setObjVal! TaxKernel.K.«pkTaxableGiftReceipts».name (toJson amount)
    { c with raw := c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr routed.toArray) }

def notes (g : CanonGlobal) : List String :=
  if g.entity != .household || (TaxKernel.K.«transfers».arr g.raw).isEmpty then [] else
    (if (g.raw.getObjVal? TaxKernel.K.«household».name).toOption.isNone then
      ["PK global compatibility: flat household received-gift records enter PIT under ITO39/85 using the same raw eligibility and recipient declarations. The shared flat parser does not populate typed transfers, so transfer gross/net resources and other transfer taxes are not represented by this country PIT route. Use a household object with top-level transfers for the full global transfer contract; unqualified or ambiguous receipts require an adjudicated adult.pkTaxableGiftReceipts total."]
     else []) ++
    ["ITO ss.39(1)(la),(3),(5),85(5): ordinary received gifts with explicit unrelated relation enter PIT at value (FMV). The sole adult or an explicit valid person index identifies the recipient. Each supplied qualifying transfer is a completed receipt and contributes independently of id metadata. Actual duplicate-data and beneficial-receipt reconciliation are not verified; adult.pkTaxableGiftReceipts remains an adjudicated complete total. A nonnegative total overrides transfer-derived income; a negative total is invalid and does not suppress a valid ordinary receipt. Supplied malformed or out-of-range person indexes require adjudication. pkGiftTaxExempt and pkGiftIncludedInOtherIncome declare exclusions. Related gifts potentially taxable under s.39(3), unidentified relationships, automatic exemption verification, duplicate cash-resource reconciliation and other-head duplication discovery are not calculated."]

end PkGlobal.GiftReceipts
