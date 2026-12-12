import TaxKernel.Global2
import TaxKernel.Keys

/-!
# MK 2025 and 2026: personal income tax on ordinary lottery prizes

PIT Act (Gazette 241/2018), arts. 64–67: one paid prize, “не го надминува износот од 5.000 денари”
exempt, otherwise “на целиот износ на добивката”. Art. 11(2), as replaced by Gazette 274/2022 art. 1,
applicable from 1 January 2023 under art. 26: “данокот се плаќа по стапка од 15%”. Gaming Acts 24/2011
and 148/2026 arts. 4(2)(1), 5(1)(1) both classify the lottery as a general game; 148/2026 arts. 192–193
replace the earlier Act on 14 July 2026. See owners/MK/GAMBLING_PIT.md for the dated official texts.

`gambling`: one final gross domestic cash lottery payout per record, `kind: lottery`, `winnings` in MKD,
ordinary `role: player` (the default). No assumed settlement rounding for fractional MKD, prize valuation,
foreign receipts, unclassified or other game types, or operator liabilities.
-/

namespace MkGlobal.Gambling
open Lean TaxKernel TaxKernel.Global

private def tax : String := "Personal income tax on gambling winnings"

private def dateRule : RecordLevy := { list := .gambling, tax := tax }

private def lottery (g : CanonGlobal) (record : Json) (index : Nat) : Except String (Option Charge) := do
  match TaxKernel.K.«role».readText record with
  | .text "operator" => throw "operator tax and fees are not computed"
  | .text "player" | .absent => pure ()
  | _ => throw "unrecognised role"
  if g.entity != .household then throw "the individual recipient is not identified"
  match readKey record TaxKernel.K.«kind».name (readKindVal .gambling) with
  | .text "lottery" => pure ()
  | .text _ => throw "game type, payout and stake rules are not computed for this record"
  | _ => throw "game type absent or unreadable"
  match TaxKernel.K.«class».readText record with
  | .absent | .text "cash" => pure ()
  | _ => throw "only ordinary cash prizes are computed"
  match TaxKernel.K.«prizeForm».readText record with
  | .absent | .text "cash" => pure ()
  | _ => throw "noncash prize valuation is not computed"
  match TaxKernel.K.«finalPayout».readFlag record with
  | .absent | .flag true => pure ()
  | _ => throw "only final paid prizes are computed"
  match TaxKernel.K.«domestic».readFlag record with
  | .absent | .flag true => pure ()
  | _ => throw "domestic classification is absent or contrary to the ordinary lottery scope"
  match dateRule.dateRes g record index with
  | .holds => pure ()
  | .unknown why => throw why
  | .fails => throw "payment date not in scope"
  let winnings ← match TaxKernel.K.«winnings».propVal record with
    | some (.num amount) =>
      let units : Int := (10 : Int) ^ amount.exponent
      if amount.mantissa < 0 || amount.mantissa % units != 0 then throw "winnings must be whole nonnegative denars"
      else pure (amount.mantissa / units)
    | _ => throw "winnings absent or unreadable"
  if winnings ≤ 5000 then return none
  let numerator := winnings * 15
  if numerator % 100 != 0 then throw "fractional denar settlement is not computed"
  return some (charge .pit tax winnings id (fun _ => numerator / 100)
    (event := s!"gambling {index}") (statute := "PIT Act arts. 11(2), 64–67"))

private def decisions (g : CanonGlobal) : List (Except String (Option Charge)) :=
  match readRecs g.raw .gambling with
  | .absent => []
  | .bad _ => [.error "gambling must be a list of payouts"]
  | .list records => records.zipIdx.map (fun (record, index) => lottery g record (index + 1))

private def family : Family :=
  { name := tax, covers := [],
    run := fun _ g _ => (decisions g).filterMap (fun result => result.toOption.join) }

private def wrap (model : GlobalModel) : GlobalModel :=
  { model with families := model.families ++ [family], unsupported := fun args g =>
    model.unsupported args g ++ (decisions g).zipIdx.filterMap (fun (result, index) =>
      match result with
      | .ok _ => none
      | .error why => some s!"1100 {tax}: gambling record {index + 1} not computed: {why}") }

def dated (model : DatedModel) : DatedModel :=
  { model with base := wrap model.base, years := model.years.map wrap }

end MkGlobal.Gambling
