import TaxKernel.Global2
import TdGlobal.EventYear
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace TdGlobal.DrinkDuty
open Lean TaxKernel TaxKernel.Global

private def whole (row : Json) (key : String) : Option Nat :=
  (row.getObjVal? key).toOption.bind (·.getNat?.toOption)

private def heading (row : Json) : String :=
  let code := match whole row "hs" with
    | some value => toString value
    | none => TaxKernel.K.«hs».str row
  ((hsNormalize code).getD "").take 4 |>.toString

private def tobaccoPacks (row : Json) : Option Nat := do
  let measured := do
    if TaxKernel.K.«good».str row != "cigarettes" then none else
      let thousandths ← whole row "quantity"
      let size ← whole row "sticksPerPack"
      let unit := size * 1000
      if unit > 0 && thousandths % unit == 0 then some (thousandths / unit) else none
  match row.getObjVal? TaxKernel.K.«containerCount».name with
  | .error _ => measured
  | .ok _ =>
    let count ← whole row "containerCount"
    if TaxKernel.K.«good».str row == "cigarettes" && (row.getObjVal? TaxKernel.K.«quantity».name).isOk && (row.getObjVal? TaxKernel.K.«sticksPerPack».name).isOk && measured != some count then none else some count

private def packs (row : Json) : Option Nat := do
  let measured := do
    let volume ← whole row "quantity"
    let size ← whole row "containerMl"
    if size > 0 && volume % size == 0 then some (volume / size) else none
  match row.getObjVal? TaxKernel.K.«containerCount».name with
  | .error _ => measured
  | .ok _ =>
    let count ← whole row "containerCount"
    if (row.getObjVal? TaxKernel.K.«quantity».name).isOk && (row.getObjVal? TaxKernel.K.«containerMl».name).isOk && measured != some count then none else some count

private def assess (year : Nat) (row : Json) (index : Nat) : List Charge × List String := Id.run do
  let hs := heading row
  if hs != "2202" && hs != "2402" then return ([], [])
  let tobacco := hs == "2402"
  let event := s!"line {index + 1} (HS {hs})"
  let note := fun (msg : String) => s!"5121 {event}: {msg} (grade C)"
  let some annual := EventYear.ofRow year row | return ([], [note "entry date outside verified schedule"])
  let subtype := TaxKernel.K.«sub».str row
  let good := TaxKernel.K.«good».str row
  if tobacco then
    if !["", "other", "cigarettes", "tobaccoOther"].contains good ||
        !["", "cigars", "cigarillos", "cigarettes"].contains subtype then
      return ([], [note "goods or subtype conflicts with the verified HS 2402 description"])
    if good == "cigarettes" && ["cigars", "cigarillos"].contains subtype then
      return ([], [note "cigarette quantity cannot describe a cigar or cigarillo"])
  else
    if !["", "other", "nonAlcoholic", "water"].contains good then
      return ([], [note "goods class conflicts with the beverage heading"])
    if !(["sparklingWater", "sweetenedDrinks"].contains subtype || (annual == 2026 && subtype == "mineralWater")) then
      return ([], [note "product not identified within this year's verified HS description"])
  let procedure := TaxKernel.K.«customsProcedure».str row
  let importOK := match row.getObjVal? TaxKernel.K.«imported».name with
    | .error _ | .ok (.bool true) => true
    | _ => false
  if !["externalReleaseForConsumption", "cemacIntroduction"].contains procedure || !importOK then
    return ([], [note "ordinary taxable external import or CEMAC introduction not established; a retail price or foreign origin is insufficient"])
  let base := if procedure == "cemacIntroduction" then whole row "exFactoryValue" else do
    let customs ← whole row "customsValue"
    let duty ← whole row "customsDutyPaid"
    some (customs + duty)
  let cite := s!"LF 2026 art. 44, art. 36 LF 2021 modifié par art. 27 LF 2024 (ancien/nouveau), position {hs}."
  let rate : Int := if tobacco then 30 else 10
  let (charges, notes) := match base with
    | some amount => if amount % 1000 != 0 then ([], [note "assessable base rounding not verified for this entry"]) else
        ([charge .excise s!"Droit d’accises — {hs} (principal)" amount id (fun value => divR .down (value * rate) 100) (event := event) (bearer := .consumer) (statute := cite)], [])
    | none => ([], [note (if procedure == "cemacIntroduction" then "ex-factory value excluding approach costs missing" else "customs value and actual customs duty required separately")])
  let container := TaxKernel.K.«containerType».str row
  if tobacco then
    if container != "pack" then return (charges, notes ++ [note "number of immediate tobacco packs not established; outer cartons and loose sticks are not packs"])
    match tobaccoPacks row with
    | none => return (charges, notes ++ [note "whole pack count or exact cigarette quantity and actual sticks per pack required"])
    | some count => return (charges ++ [charge .excise "Taxe spécifique — 2402" count id (· * 50) (event := event) (bearer := .consumer) (statute := cite)], notes)
  if annual == 2025 then return (charges, notes)
  if ["bulk", "carton", "pouch"].contains container then return (charges, notes)
  if !["bottle", "can"].contains container then return (charges, notes ++ [note "type of immediate imported container not established"])
  match packs row with
  | none => return (charges, notes ++ [note "whole imported bottle/can count or exact consistent volume and unit size required"])
  | some count => return (charges ++ [charge .excise "Taxe spécifique — 2202" count id (· * 50) (event := event) (bearer := .consumer) (statute := cite)], notes)

private def results (g : CanonGlobal) : List (List Charge × List String) :=
  let year := ((lineDate? g).bind dateYear?).getD g.year
  (TaxKernel.K.«consumption».arr g.raw).toList.zipIdx.map fun (row, index) => assess year row index

def family : Family :=
  { name := "5121 Droits d’accises — 2202 et 2402", covers := [.excise],
    run := fun _ g _ => (results g).flatMap Prod.fst }

def attach (model : GlobalModel) : GlobalModel :=
  { model with
    families := model.families ++ [family]
    unsupported := fun args g =>
      ((model.unsupported args g).map fun note => if note.startsWith "excises not modelled:" then
        "LF 2026 art. 44: only identified ordinary taxable entries of specified HS 2202 drinks and HS 2402 cigars, cigarillos and cigarettes are computed. Other goods, local production, reliefs and special customs procedures are not computed." else note) ++ (results g).flatMap Prod.snd }

end TdGlobal.DrinkDuty
