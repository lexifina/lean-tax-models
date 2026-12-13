import NiGlobal.F2Excise3
import TaxKernel.Keys
import TaxKernel.KeyRead
import NiGlobal.FamilyIds

namespace NiGlobal.ExcisePeriod
open Lean TaxKernel TaxKernel.Global

private def eventYear (year : Nat) (date : Option Json) : Except String Nat :=
  match date with
  | none | some (.str "") => .ok year
  | some (.str text) =>
    match text.splitOn "-", isoYmd? text with
    | [yy, mm, dd], some (stampYear, _, _) =>
      if yy.length != 4 || mm.length != 2 || dd.length != 2 then .error "unreadable date"
      else if stampYear == 2025 || stampYear == 2026 then .ok stampYear
      else .error s!"dated {text}: no rate modelled for {stampYear}"
    | _, _ => .error "unreadable date"
  | _ => .error "unreadable date"

private def entries (g : CanonGlobal) : List ((Spend × SpendX) × Except String Nat) :=
  let rawLines := TaxKernel.K.«consumption».arr g.raw
  let defaultDate := TaxKernel.K.«date».propVal g.raw
  (consumptionX g).zipIdx.map fun (item, index) =>
    let spend := item.1
    if [.spirits, .wine, .beer].contains spend.good && !F2Excise3.empty spend then
      let date := (TaxKernel.K.«date».propVal (rawLines[index]?.getD .null)).orElse (fun _ => defaultDate)
      (item, eventYear g.year date)
    else (item, .ok g.year)

private def withPeriod (family : Family) : Family :=
  { family with run := fun _ g _ => (entries g).flatMap fun ((spend, extra), period) =>
      match period with
      | .error _ => []
      | .ok year =>
        let rules := if year == 2026 then F2Excise3.rules26 else F2Excise3.rules25
        let selected := F2Excise3.sel rules { g with year := year } spend extra
        (selected.filter fun rule => (F2Excise3.lacks rule spend extra).isNone).map (·.toCharge year spend extra) }

private def periodNotes (original : CanonGlobal → List String) (g : CanonGlobal) : List String :=
  let lines := entries g
  let priced := lines.map fun ((spend, _), period) =>
    match period with | .ok _ => spend | .error _ => { spend with quantity := 0, amount := 0 }
  original { g with consumption := priced } ++ (lines.zipIdx.filterMap fun ((_, period), index) =>
    match period with
    | .error why => some s!"5121 Specific alcohol duty: consumption[{index}] {why}; not computed."
    | .ok _ => none)

def family25 : Family := Family.withFamilyId ( withPeriod F2Excise3.family25) NiGlobal.FamilyIds.fam5121ImpuestoSelectivoAlConsumoAgentF2
def family26 : Family := Family.withFamilyId ( withPeriod F2Excise3.family26) NiGlobal.FamilyIds.fam5121ImpuestoSelectivoAlConsumoAgentF2
def notes25 (args : List String) :=
  if (dateArg args).1.isSome then F2Excise3.notes25 else periodNotes F2Excise3.notes25
def notes26 (args : List String) :=
  if (dateArg args).1.isSome then F2Excise3.notes26 else periodNotes F2Excise3.notes26

private def asOfModel (lawDate : String) (model : GlobalModel) : GlobalModel :=
  { model with
    families := model.families.map fun family =>
      if (family.id != some NiGlobal.FamilyIds.fam5121ImpuestoSelectivoAlConsumoAgentF2) then family
      else if model.year == 2026 then F2Excise3.family26 else F2Excise3.family25
    unsupported := fun args g => model.unsupported (("--date=" ++ lawDate) :: args) g }

def datedMain (legacy : List String → IO UInt32) (model : DatedModel) (args : List String) : IO UInt32 :=
  let active := match (dateArg args).1 with
    | none => model
    | some lawDate => { model with base := asOfModel lawDate model.base, years := model.years.map (asOfModel lawDate) }
  TaxKernel.Global.datedMain legacy active args

end NiGlobal.ExcisePeriod
