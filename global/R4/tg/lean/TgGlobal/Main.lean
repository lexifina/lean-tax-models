import TgGlobal.Model
import TgGlobal.CxxConcepts
import TgGlobal.Gambling
import TgGlobal.VehicleScope
import TgGlobal.Y2026.Model
import TaxKernel.Global2.Sector
import TaxKernel.Global2.Vehicle
import TaxKernel.Keys

namespace TgGlobal
open TaxKernel.Global

private def shareGainPriceInput (disposal : Disposal) : Disposal :=
  match disposal.kind with
  | .listedShares | .unlistedShares => { disposal with mainHome := false, costs := 0 }
  | _ => disposal

private def withShareGainPriceInput (model : GlobalModel) : GlobalModel :=
  { model with families := model.families.map fun family =>
      if family.isFamily pv then
        { family with run := fun args canon prior =>
            family.run args { canon with disposals := canon.disposals.map shareGainPriceInput } prior }
      else family }

def withShareGainPrices (dated : DatedModel) : DatedModel :=
  { dated with base := withShareGainPriceInput dated.base, years := dated.years.map withShareGainPriceInput }

private def immovablePurchase (purchase : Purchase) : Bool :=
  ([.home, .realEstate, .land] : List AssetKind).contains purchase.kind

private def propertyActNotes (year2026 : Bool) (canon : CanonGlobal) : List String :=
  canon.purchases.zipIdx.filterMap fun (purchase, index) =>
    if !immovablePurchase purchase then none
    else if year2026 && Y2026.Req75FolleEnchere.isFolle canon purchase index then none
    else if year2026 then
      some s!"CGI arts. 443, 641 and 642 (2026), purchase {index + 1}: registration duty not estimated; title status and land-conservation act not specified"
    else
      some s!"CGI art. 443 (2025), purchase {index + 1}: estimate assumes ordinary deed and initial title registration; not a full registered-title transfer, subdivision or local assessment"

private def propertyActScope (year2026 : Bool) (model : GlobalModel) : GlobalModel :=
  { model with
    families := if year2026 then model.families.map fun family =>
      if family.isFamily regImm then { family with run := fun _ _ _ => [] } else family
    else model.families
    unsupported := fun args canon =>
      let notes := model.unsupported args canon
      let scope := propertyActNotes year2026 canon
      if scope.isEmpty then notes else
        notes.filter (· != "CGI art. 443: 1,2 % applied; morcellement 0,3 % (subdivisions) and the 0,3 % local additional tax not applied") ++ scope }

def withPropertyActScope (dated : DatedModel) : DatedModel :=
  { dated with base := propertyActScope false dated.base, years := dated.years.map fun model =>
      if (toString model.year) == "2026" then propertyActScope true model else model }

private inductive PatenteColumn where
  | commerce | financial | telecom | industry
  deriving BEq

private def patenteColumn : String → Option PatenteColumn
  | "commercialTrading" => some .commerce
  | "bank" | "insurer" => some .financial
  | "telecom" => some .telecom
  | "manufacturing" => some .industry
  | _ => none

private def patenteTariff (name : String) (first second third top : Int) : Family :=
  R4.licenceFamily .useOfGoods s!"Patente ({name})"
    { tiers := [{ ceil := 500000000, ppm := first }, { ceil := 10000000000, ppm := second },
        { ceil := 50000000000, ppm := third }], top := { ceil := 0, ppm := top } }
    "CGI arts. 250–254 and LPF art. 83 (2025 and 2026): ordinary qualifying calendar-year turnover excluding tax in one locality"

private def patenteChoice (canon : CanonGlobal) : Option PatenteColumn := do
  let sectors := (companySectors canon).getD []
  if sectors.isEmpty || sectors == ["general"] then return .commerce
  let sector ← sectors.head?
  let column ← patenteColumn sector
  if sectors.all (fun candidate => patenteColumn candidate == some column) then some column else none

private inductive PatenteStartup where
  | ordinary | exempt | unresolved (reason : String)

private def patenteStartDate (date : String) : Option (Nat × Nat × Nat) :=
  match date.splitOn "-" with
  | [year, month, day] =>
    if year.length == 4 && month.length == 2 && day.length == 2 then
      (isoYmd? date).filter (fun (year, _, _) => year > 0)
    else none
  | _ => none

private def patenteStartup (canon : CanonGlobal) : PatenteStartup :=
  if canon.entity != .company || canon.company.turnover <= 0 then .ordinary else
  match (R4.companyJson canon).getObjVal? TaxKernel.K.«businessStartedOn».name with
  | .error _ | .ok .null => .ordinary
  | .ok (.str date) =>
    match patenteStartDate date with
    | none => .unresolved "business commencement date is not a valid YYYY-MM-DD"
    | some (year, month, day) =>
      if canon.year < year then .unresolved "reported turnover predates business commencement"
      else if canon.year < year + 2 then .exempt
      else if canon.year == year + 2 && (month != 1 || day != 1) then
        .unresolved "the 24-month exemption ends during the tax year; eligible turnover is not separated"
      else .ordinary
  | .ok _ => .unresolved "business commencement date is not a valid YYYY-MM-DD"

private def withPatenteColumn (model : GlobalModel) : GlobalModel :=
  { model with
    families := model.families.map fun family =>
      if !family.isFamily patente then family else
        { family with run := fun args canon prior =>
            match patenteStartup canon with
            | .exempt =>
              [charge .useOfGoods "Patente (startup exemption)" canon.company.turnover (fun _ => 0) (fun _ => 0)
                (level := .local) (statute := "CGI art. 253 (2025 and 2026): exonération pour les vingt-quatre premiers mois d’exercice")]
            | .unresolved _ => []
            | .ordinary =>
              match patenteChoice canon with
              | some .commerce => family.run args canon prior
              | some .financial => (patenteTariff "services and financial institutions column" 7500 8000 10000 12000).run args canon prior
              | some .telecom => (patenteTariff "telephony and information technology column" 8000 9500 10000 12000).run args canon prior
              | some .industry => (patenteTariff "industry column" 7000 8000 9000 10000).run args canon prior
              | none => [] }
    unsupported := fun args canon => model.unsupported args canon ++
      (match patenteStartup canon with
      | .exempt => []
      | .unresolved reason => [s!"CGI art. 253: patente not estimated; {reason}"]
      | .ordinary =>
        if canon.entity == .company && canon.company.turnover > 0 && (patenteChoice canon).isNone then
          ["CGI art. 254 and LPF art. 83: patente not estimated; business sector or turnover allocation does not establish an ordinary tariff column"]
        else []) }

def withPatenteSectors (dated : DatedModel) : DatedModel :=
  { dated with base := withPatenteColumn dated.base, years := dated.years.map withPatenteColumn }

private def withCustomsWarnings2026 (dated : DatedModel) : DatedModel :=
  { dated with years := dated.years.map fun model =>
      if (toString model.year) == "2026" then
        { model with unsupported := fun args canon => model.unsupported args canon ++ tariff.unknown canon }
      else model }

end TgGlobal

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain TgGlobal.model args
def main (args : List String) : IO UInt32 :=
  let dated := TgGlobal.Gambling.wrap (TgGlobal.CxxConcepts.wrap TgGlobal.dated)
  let dated := TgGlobal.withShareGainPrices (TgGlobal.withBeverageNotes (TgGlobal.VehicleScope.wrap (TgGlobal.withCorporateNotes2026 dated)))
  let dated := TgGlobal.withPatenteSectors (TgGlobal.withPropertyActScope dated)
  let dated := TgGlobal.withCustomsWarnings2026 dated
  TaxKernel.Global.datedMain legacyMain dated args
