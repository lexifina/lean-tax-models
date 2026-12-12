import TaxKernel.Global.Years
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace AtGlobal.EmployerDz
open Lean TaxKernel TaxKernel.Global

/-- WKG § 122 Abs. 8–9; WKÖ KU2-Hebesätze, Gesamt (WKÖ + Landeskammer).
The annual WKÖ publication quotes the provincial total in percent (2025 / 2026). -/
private def rateBp (year : Nat) (province : String) : Option Int :=
  if year != 2025 && year != 2026 then none else
  match province with
  | "Burgenland" => some 40        -- „0,40% / 0,40%“
  | "Kärnten" => some 37           -- „0,37% / 0,37%“
  | "Niederösterreich" => some (if year == 2025 then 34 else 33) -- „0,34% / 0,33%“
  | "Oberösterreich" => some 31    -- „0,31% / 0,31%“
  | "Salzburg" => some (if year == 2025 then 36 else 35) -- „0,36% / 0,35%“
  | "Steiermark" => some 34        -- „0,34% / 0,34%“
  | "Tirol" => some 39             -- „0,39% / 0,39%“
  | "Vorarlberg" => some 33        -- „0,33% / 0,33%“
  | "Wien" => some 36              -- „0,36% / 0,36%“
  | _ => none

private def whole (record : Json) (key : String) : Option Int :=
  (record.getObjValD key).getInt?.toOption

/-- WKG § 122 Abs. 8–9, FLAG § 41: one confirmed member establishment, one ordinary
employee, twelve equal final monthly wage bases, no excluded pay or reliefs. -/
private def amount (args : List String) (lawDate : Option String) (g : CanonGlobal) (home : Json) : Option Json := do
  let year := g.year
  let selected := lineWhen lawDate g
  guard (g.entity == .household && TaxKernel.K.«entity».str g.raw == "household" && lawDate.isNone &&
    selected.year == year && selected.eventYear == year && whole g.raw "year" == some (year : Int) &&
    whole home "year" == some (year : Int) && whole home "atDzMemberSoleEmployeeYear" == some (year : Int) &&
    whole home "atPayments" == some 12 && args.all (fun arg => !(arg.startsWith "--payments=") || arg == "--payments=12"))
  let [adult] := (TaxKernel.K.«adults».arr home).toList | none
  let fields ← adult.getObj?.toOption
  guard (fields.toList.all (fun field => ["age", "wages"].contains field.1))
  let age ← whole adult "age"
  let wages ← whole adult "wages"
  let monthly ← whole home "atDzMonthlyAssessmentBase"
  let province := TaxKernel.K.«atDzEstablishmentProvince».str home
  let rate ← rateBp year province
  -- WKÖ, FLAG § 41 Abs. 4: „nicht den Betrag von 1.460 EUR“; only unreduced bases here.
  guard (18 ≤ age && age < 60 && monthly > 1460 && monthly * 12 == wages && (monthly * rate) % 100 == 0)
  let monthlyCents := monthly * rate / 100
  return Json.mkObj [("status", toJson "assessed"), ("province", toJson province), ("year", toJson year),
    ("rateBp", toJson rate), ("monthlyBaseEur", toJson monthly), ("monthlyCents", toJson monthlyCents),
    ("annualCents", toJson (12 * monthlyCents)), ("includedInTotals", toJson false),
    ("statute", toJson "WKG § 122 Abs. 8 und 9; FLAG § 41; WKÖ KU2-Hebesätze")]

def supplement (args : List String) (lawDate : Option String) (g : CanonGlobal) (line : String) : String := Id.run do
  let home := g.raw.getObjValD TaxKernel.K.«household».name
  if !(["atDzMemberSoleEmployeeYear", "atDzEstablishmentProvince", "atDzMonthlyAssessmentBase"].any
      (fun key => let value := home.getObjValD key
        !(value == Json.null || value == toJson (0 : Int) || value == toJson ""))) then return line
  let .ok output := Json.parse line | return line
  if (output.getObjVal? TaxKernel.K.«error».name).isOk then return line
  let some assessment := amount args lawDate g home | return (output.setObjVal! TaxKernel.K.«atEmployerDz».name (Json.mkObj
    [("status", toJson "unassessed"), ("reason", toJson "Year, member establishment, single ordinary employee or exact monthly assessment base outside the confirmed scope")])).compress
  let notes := (TaxKernel.K.«unsupported».arr output).map (fun note =>
    match note.getStr? with
    | .ok text => toJson (text.replace "DZ (Kammerumlage 2) and " "")
    | _ => note)
  return ((output.setObjVal! TaxKernel.K.«unsupported».name (.arr notes)).setObjVal! TaxKernel.K.«atEmployerDz».name assessment).compress

end AtGlobal.EmployerDz
