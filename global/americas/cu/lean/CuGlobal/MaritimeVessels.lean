import CuGlobal.InlandVessels
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
National registered maritime vessels, full-year possession; Ley113arts189-194,
separately read in official2021/January2026 texts with the annual budgets.
Art194(a): lists1/2 "diez pesos (10.00) por cada metro y fracción de eslora,
más veinticinco centavos (0.25) por cada tonelada de registro bruto";
(b): list2 passengers "cinco pesos (5.00) ... más doce centavos (0.12)";
(c): list3 "ocho pesos (8.00) ... más veinte centavos (0.20)";
(d/e): list4 "diez pesos (10.00)" or passengers "cinco pesos (5.00)" per metre/fraction;
(f): list5 mechanical "quince pesos (15.00)" per metre/fraction plus
"tres pesos (3.00) por cada caballo de fuerza del motor (HP)";
(g): list5 nonmechanical "cuarenta pesos (40.00)" fixed;
(h): list6 "cinco pesos (5.00) por cada metro y fracción de eslora".
2026only Ley181art73.3 "cinco (5 %) ... hasta el 28 de febrero";
2025 Ley174FinalSixth repeals art158; land-only art89.2 not applied here.
Actual registry/list/units and remaining limits: owners/CU/MARITIME_VESSELS_REVIEW.md.
-/
namespace CuGlobal.MaritimeVessels
open TaxKernel TaxKernel.Global AmerCommon Lean

def lines (g : CanonGlobal) : List (Nat × Json) :=
  (InlandVessels.lines g).filter fun (_,j) => TaxKernel.K.«cuVesselRegistrationGroup».str j == "maritime"

/-- Exact registry quantity, numerator/denominator; no physical mass or generic asset value substituted. -/
def nonnegativeNumber (j : Json) (key : String) : Option (Int × Int) :=
  match j.getObjVal? key with
  | .ok (.num n) => if n.mantissa >= 0 then some (n.mantissa, (10 : Int)^n.exponent) else none
  | _ => none

def lengthMetres (j : Json) : Option Int :=
  match nonnegativeNumber j "cuVesselRegisteredLengthM" with
  | some (n,d) => if n > 0 then some ((n+d-1)/d) else none
  | none => none

def classValid (j : Json) : Bool :=
  let li := TaxKernel.K.«cuVesselMaritimeList».str j
  let use := TaxKernel.K.«cuVesselRegisteredUse».str j
  if li == "1" then ["", "internationalTraffic", "passengers", "cargo", "other"].contains use
  else if li == "2" || li == "4" then ["", "passengers", "cargo", "other"].contains use
  else if li == "3" then ["", "commercialFishing"].contains use
  else if li == "5" then ["", "recreation"].contains use &&
    ["mechanical", "rowing", "sailing", "nonMechanical"].contains (TaxKernel.K.«cuVesselPropulsion».str j)
  else if li == "6" then ["", "stateNonCommercial"].contains use
  else false

/-- Unrounded statutory fee as a rational pair. Only length has the express metre/fraction ceiling. -/
def tariff (j : Json) : Option (Int × Int) := do
  if !classValid j then none else
    let li := TaxKernel.K.«cuVesselMaritimeList».str j
    if li == "5" && TaxKernel.K.«cuVesselPropulsion».str j != "mechanical" then some (40,1)
    else do
      let metres <- lengthMetres j
      if li == "1" || li == "2" || li == "3" then
        let (t,td) <- nonnegativeNumber j "cuVesselGrossRegisterTonnes"
        let passenger := li == "2" && TaxKernel.K.«cuVesselRegisteredUse».str j == "passengers"
        let rate : Int := if li == "3" then 8 else if passenger then 5 else 10
        let cents : Int := if li == "3" then 20 else if passenger then 12 else 25
        some (rate*metres*100*td+cents*t,100*td)
      else if li == "4" then
        some ((if TaxKernel.K.«cuVesselRegisteredUse».str j == "passengers" then 5 else 10)*metres,1)
      else if li == "5" then
        let (hp,hd) <- nonnegativeNumber j "cuVesselRegisteredEngineHp"
        if hp > 0 then some (15*metres*hd+3*hp,hd) else none
      else some (5*metres,1)

def issue (g : CanonGlobal) (j : Json) : Option String :=
  if !(["foreign", "newReg", "cuVesselPriorOwnerPaid"].all (InlandVessels.optionalBoolValid j)) ||
      !(["months", "firstRegYear"].all (InlandVessels.optionalIntValid j)) ||
      !(["sourceCountry", "heldFrom", "heldTo", "cuVesselPaymentDate", "cuVesselOwnerMinistry",
         "cuVesselOwnerSector", "cuVesselPublicUse", "cuVesselMaritimeList", "cuVesselRegisteredUse",
         "cuVesselPropulsion"].all (InlandVessels.optionalStringValid j)) then
    some "maritime vessel factual field has an invalid JSON type"
  else if TaxKernel.K.«cuVesselRegistrationCountry».str j != "CU" then some "Cuban maritime registration not established"
  else if TaxKernel.K.«foreign».bool j || (!(TaxKernel.K.«sourceCountry».str j).isEmpty && (TaxKernel.K.«sourceCountry».str j).toUpper != "CU") then
    some "foreign situs outside the domestic maritime scope"
  else if (InlandVessels.ministryIssue g j).isSome then InlandVessels.ministryIssue g j
  else if !InlandVessels.fullYear g j then some "partial possession, transfer, prior-owner payment or new registration not modelled"
  else if (InlandVessels.paymentFactor g j).isNone then some "payment date invalid or outside the rule year"
  else if !InlandVessels.exempt j && !classValid j then some "maritime registry list/use/propulsion classification not established"
  else if !InlandVessels.exempt j && (tariff j).isNone then
    some "required registered length, gross register tonnes or propulsion-engine HP missing or invalid"
  else none

def statute (g : CanonGlobal) : String :=
  "Ley113 arts154-157,189-194: registered maritime vessel; metre/fraction length ceiling, registered tonnage/HP; art191 exemption; " ++
  (if g.year == 2026 then "Ley181 (2026) arts45(h),73.1/3: maritime tariff and5%payment benefit through28February"
   else "Ley174 (2025) art61(h),FinalSixth: maritime tariff; art158 repealed; land-only art89.2 benefit") ++
  "; amount displayed in whole CUP; fee and payment factor combined before final truncation"

def charges (g : CanonGlobal) : List Charge :=
  (lines g).flatMap fun (i,j) =>
    if (issue g j).isSome then []
    else
      let (n,d) := if InlandVessels.exempt j then (0,1) else (tariff j).getD (0,1)
      [charge .useOfGoods "Impuesto sobre la Propiedad o Posesión de Embarcaciones (maritimas)" (n/d) id
        (fun _ => divR .down (n*(InlandVessels.paymentFactor g j).getD 10000) (d*BP))
        (event := s!"asset {i+1}") (statute := statute g)]

def unsupported (g : CanonGlobal) : List String :=
  (lines g).flatMap fun (i,j) => match issue g j with
    | none => []
    | some why => [s!"5200 asset {i+1}: {why}; maritime vessel amount not computed"]

def family : Family :=
  { name := "5200 propiedad o posesion de embarcaciones maritimas", covers := [.useOfGoods], run := fun _ g _ => charges g }

end CuGlobal.MaritimeVessels
