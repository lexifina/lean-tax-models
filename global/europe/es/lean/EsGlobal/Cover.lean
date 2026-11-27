import EsGlobal.Pit
import EsGlobal.Corporate

/-!
# Spain: optional inputs read by the 2025 model and the 2026 key (absent by default)

| Key | Provision |
|---|---|
| adult election flag plus art93EligibilityConfirmed | LIRPF art. 93 eligibility assertion; a single adult supplies both `art93GeneralTaxableIncome` and `art93SavingsTaxableIncome` for a return with income other than wages |
| adult `taxResident: false` plus `esIrnrGrossRentPensionConfirmed: true` | TRLIRNR arts. 13.1(d), (g), 24.1, 25.1(a), (b): one non-EU/EEA nonresident without a permanent establishment, treaty relief or domestic exemption; `rentalIncome` and the adult's `pension` are gross Spanish rent and the gross annual amount of one qualifying Spanish pension, with no other income |
| disposals[] fundTransfer plus qualifies_under_art94_1a | LIRPF art. 94.1(a): explicit assertion that all applicable transfer conditions are met |
| company line `entityKind` "fund" (`shareholders`) / "reit" (`undistributedProfit`) | LIS art. 29.4 a) (1 % for SICAVs and funds with at least 100 shareholders); Ley 11/2009 arts. 8-9 (SOCIMI: 0 %, 15 % on undistributed profits, Ley 11/2021) |

A special-rule line is used only when its election and eligibility inputs are explicit. Art. 93 bases are in EUR and
exclude income outside the regime; the caller performs sourcing, statutory exclusions and deductions, and sums within
each base without loss offset. The rule computes the national gross liability, not payment on account or net credits.
For art. 94, a transfer alone is insufficient: without a per-disposal qualification
assertion the disposal remains in the ordinary capital-gain computation and is listed as unsupported.
-/

namespace EsGlobal.Cover
open TaxKernel TaxKernel.Global Lean

def arr (j : Json) : List Json := match j with | .arr a => a.toList | _ => []
def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok .null => false | .ok _ => true | .error _ => false
def co (g : CanonGlobal) : Json := g.raw.getObjValD "company"
def bp (x r : Int) : Int := divR .down (x * r) BP
def adultsOf (g : CanonGlobal) : List Json := arr (g.household.raw.getObjValD "adults")
def flagged (g : CanonGlobal) (f : String) : Bool := (strList (co g) "flags").contains f

def withProfit (g : CanonGlobal) (p : Int) : CanonGlobal :=
  { g with company := { g.company with profit := p }, raw := match g.raw.getObjVal? "company" with
    | .ok c => g.raw.setObjVal! "company" (c.setObjVal! "profit" (toJson p)) | .error _ => g.raw }


def ek (g : CanonGlobal) : String := strField g.raw "entityKind"
def regimeElected (a : Json) : Bool := boolField a "impatriateRegime" || boolField a "inboundRegimeElected"

def art93Signal (a : Json) : Bool := regimeElected a || boolField a "art93EligibilityConfirmed"

def keyed (g : CanonGlobal) : Bool :=
  (arr (g.raw.getObjValD "disposals")).any (fun d => boolField d "fundTransfer" || boolField d "qualifies_under_art94_1a")
  || (g.entity == .company && (ek g == "fund" || ek g == "reit"))

/-- art93EligibilityConfirmed is a per-adult, per-tax-year assertion of the substantive art. 93 conditions;
election remains a separate input. -/
def impatriate (a : Json) : Bool := regimeElected a && boolField a "art93EligibilityConfirmed"

def coverF (y : Nat) : Family :=
  { name := "1100/1200 optional inputs (impatriates, collective investment)", covers := [],
    run := fun args g _ =>
      if y != 2025 || g.year != y || !keyed g then [] else
      if g.entity == .company then
        let p := pos g.company.profit
        if ek g == "fund" && intField (co g) "shareholders" 0 ≥ 100 then
          [charge .cit "Impuesto sobre Sociedades (instituciones de inversión colectiva, 1 %)" p id (fun b => bp b 100)
            (statute := "LIS art. 29.4 a): 1 % for SICAVs and investment funds with at least 100 shareholders")]
        else if ek g == "reit" then
          [charge .cit "Impuesto sobre Sociedades (SOCIMI)" p (fun _ => pos (intField (co g) "undistributedProfit")) (fun b => bp b 1500)
            (statute := "Ley 11/2009 art. 9.1 (0 %), 9.4 (15 % on profits not distributed, Ley 11/2021)")]
        else []
      else [] }

def forDisposals (g : CanonGlobal) : CanonGlobal :=
  let js := arr (g.raw.getObjValD "disposals")
  if js.length != g.disposals.length then g else
  { g with disposals := ((g.disposals.zip js).filter fun (_, j) =>
      !(boolField j "fundTransfer" && boolField j "qualifies_under_art94_1a")).map (·.1) }

def art94Signal (d : Json) : Bool := boolField d "fundTransfer" || boolField d "qualifies_under_art94_1a"

def art94Qualified (d : Json) : Bool := boolField d "fundTransfer" && boolField d "qualifies_under_art94_1a"

def unsupported (y : Nat) (_args : List String) (g : CanonGlobal) : List String :=
  if y != 2025 || g.year != y then [] else
  let art94Unconfirmed := (arr (g.raw.getObjValD "disposals")).any
    (fun d => art94Signal d && !art94Qualified d)
  (if art94Unconfirmed then
      ["LIRPF art. 94 reinvestment eligibility is not confirmed; the disposal remains in ordinary capital-gain computation"] else [])

def wrapFam (y : Nat) (f : Family) : Family :=
  if f.covers.contains .cit then
    { f with run := fun a g p => if g.year == y && y == 2025 && g.entity == .company &&
        (ek g == "fund" && intField (co g) "shareholders" 0 ≥ 100 || ek g == "reit")
        then (f.run a g p).filter (fun ch => ch.oecd != .cit) else f.run a g p }
  else { f with run := fun a g p =>
    if (g.year == 2025 || g.year == 2026) && keyed g then f.run a (forDisposals g) p else f.run a g p }

def wrapModel (y : Nat) (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families.map (wrapFam y) ++ [coverF y],
    unsupported := fun args g => m.unsupported args g ++ unsupported y args g }

def irnrRentPensionSignal (adult : Json) : Bool := boolField adult "esIrnrGrossRentPensionConfirmed"

private def irnrSpanishPensionSignal (adult : Json) : Bool := boolField adult "esIrnrSpanishPensionConfirmed"

def declaredNonresident (adult : Json) : Bool :=
  match adult.getObjVal? "taxResident" with
  | .ok (.bool false) => true
  | _ => false

def irnrRentPensionBases (g : CanonGlobal) : Option (Int × Int) := do
  if !(g.year == 2025 || g.year == 2026) || g.entity == .company || !g.household.children.isEmpty then none else
  let [adult] := adultsOf g | none
  if !declaredNonresident adult || !irnrRentPensionSignal adult || boolField adult "art93EligibilityConfirmed" then none else
  let household := g.household.raw
  if !g.incomes.isEmpty || !g.disposals.isEmpty ||
      (["wages", "selfEmployment", "terminationPayment", "employerPensionContribution", "companyCarListPrice",
        "employeeShareBenefit"].any fun key => ESTax.centsField adult key != 0) ||
      (["interest", "dividends", "capitalGains"].any fun key => ESTax.centsField household key != 0)
    then none else
  let rent := ESTax.centsField household "rentalIncome"
  let pension := ESTax.centsField adult "pension"
  if rent ≥ 0 && pension ≥ 0 then some (rent, pension) else none

/-- TRLIRNR arts. 13.1(d), 24.1 and 25.1(b): confirmed gross Spanish-source taxable pension, without a
treaty override or exemption. This component does not classify the separate own-account activity. -/
private def irnrPensionWithActivityBase (g : CanonGlobal) : Option Int := do
  if !(g.year == 2025 || g.year == 2026) || g.entity == .company || !g.household.children.isEmpty then none else
  let adults := adultsOf g
  let ([adult], others) := adults.partition irnrSpanishPensionSignal | none
  let otherWork := ["wages", "terminationPayment", "employerPensionContribution", "companyCarListPrice",
    "employeeShareBenefit"]
  if adults.length > 2 || !declaredNonresident adult || boolField adult "art93EligibilityConfirmed" ||
      !g.incomes.isEmpty || !g.disposals.isEmpty ||
      (otherWork.any fun key => ESTax.centsField adult key != 0) ||
      (others.any fun other => (otherWork ++ ["selfEmployment", "pension"]).any fun key => ESTax.centsField other key != 0) ||
      (["rentalIncome", "interest", "dividends", "capitalGains"].any fun key => ESTax.centsField g.household.raw key != 0) ||
      ESTax.centsField adult "selfEmployment" <= 0 then none else
  let pension := ESTax.centsField adult "pension"
  if pension > 0 then some pension else none

private def irnrBases (g : CanonGlobal) : Option (Int × Int) :=
  (irnrRentPensionBases g).orElse fun _ => (irnrPensionWithActivityBase g).map fun pension => (0, pension)

def irnrRentDue (rent : Int) : Int := divR .halfUp (rent * 2400) BP -- TRLIRNR art. 25.1(a): «el 24 por 100».

def irnrPensionDue (pension : Int) : Int :=
  divR .halfUp (min pension 1200000 * 800 + min (pos (pension - 1200000)) 670000 * 3000 +
    pos (pension - 1870000) * 4000) BP -- TRLIRNR art. 25.1(b): «12.000 … 8»; «6.700 … 30»; «18.700 … En adelante … 40».

def art93Bases (g : CanonGlobal) : Option (Int × Int) := do
  if !(g.year == 2025 || g.year == 2026) || g.entity == .company || !g.household.children.isEmpty then none else
  let [adult] := adultsOf g | none
  if !impatriate adult || (irnrRentPensionSignal adult && declaredNonresident adult) then none else
  let generalKey := "art93GeneralTaxableIncome"
  let savingsKey := "art93SavingsTaxableIncome"
  if has adult generalKey || has adult savingsKey then
    let general ← ESTax.optionalCentsField adult generalKey
    let savings ← ESTax.optionalCentsField adult savingsKey
    if general >= 0 && savings >= 0 then some (general, savings) else none
  else
    let household := g.household.raw
    if !g.incomes.isEmpty || !g.disposals.isEmpty ||
        (["selfEmployment", "pension", "terminationPayment", "employerPensionContribution", "companyCarListPrice",
          "employeeShareBenefit"].any fun key => ESTax.centsField adult key != 0) ||
        (["interest", "dividends", "capitalGains", "rentalIncome"].any fun key => ESTax.centsField household key != 0)
      then none else some (pos (ESTax.centsField adult "wages"), 0)

def art93Due (general savings : Int) : Int :=
  let generalScaled := min general 60000000 * 2400 + pos (general - 60000000) * 4700 -- LIRPF art. 93.2.e).1.º
  let savingsScaled := min savings 600000 * 1900 +
    min (pos (savings - 600000)) 4400000 * 2100 +
    min (pos (savings - 5000000)) 15000000 * 2300 +
    min (pos (savings - 20000000)) 10000000 * 2700 + pos (savings - 30000000) * 3000 -- LIRPF art. 93.2.e).2.º
  divR .halfUp (generalScaled + savingsScaled) BP

def art93RouteKey : String := "_esArt93RoutedBases"
def irnrRouteKey : String := "_esIrnrRentPensionRoutedBases"
def irnrRentPensionRegime : String := "IRNR: rentas inmobiliarias y pensión"

def bookNationalPit (ordinary detail : Json) (due : Int) : Json :=
  let national := ordinary.setObjVal! "incomeTax" (ESTax.jc due)
  let noLocal := national.setObjVal! "localIncomeTax" (toJson (0 : Int))
  let noSurtaxes := noLocal.setObjVal! "surtaxes" (Json.mkObj [])
  noSurtaxes.setObjVal! "detail" detail

def art93Family (family : Family) : Family :=
  let run := fun args g prev =>
    let charges := family.run args g prev
    if (art93Bases g).isSome || (irnrBases g).isSome then charges.filter (·.oecd != .pit) else charges
  { family with run := run }

def wrapArt93 (m : GlobalModel) : GlobalModel :=
  { m with
    route := fun g =>
      let ordinary := m.route g
      let canon := match irnrBases g with
        | some (rent, pension) => { ordinary with raw := ordinary.raw.setObjVal! irnrRouteKey (toJson [rent, pension]) }
        | none => if has ordinary.raw irnrRouteKey then { ordinary with raw := ordinary.raw.setObjVal! irnrRouteKey Json.null } else ordinary
      match art93Bases g with
      | some (general, savings) => { canon with raw := canon.raw.setObjVal! art93RouteKey (toJson [general, savings]) }
      | none => if has canon.raw art93RouteKey then { canon with raw := canon.raw.setObjVal! art93RouteKey Json.null } else canon
    pit := fun args canon =>
      let ordinary := m.pit args canon
      match (canon.raw.getObjValAs? (List Int) irnrRouteKey).toOption with
      | some [rent, pension] =>
        let rentDue := irnrRentDue rent
        let pensionDue := irnrPensionDue pension
        let detail := Json.mkObj [("regime", toJson irnrRentPensionRegime), ("grossRentalIncome", ESTax.jc rent),
          ("grossPension", ESTax.jc pension), ("rentalTax", ESTax.jc rentDue), ("pensionTax", ESTax.jc pensionDue)]
        bookNationalPit ordinary detail (rentDue + pensionDue)
      | _ => match (canon.raw.getObjValAs? (List Int) art93RouteKey).toOption with
        | some [general, savings] =>
          let detail := Json.mkObj [("regime", toJson "LIRPF art. 93"), ("generalBase", ESTax.jc general),
            ("savingsBase", ESTax.jc savings)]
          bookNationalPit ordinary detail (art93Due general savings)
        | _ => ordinary
    pitCharges := fun result =>
      let regime := strField (result.getObjValD "detail") "regime"
      if regime == irnrRentPensionRegime then
        let irnr := flatCharge .pit irnrRentPensionRegime (jInt result "incomeTax")
          (statute := "TRLIRNR arts. 13.1(d), (g), 24.1, 25.1(a), (b): cuota íntegra sobre las rentas declaradas")
        irnr :: (m.pitCharges result).filter (·.oecd != .pit)
      else if regime == "LIRPF art. 93" then
        let special := flatCharge .pit "IRPF régimen especial (trabajadores desplazados)" (jInt result "incomeTax")
          (statute := "LIRPF art. 93.2.c)-e): cuota íntegra sobre las bases declaradas")
        special :: (m.pitCharges result).filter (·.oecd != .pit)
      else m.pitCharges result
    families := m.families.map art93Family
    unsupported := fun args g => m.unsupported args g ++ (
      if (irnrRentPensionBases g).isSome then []
      else if (irnrPensionWithActivityBase g).isSome then
        ["1100 TRLIRNR: pension component only; treatment of the declared own-account activity not determined (incomplete)"]
      else if (adultsOf g).any irnrSpanishPensionSignal then
        ["1100 TRLIRNR: declared Spanish-source pension component scope not established (incomplete)"]
      else if (adultsOf g).any irnrRentPensionSignal then
        ["1100 TRLIRNR: declared rent and pension scope not established; no calculation for this profile (incomplete)"]
      else if (adultsOf g).any art93Signal && (art93Bases g).isNone then
        ["1100 LIRPF art. 93: election, eligibility or taxable bases unconfirmed, or household scope unsupported; ordinary PIT retained (incomplete)"]
      else []) }

def datedArt93 (model : DatedModel) : DatedModel :=
  { model with base := wrapArt93 model.base, years := model.years.map wrapArt93 }

end EsGlobal.Cover
