import ESTax.Legacy
import TaxKernel.Global
import TaxKernel.Global.LineGuard
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! # Spain: the 1.x `main` is custom (it prints its own line), so the PIT is `GlobalModel.ofLine` with the exe's own
per-line function (finding K2.0-1; DE pilot pattern). -/

namespace EsGlobal
open TaxKernel TaxKernel.Global Lean

/-- Ordinary residential relief on a single positive net rental amount. The confirmation covers permanent housing,
timely and accurate self-assessment, LAU art. 17.6 compliance, continued eligibility and no competing or special
reduction. The post-transition branch additionally reads the facts of the same landlord's new lease. -/
def ordinaryResidentialRentPct (input : Json) : Option Int := do
  let year := TaxKernel.K.«year».nat input 2025
  if !(year == 2025 || year == 2026) || !TaxKernel.K.«rentalArticle23OrdinaryConditionsConfirmed».bool input then none else
  let signedOn := TaxKernel.K.«rentalLeaseSignedOn».str input
  let signed ← dateKey? signedOn
  if !validDate signedOn || signed < 20230526 || signed / 10000 > year then none else
  if signed < 20261201 then some 50 else -- LIRPF art. 23.2(d), in its 2025 wording, and DT 38.2.
  let initial ← ESTax.optionalCentsField input "rentalInitialMonthlyRent"
  let previous ← ESTax.optionalCentsField input "rentalPreviousIndexedMonthlyRent"
  if TaxKernel.K.«rentalSameLandlordConfirmed».bool input && TaxKernel.K.«rentalLandlordNotLargeHolder».bool input &&
      previous > 0 && initial <= previous && 100 * initial >= 95 * previous then
    some 50 -- LIRPF art. 23.2(a)(2.º); a decrease of more than 5% belongs to art. 23.2(a)(1.º).
  else none

def withResidentialRent (input : Json) : Json :=
  if (input.getObjVal? TaxKernel.K.«rentalReductionPct».name).isOk then input else
  if ESTax.centsField input "rentalIncome" <= 0 then input else
  match ordinaryResidentialRentPct input with
  | some pct => input.setObjVal! TaxKernel.K.«rentalReductionPct».name (toJson pct)
  | none => input

/-- The 1.x exe's output line for one input line (its loop's body without the final `compress`). -/
def pitLine (args : List String) (j : Json) : Json :=
  let force := if args.contains "--separate" then some ESTax.Filing.separate
    else if args.contains "--joint" then some ESTax.Filing.joint else none
  match parseCanon (withResidentialRent j) with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c =>
    let f := match force with
      | some f => some f
      | none => match c.str? "filing" with
        | some "joint" => some ESTax.Filing.joint
        | some "separate" => some ESTax.Filing.separate
        | _ => none
    ESTax.compute f c

def bookedQuotas (stateCents madridCents : Int) : Int × Int :=
  let stateFloor := stateCents / 100
  let madridFloor := madridCents / 100
  let total := numToInt ⟨stateCents + madridCents, 2⟩ -- LIRPF art. 79: «la suma de las cuotas líquidas, estatal y autonómica».
  let extra := total - stateFloor - madridFloor
  let state := stateFloor + (if extra == 2 || (extra == 1 && stateCents % 100 >= madridCents % 100) then 1 else 0)
  (state, total - state)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard bookedQuotas 1282843 1170748 == (12828, 11708)
#guard bookedQuotas 1288154 1176059 == (12881, 11761)
#guard bookedQuotas (-51) 49 == (0, 0)
#guard bookedQuotas (-50) 0 == (0, 0)
#guard bookedQuotas 80 81 == (1, 1)
-- provenance: statute (law/lirpf_boe_20261211.txt, DT 38.2: «contratos de arrendamiento de vivienda que se hubieran celebrado entre las fechas de entrada en vigor de la Ley 12/2023, de 24 de mayo [26 May 2023] ... y el 1 de diciembre de 2026, se les aplicará la reducción prevista en el apartado 2 del artículo 23 ... en su redacción vigente a 31 de diciembre de 2025» = 50 %; the model reads 1 Dec 2026 itself as the new wording): first day in, day before out, last day before 1 Dec 2026 in, 1 Dec 2026 without the art. 23.2(a) facts out, lease year 2027 > tax year 2026 out
#guard ((Json.parse "{\"year\":2026,\"rentalArticle23OrdinaryConditionsConfirmed\":true,\"rentalLeaseSignedOn\":\"2023-05-26\"}").toOption.bind ordinaryResidentialRentPct) == some 50
#guard ((Json.parse "{\"year\":2026,\"rentalArticle23OrdinaryConditionsConfirmed\":true,\"rentalLeaseSignedOn\":\"2023-05-25\"}").toOption.bind ordinaryResidentialRentPct) == none
#guard ((Json.parse "{\"year\":2026,\"rentalArticle23OrdinaryConditionsConfirmed\":true,\"rentalLeaseSignedOn\":\"2026-11-30\"}").toOption.bind ordinaryResidentialRentPct) == some 50
#guard ((Json.parse "{\"year\":2026,\"rentalArticle23OrdinaryConditionsConfirmed\":true,\"rentalLeaseSignedOn\":\"2026-12-01\"}").toOption.bind ordinaryResidentialRentPct) == none
#guard ((Json.parse "{\"year\":2026,\"rentalArticle23OrdinaryConditionsConfirmed\":true,\"rentalLeaseSignedOn\":\"2027-01-15\",\"rentalSameLandlordConfirmed\":true,\"rentalLandlordNotLargeHolder\":true,\"rentalInitialMonthlyRent\":950,\"rentalPreviousIndexedMonthlyRent\":1000}").toOption.bind ordinaryResidentialRentPct) == none
-- provenance: statute (law/lirpf_boe_20261211.txt, art. 23.2(a) 2026 wording: «2.º En el que la renta inicial no sea superior a la última renta del anterior contrato ... en un 50 por ciento»; «1.º ... rebajado en más de un 5 por ciento» is not modelled -> none): initial 950.00 vs previous 1,000.00 is a 5.00 % cut (100 x 95000 = 95 x 100000) -> 50; 949.99 is a 5.001 % cut -> none; same landlord and not a large holder confirmed
#guard ((Json.parse "{\"year\":2026,\"rentalArticle23OrdinaryConditionsConfirmed\":true,\"rentalLeaseSignedOn\":\"2026-12-01\",\"rentalSameLandlordConfirmed\":true,\"rentalLandlordNotLargeHolder\":true,\"rentalInitialMonthlyRent\":950,\"rentalPreviousIndexedMonthlyRent\":1000}").toOption.bind ordinaryResidentialRentPct) == some 50
#guard ((Json.parse "{\"year\":2026,\"rentalArticle23OrdinaryConditionsConfirmed\":true,\"rentalLeaseSignedOn\":\"2026-12-01\",\"rentalSameLandlordConfirmed\":true,\"rentalLandlordNotLargeHolder\":true,\"rentalInitialMonthlyRent\":949.99,\"rentalPreviousIndexedMonthlyRent\":1000}").toOption.bind ordinaryResidentialRentPct) == none
-- provenance: property (cent allocation of the booked state and Madrid quotas, LIRPF art. 79 sum): 12,828.99 + 11,707.01 = 24,536.00 -> floors 12,828 + 11,707, one unit left, state cents 99 >= 01 -> (12,829, 11,707); 12,828.50 + 11,707.50 = 24,536.00, cents 50 >= 50 -> state gets the unit -> (12,829, 11,707)
#guard bookedQuotas 1282899 1170701 == (12829, 11707)
#guard bookedQuotas 1282850 1170750 == (12829, 11707)

def bookedReturn (year : String) (result : Json) : Json :=
  if year != "2025" && year != "2026" then result else
  match (result.getObjValD TaxKernel.K.«detail».name).getObjValD TaxKernel.K.«returns».name with
  | .arr returns =>
    if returns.size != 1 then result else
    match ESTax.optionalCentsField result "incomeTax", ESTax.optionalCentsField result "localIncomeTax" with
    | some state, some madrid =>
      let (central, regional) := bookedQuotas state madrid
      (result.setObjVal! TaxKernel.K.«incomeTax».name (toJson central)).setObjVal! TaxKernel.K.«localIncomeTax».name (toJson regional)
    | _, _ => result
  | _ => result

def bookedPit (m : GlobalModel) (args : List String) (household : HouseholdLine) : Json :=
  bookedReturn (toString m.year) (m.pit args household)

def base : GlobalModel := GlobalModel.ofLine "ES" "Spain" "EUR" 2025 pitLine

/-- The 1.x income tax of a household (for stacking). -/
def pitOf (args : List String) (c : HouseholdLine) : Int := jsonIncomeTax (pitLine args c.raw)

end EsGlobal
