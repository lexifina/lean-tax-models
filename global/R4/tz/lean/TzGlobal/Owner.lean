import TzGlobal.Sub
import TzGlobal.HouseholdConcepts
import TzGlobal.ResidentInterest
import TzGlobal.Consumption
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TzGlobal.FamilyIds

/-!
Tanzania, Motor Vehicle (Tax on Registration and Transfer) Act Cap. 124 s. 5A
and Third Schedule, inserted by Finance Act 2025 No. 11 ss. 80, 82,
effective 1 July 2025 (s. 2). Held official PDF:
`world/B10-anglophone-africa/tz/law/THE_FINANCE_ACT_2025.pdf`,
TRA Acts index `https://www.tra.go.tz/resource-center/8`,
SHA-256 a294f4b5bfb17bc58035b09d26b433b8a84fd2be0f001f2842f27e24e185e641.
Operative words: "a levy ... on first registration of motor vehicles";
"0 cc to 1000 cc 50,000", "1001 cc to 1500 cc 100,000",
"1501 cc to 2500 cc 150,000", "2501 cc and above 200,000".
Finance Act 2026 s. 57 amends only First Schedule para. 4, leaving this levy
and its Third Schedule rates unchanged for 2026. Held official PDF:
`global/R4/tz/law/tz_finance_act_2026.pdf`,
SHA-256 ea7ad0181a36a7d23b78670e430868903a6a55e2a9d05ed2c8e77c8bd619e9f7.
The separate Third Schedule row reads "Machinery (Excavators, Bulldozers, Fork Lifts) Heading 84.29 and 84.27" — TZS 250,000. The named kinds receive this fixed levy from 1 July 2025 and in 2026; no engine-capacity rate is used for them.
-/

namespace TzGlobal.Owner
open TaxKernel TaxKernel.Global

def vehicleLevy (year : String) : VehicleTax :=
  { name := "HIV Response Levy on first registration",
    occasion := .registration,
    kinds := [.car, .motorcycle, .van, .truck, .bus],
    parts := [(.engineCcm, QtyTable.ofCeilings [(1000, 50000), (1500, 100000), (2500, 150000)] 200000)],
    regFromDate := if year == "2025" then (some (TaxKernel.Global.CalDay.ymd 2025 7 1)) else none,
    statute := "Motor Vehicle (Tax on Registration and Transfer) Act Cap. 124 s. 5A, Third Schedule (Finance Act 2025 ss. 80, 82, effective 1 July 2025); Finance Act 2026 s. 57 leaves Third Schedule unchanged" }

def machineryLevy (year : String) : VehicleTax :=
  { name := "HIV Response Levy on first registration of named machinery",
    occasion := .registration,
    kinds := [.excavator, .bulldozer, .forklift],
    fixed := 250000,
    regFromDate := if year == "2025" then (some (TaxKernel.Global.CalDay.ymd 2025 7 1)) else none,
    statute := "Motor Vehicle (Tax on Registration and Transfer) Act Cap. 124 s. 5A, Third Schedule item 2 (Finance Act 2025 ss. 80, 82, effective 1 July 2025): named machinery of headings 84.29 and 84.27, TZS 250,000; Finance Act 2026 s. 57 leaves Third Schedule unchanged" }

/-! Motorcycle registration tax, distinct from the first-registration licence fee.
Motor Vehicles (Tax on Registration and Transfer) Act Cap. 124 R.E. 2023
ss. 3(1)(b), 4(1)(a), 6, First Schedule para. 4: "In case of motor cycle,
ninety five thousand shillings (95,000/=)". Finance Act 2024 No. 6 s. 63(b)
adds "whether electric or otherwise". Finance Act 2025 No. 11 s. 81 changes
only paragraph 3(b), leaving paragraph 4 in force for 2025. Finance Act 2026
No. 2 ss. 2, 57 substitutes "one hundred and fifty thousand shillings
(150,000/=)" in para. 4 from 1 July 2026. Section 6 allows Gazette exemption
orders, so the raw exemption fact must be explicitly false. The first-
registration-in-Tanzania and Mainland facts are also required explicitly.
Official TRA Acts index: https://www.tra.go.tz/resource-center/8.
Held official PDF SHA-256: Cap. 124
035ad79cb247bc620f49909e16a062390060646e76a5996bef8e092c68757199;
FA2024 bd5951f198eafa40c37f778dcdbf6fb7b374569d557dd951c89937a60493d2d8;
FA2025 a294f4b5bfb17bc58035b09d26b433b8a84fd2be0f001f2842f27e24e185e641;
FA2026 ea7ad0181a36a7d23b78670e430868903a6a55e2a9d05ed2c8e77c8bd619e9f7.
-/
def motorcycleRegistrationBase : VehicleTax :=
  { name := "Motorcycle registration tax on first registration",
    occasion := .registration, kinds := [.motorcycle], fixed := 95000,
    statute := "Motor Vehicles (Tax on Registration and Transfer) Act Cap. 124 R.E. 2023 ss. 3(1)(b), 4(1)(a), 6, First Schedule para. 4; Finance Act 2024 s. 63(b) includes electric and other motorcycles; Finance Act 2025 s. 81 leaves para. 4 unchanged" }

def motorcycleRegistrationTaxes (year : String) : List VehicleTax :=
  if year == "2025" then [motorcycleRegistrationBase]
  else if year == "2026" then
    let base := motorcycleRegistrationBase
    let pre := { base with regToDate := some (TaxKernel.Global.CalDay.ymd 2026 6 30) }
    let pre := { pre with statute := "Cap. 124 First Schedule para. 4, TZS 95,000 through 30 June 2026; Finance Act 2026 ss. 2, 57" }
    let post := { base with fixed := 150000 }
    let post := { post with regFromDate := some (TaxKernel.Global.CalDay.ymd 2026 7 1) }
    let post := { post with statute := "Cap. 124 First Schedule para. 4 as amended by Finance Act 2026 ss. 2, 57, TZS 150,000 from 1 July 2026" }
    [pre, post]
  else []

def motorcycleRawBool? (line : Lean.Json) (key : String) : Option Bool :=
  match line.getObjVal? key with
  | .ok (.bool b) => some b
  | _ => none

def motorcycleRegistrationReady (line : Lean.Json) : Bool :=
  motorcycleRawBool? line "mvFirstTZRegistration" == some true
  && motorcycleRawBool? line "mvMainland" == some true
  && motorcycleRawBool? line "mvRegistrationExempt" == some false

def motorcycleRegistrationCharges (year : String) (g : CanonGlobal) : List Charge :=
  if year != "2025" && year != "2026" then [] else
    (vehicleRecords g).zipIdx.flatMap fun ((v, line, _), k) =>
      if v.kind == .motorcycle && v.newReg && motorcycleRegistrationReady line then
        ((motorcycleRegistrationTaxes year).filter (·.computesIn g v)).map (·.toChargeIn g v k)
      else []

def motorcycleRegistrationNotes (year : String) (g : CanonGlobal) : List String :=
  if year != "2025" && year != "2026" then [] else
    (vehicleRecords g).zipIdx.filterMap fun ((v, line, _), k) =>
      if v.kind != .motorcycle || !v.newReg then none
      else if motorcycleRawBool? line "mvFirstTZRegistration" == some false
           || motorcycleRawBool? line "mvMainland" == some false
           || motorcycleRawBool? line "mvRegistrationExempt" == some true then none
      else if !motorcycleRegistrationReady line then
        some s!"5200 motorcycle registration tax: vehicle {k + 1} ({v.source}): first registration in Tanzania, Mainland or Gazette exemption status not established (grade C)"
      else if ((motorcycleRegistrationTaxes year).filter (·.computesIn g v)).isEmpty then
        some s!"5200 motorcycle registration tax: vehicle {k + 1} ({v.source}): first-registration date needed for 2026 rate (grade C)"
      else none

def motorcycleRegistrationFamily (m : GlobalModel) : Family :=
  { name := "5200 Motorcycle registration tax on first registration",
    covers := [.useOfGoods],
    run := fun _ g _ => motorcycleRegistrationCharges (toString m.year) g }

def levyTaxes (year : String) : List VehicleTax := [vehicleLevy year, machineryLevy year]

def unhandledVehicleKinds (year : String) (g : CanonGlobal) : List String :=
  g.vehicles.zipIdx.filterMap fun (v, k) =>
    if v.newReg && !(([.car, .motorcycle, .van, .truck, .bus, .excavator, .bulldozer, .forklift] : List TaxKernel.Global.VehicleKind).contains v.kind)
      && (vehicleLevy year).window? v != some false then
      some s!"5200 first-registration levy: vehicle {k + 1} ({v.source}, {v.kind}): vehicle class not modelled (grade C)"
    else none

def vehicleLevyFamily (m : GlobalModel) : Family :=
  { name := "5200 HIV Response Levy on first registration",
    covers := [.useOfGoods],
    run := fun _ g _ =>
      if m.year == 2025 || m.year == 2026 then vehicleTaxCharges (levyTaxes (toString m.year)) g else [] }

/-! 2026 ordinary Mainland cash sales: VAT Act Cap. 148 R.E. 2023 s. 5(1):
"the value added tax rate, which shall be eighteen percent". FA2025 s. 124
makes 16 % conditional on payment through a bank or approved electronic system
and a public notice; this path requires `vatPaidCash`. FA2025 s. 135 narrows the Schedule Part I item 9(3) newspaper exemption
to "Newspapers printed and published locally by a person licensed under the
Media Services Act"; a foreign-printed domestic sale is standard-rated from
1 July 2025. Schedule Part I item 16 exempts "Supply of water, except bottled
or canned water or similarly presented water"; item 17 exempts passenger
transport "other than taxi cabs". FA2025 s. 135 changes the separate rental
vehicle wording in item 17. Schedule item 11(2) limits the occupancy exemption
to residential premises; item 12 limits education to approved institutions;
item 13(1) limits exempt financial services to those supplied free of charge.
Schedule item 3 lists specified unprocessed foods, including "Unprocessed
edible vegetables", and does not list processed confectionery. Item 10(1)
limits exempt health care to named or similar services in a Government-approved
institution by or under a registered/recognised qualified provider. The
`tzNonqualifyingWellnessService` subtype attests a service outside item 10(1).
FA2025 s. 135 adds reinsurance to item 13 without changing item 13(1).
FA2026 ss. 91, 96 leave s. 5(1) and these items unchanged. Held official VAT PDF SHA-256
f23548971722ae028c7015087ad5066e08f3bb83e75744ec35b76ef3e7dd9e49;
FA2025 a294f4b5bfb17bc58035b09d26b433b8a84fd2be0f001f2842f27e24e185e641;
FA2026 ea7ad0181a36a7d23b78670e430868903a6a55e2a9d05ed2c8e77c8bd619e9f7.
All three are on the TRA Acts index https://www.tra.go.tz/resource-center/8.
-/
def dateIn2026 (s : String) : Bool :=
  match isoYmd? s with
  | some (y, _, _) => y == 2026
  | none => false

def ordinaryCashVat26Ready (g : CanonGlobal) : Bool :=
  let raw := TaxKernel.K.«consumption».arr g.raw
  g.year == 2026 && g.entity != .company && !g.consumption.isEmpty
  && raw.size == g.consumption.length
  && (g.consumption.zipIdx).all (fun (s, i) =>
    let line := (raw[i]?).getD Lean.Json.null
    ((s.good == .other && TaxKernel.K.«sub».str line == "tzOrdinaryDomestic")
      || (s.good == .newspapers && TaxKernel.K.«sub».str line == "tzForeignPrintedNewspaperDomesticSale")
      || (s.good == .water && TaxKernel.K.«sub».str line == "tzBottledWater")
      || (s.good == .transport && TaxKernel.K.«sub».str line == "tzTaxiFare")
      || (s.good == .rent && TaxKernel.K.«sub».str line == "tzCommercialOfficeRent")
      || (s.good == .education && TaxKernel.K.«sub».str line == "tzNonapprovedCommercialTraining")
      || (s.good == .financial && TaxKernel.K.«sub».str line == "tzFeeBasedFinancialService")
      || (s.good == .food && TaxKernel.K.«sub».str line == "tzProcessedConfectionery")
      || (s.good == .health && TaxKernel.K.«sub».str line == "tzNonqualifyingWellnessService"))
    && dateIn2026 (TzGlobal.tzLineDate line g) && 0 <= s.amount
    && !TaxKernel.K.«imported».bool line false
    && TaxKernel.K.«vatPaidCash».bool line false
    && TaxKernel.K.«vatMainlandDomestic».bool line false)

def ordinaryCashVat26 : Family :=
  { name := "5111 2026 ordinary domestic cash VAT", covers := [.vat],
    run := fun _ g _ =>
      if ordinaryCashVat26Ready g then
        let base := isum (g.consumption.map (·.amount))
        let due := isum (g.consumption.map (fun s => divR .down (s.amount * 1800) 11800))
        [charge .vat "Value Added Tax" base id (fun _ => due)
          (eventTag := some .basket) (bearer := .consumer)
          (statute := "VAT Act Cap. 148 R.E. 2023 s. 5(1), 18 % ordinary Mainland supply; FA2025 s. 124 s. 5(6) bank/electronic 16 % condition excluded by cash payment; FA2025 s. 135 restricts Schedule I item 9(3) newspapers to locally printed and licensed; Schedule I items 3 and 10 limit exempt food and health classes; items 11(2), 12, 13(1), 16 and 17 limit occupancy, education, financial, water and passenger transport exemptions; FA2026 ss. 91, 96 leave these rules unchanged")]
      else [] }

/-! Household purchases of named exempt Mainland supplies in 2026.
VAT Act Cap. 148 R.E. 2023 s. 6(1), Schedule Part I items 9(2)-(3),
3(8), 3(11), 3(17)-(18), 7(1), 11(2), 13(3), 16, 17, 19 and 21 ("Supply of solar panels");
FA2024 s. 110 adds item 34,
"Supply of sewerage services by a water supply and sanitation authority";
FA2025 s. 135 adds item 13(7) "Reinsurance"
and restricts newspapers to those "printed and published locally by a person
licensed under the Media Services Act". FA2026 s. 96 leaves these items
unchanged. Held official PDF SHA-256: VAT Act
f23548971722ae028c7015087ad5066e08f3bb83e75744ec35b76ef3e7dd9e49;
FA2024 bd5951f198eafa40c37f778dcdbf6fb7b374569d557dd951c89937a60493d2d8;
FA2025 a294f4b5bfb17bc58035b09d26b433b8a84fd2be0f001f2842f27e24e185e641;
FA2026 ea7ad0181a36a7d23b78670e430868903a6a55e2a9d05ed2c8e77c8bd619e9f7.
TRA Acts index: https://www.tra.go.tz/resource-center/8.
-/
def exemptCashVat26Ready (g : CanonGlobal) : Bool :=
  let raw := TaxKernel.K.«consumption».arr g.raw
  g.year == 2026 && g.entity != .company && !g.consumption.isEmpty
  && raw.size == g.consumption.length
  && (g.consumption.zipIdx).all (fun (s, i) =>
    let line := (raw[i]?).getD Lean.Json.null
    ((s.good == .books && TaxKernel.K.«sub».str line == "tzPrintedBook")
      || (s.good == .newspapers && TaxKernel.K.«sub».str line == "tzLocalLicensedPrintedNewspaper")
      || (s.good == .water && TaxKernel.K.«sub».str line == "tzUnpackagedWater")
      || (s.good == .transport && TaxKernel.K.«sub».str line == "tzPublicBusPassengerFare")
      || (s.good == .rent && TaxKernel.K.«sub».str line == "tzResidentialOccupancy")
      || (s.good == .insurance && TaxKernel.K.«sub».str line == "tzLifeHealthInsurance")
      || (s.good == .insurance && TaxKernel.K.«sub».str line == "tzReinsurance")
      || (s.good == .other && TaxKernel.K.«sub».str line == "tzFuneralServices")
      || (s.good == .water && TaxKernel.K.«sub».str line == "tzWaterAuthoritySewerage")
      || (s.good == .other && TaxKernel.K.«sub».str line == "tzSolarPanel")
      || (s.good == .food && TaxKernel.K.«sub».str line == "tzPasteurisedCowMilk")
      || (s.good == .food && TaxKernel.K.«sub».str line == "tzWheatMaizeFlour")
      || (s.good == .food && TaxKernel.K.«sub».str line == "tzUnprocessedListedVegetables")
      || (s.good == .medicines && TaxKernel.K.«sub».str line == "tzMinisterApprovedEssentialMedicine")
      || (s.good == .transport && TaxKernel.K.«sub».str line == "tzScheduledAirPassengerFare"))
    && dateIn2026 (TzGlobal.tzLineDate line g) && 0 <= s.amount
    && !TaxKernel.K.«imported».bool line false
    && TaxKernel.K.«vatMainlandDomestic».bool line false)

def exemptCashVat26 : Family :=
  { name := "5111 2026 named exempt Mainland household supplies", covers := [.vat],
    run := fun _ g _ =>
      if exemptCashVat26Ready g then
        [charge .vat "Value Added Tax" (isum (g.consumption.map (·.amount))) id
          (fun _ => 0) (eventTag := some .basket) (bearer := .consumer)
          (statute := "VAT Act Cap. 148 R.E. 2023 s. 6(1), Schedule Part I items 3(8),(11),(17)-(18), 7(1), 9(2)-(3), 11(2), 13(3), 16, 17, 19, 21; FA2024 s. 110 adds item 34 sewerage; FA2025 s. 135 limits item 9(3) and adds item 13(7) reinsurance from 1 July 2025; FA2026 s. 96 leaves these exemptions unchanged")]
      else [] }

/-! Named 2025 household exemptions do not depend on cash payment.
VAT Act Cap. 148 R.E. 2023 s. 6(1), Schedule Part I items 3(8),(11),
(17)-(18), 7(1), 9(2)-(3), 11(2), 13(3), 16, 17, 19, 21; FA2024 s. 110
adds item 34 sewerage, and FA2025 s. 135 adds item 13(7) "Reinsurance"
from 1 July 2025. FA2025 s. 124 adds a 16 percent payment rule only "Where
the supply that is taxable at a standard rate" is paid through a qualifying
bank/electronic system. These named supplies are exempt, not standard-rated.
Held official PDF SHA-256: VAT Act
f23548971722ae028c7015087ad5066e08f3bb83e75744ec35b76ef3e7dd9e49;
FA2024 bd5951f198eafa40c37f778dcdbf6fb7b374569d557dd951c89937a60493d2d8;
FA2025 a294f4b5bfb17bc58035b09d26b433b8a84fd2be0f001f2842f27e24e185e641.
TRA Acts index: https://www.tra.go.tz/resource-center/8.
-/
def exemptBankVat25Ready (g : CanonGlobal) : Bool :=
  let raw := TaxKernel.K.«consumption».arr g.raw
  g.year == 2025 && g.entity != .company && !g.consumption.isEmpty
  && raw.size == g.consumption.length
  && (g.consumption.zipIdx).all (fun (s, i) =>
    let line := (raw[i]?).getD Lean.Json.null
    let sub := TaxKernel.K.«sub».str line
    ((s.good == .books && sub == "tzPrintedBook")
      || (s.good == .newspapers && sub == "tzLocalLicensedPrintedNewspaper")
      || (s.good == .water && sub == "tzUnpackagedWater")
      || (s.good == .transport && sub == "tzPublicBusPassengerFare")
      || (s.good == .rent && sub == "tzResidentialOccupancy")
      || (s.good == .insurance && sub == "tzLifeHealthInsurance")
      || (s.good == .insurance && sub == "tzReinsurance")
      || (s.good == .other && sub == "tzFuneralServices")
      || (s.good == .water && sub == "tzWaterAuthoritySewerage")
      || (s.good == .other && sub == "tzSolarPanel")
      || (s.good == .food && sub == "tzPasteurisedCowMilk")
      || (s.good == .food && sub == "tzWheatMaizeFlour")
      || (s.good == .food && sub == "tzUnprocessedListedVegetables")
      || (s.good == .medicines && sub == "tzMinisterApprovedEssentialMedicine")
      || (s.good == .transport && sub == "tzScheduledAirPassengerFare"))
    && TzGlobal.tzDate (TzGlobal.tzLineDate line g)
    && (sub != "tzReinsurance" || TzGlobal.tzLineDate line g >= "2025-07-01")
    && 0 <= s.amount && !TaxKernel.K.«imported».bool line false
    && TaxKernel.K.«vatMainlandDomestic».bool line false)
  && raw.any (fun line => !TaxKernel.K.«vatPaidCash».bool line false)

def exemptBankVat25 : Family :=
  { name := "5111 2025 named exempt Mainland household supplies, mixed or noncash payment", covers := [.vat],
    run := fun _ g _ =>
      if exemptBankVat25Ready g then
        [charge .vat "Value Added Tax" (isum (g.consumption.map (·.amount))) id
          (fun _ => 0) (eventTag := some .basket) (bearer := .consumer)
          (statute := "VAT Act Cap. 148 R.E. 2023 s. 6(1), Schedule Part I items 3(8),(11),(17)-(18), 7(1), 9(2)-(3), 11(2), 13(3), 16, 17, 19, 21; FA2024 s. 110 item 34 sewerage; FA2025 s. 135 item 13(7) reinsurance from 1 July 2025; FA2025 s. 124 s. 5(6) applies only to standard-rated bank/electronic supplies")]
      else [] }

def ordinaryCashNotes26 (m : GlobalModel) (args : List String) (g : CanonGlobal) : List String :=
  let ns := m.unsupported args g
  if ordinaryCashVat26Ready g || exemptCashVat26Ready g || exemptBankVat25Ready g then
    ns.filter (fun n => !(n.startsWith "5111 grade C: qualified Mainland2025"
      || n.startsWith "VAT Act Cap. 148 Schedule (exemptions) not read"
      || n.startsWith "VAT Act Cap. 148 s. 5 (6)"))
  else ns

/-! 2026 company supplies within named Mainland VAT exemptions.
VAT Act Cap. 148 R.E. 2023 s. 6(1) refers to Schedule exceptions.
Schedule Part I item 9(2) lists "Printed books"; FA2025 s. 135 restricts
item 9(3) to "Newspapers printed and published locally by a person licensed
under the Media Services Act". Item 11(2) covers a right to "occupy and
reside in residential premises". Item 12 also limits education to listed
institution kinds; the broad `tzMinisterApprovedEducation` subtype remains
grade C without an exact listed kind in the owner education path. Item 13(3) lists "Life insurance
or health insurance"; FA2025 s. 135 adds item 13(7), "Reinsurance", from
1 July 2025. Item 16 covers "Supply of water, except bottled or canned water";
item 17 covers passenger transport other than taxis, rental vehicles or boat
charters. Item 19 names "Funeral services"; item 21 lists "Supply of
solar panels". FA2024 s. 110 adds
item 34 sewerage services by a water supply and sanitation authority.
Item 3(8),(11),(17)-(18) names cow milk, unprocessed edible vegetables,
wheat or meslin flour and maize flour; item 7(1) names essential human
and veterinary medicine approved by the responsible Minister.
Item 17 exempts "The transportation of person by any means of conveyance
other than taxi cabs, rental cars or boat charters"; FA2025 s. 135(vii)
substitutes "rental motor vehicles" for "rental cars". The scheduled
air passenger-fare subtype is for a Mainland domestic passenger supply.
FA2025 s. 135 narrows only the separate solar-battery wording of item 21.
FA2026 s. 96 leaves these items unchanged. Held official PDF hashes:
VAT Act f23548971722ae028c7015087ad5066e08f3bb83e75744ec35b76ef3e7dd9e49;
FA2024 bd5951f198eafa40c37f778dcdbf6fb7b374569d557dd951c89937a60493d2d8;
FA2025 a294f4b5bfb17bc58035b09d26b433b8a84fd2be0f001f2842f27e24e185e641;
FA2026 ea7ad0181a36a7d23b78670e430868903a6a55e2a9d05ed2c8e77c8bd619e9f7.
TRA Acts index: https://www.tra.go.tz/resource-center/8.
-/
def exemptCompanyVat26Active (g : CanonGlobal) : Bool :=
  let raw := TaxKernel.K.«sales».arr (g.raw.getObjValD TaxKernel.K.«company».name)
  g.year == 2026 && g.entity == .company && raw.any (fun line =>
    ["tzPrintedBook", "tzLocalLicensedPrintedNewspaper", "tzUnpackagedWater",
     "tzPublicBusPassengerFare", "tzResidentialOccupancy",
     "tzLifeHealthInsurance", "tzReinsurance", "tzFuneralServices",
     "tzWaterAuthoritySewerage", "tzSolarPanel", "tzPasteurisedCowMilk",
     "tzWheatMaizeFlour", "tzUnprocessedListedVegetables",
     "tzMinisterApprovedEssentialMedicine", "tzScheduledAirPassengerFare"].contains (TaxKernel.K.«sub».str line))

def exemptCompanyVat26Ready (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  let raw := TaxKernel.K.«sales».arr co
  g.year == 2026 && g.entity == .company && !g.company.sales.isEmpty
  && raw.size == g.company.sales.length
  && TaxKernel.K.«vatMainlandDomestic».bool co false
  && g.company.inputs.isEmpty && TaxKernel.K.«inputVat».int co 0 == 0
  && (g.company.sales.zipIdx).all (fun (s, i) =>
    let line := (raw[i]?).getD Lean.Json.null
    ((s.good == .books && TaxKernel.K.«sub».str line == "tzPrintedBook")
      || (s.good == .newspapers && TaxKernel.K.«sub».str line == "tzLocalLicensedPrintedNewspaper")
      || (s.good == .water && TaxKernel.K.«sub».str line == "tzUnpackagedWater")
      || (s.good == .transport && TaxKernel.K.«sub».str line == "tzPublicBusPassengerFare")
      || (s.good == .rent && TaxKernel.K.«sub».str line == "tzResidentialOccupancy")
      || (s.good == .insurance && TaxKernel.K.«sub».str line == "tzLifeHealthInsurance")
      || (s.good == .insurance && TaxKernel.K.«sub».str line == "tzReinsurance")
      || (s.good == .other && TaxKernel.K.«sub».str line == "tzFuneralServices")
      || (s.good == .water && TaxKernel.K.«sub».str line == "tzWaterAuthoritySewerage")
      || (s.good == .other && TaxKernel.K.«sub».str line == "tzSolarPanel")
      || (s.good == .food && TaxKernel.K.«sub».str line == "tzPasteurisedCowMilk")
      || (s.good == .food && TaxKernel.K.«sub».str line == "tzWheatMaizeFlour")
      || (s.good == .food && TaxKernel.K.«sub».str line == "tzUnprocessedListedVegetables")
      || (s.good == .medicines && TaxKernel.K.«sub».str line == "tzMinisterApprovedEssentialMedicine")
      || (s.good == .transport && TaxKernel.K.«sub».str line == "tzScheduledAirPassengerFare"))
    && dateIn2026 (TzGlobal.tzLineDate line g) && 0 <= s.net && !s.exported)

def exemptCompanyVat26 : Family :=
  { name := "5111 2026 named exempt domestic supplies", covers := [.vat],
    run := fun _ g _ =>
      if exemptCompanyVat26Ready g then
        [charge .vat "Value Added Tax" (isum (g.company.sales.map (·.net))) id
          (fun _ => 0) (eventTag := some .supplies) (bearer := .consumer)
          (statute := "VAT Act Cap. 148 R.E. 2023 s. 6(1), Schedule Part I items 3(8),(11),(17)-(18), 7(1), 9(2)-(3), 11(2), 13(3), 16, 17, 19, 21; FA2024 s. 110 adds item 34 sewerage; FA2025 s. 135 limits item 9(3) and adds item 13(7) reinsurance from 1 July 2025; FA2026 s. 96 leaves these exemptions unchanged")]
      else [] }

/-! VAT Act Cap. 148 R.E. 2023 Schedule Part I item 12 exempts a supply of
"tuition or instruction for students provided by an institution approved by
the Minister responsible for education, being" an institution in (a)-(e):
specified schools, colleges/universities, adult/vocational/literacy/technical
institutions, disability-education institutions or sportsperson-training
institutions. The named subtype denotes this exact listed/approved category:
the development generator tz_stage10_grids.py describes its categories as
"exact listed/approved category qualifications". Thus the category carries
student tuition and a listed institution; separate raw fields can explicitly
disqualify it. False tuition, malformed fields or an unlisted stated institution
remain uncomputed. Both 2025 and 2026 keys use item 12; FA2025 s. 135 and
FA2026 s. 96 do not change this item.
National Mainland Tanzania. Held official VAT Act PDF SHA-256
f23548971722ae028c7015087ad5066e08f3bb83e75744ec35b76ef3e7dd9e49;
FA2025 a294f4b5bfb17bc58035b09d26b433b8a84fd2be0f001f2842f27e24e185e641;
FA2026 ea7ad0181a36a7d23b78670e430868903a6a55e2a9d05ed2c8e77c8bd619e9f7.
TRA official Acts index: https://www.tra.go.tz/resource-center/8.
-/
def educationVatActive (g : CanonGlobal) : Bool :=
  let basket := TaxKernel.K.«consumption».arr g.raw
  let sales := TaxKernel.K.«sales».arr (g.raw.getObjValD TaxKernel.K.«company».name)
  (g.year == 2025 || g.year == 2026)
  && (basket.any (fun line => TaxKernel.K.«sub».str line == "tzMinisterApprovedEducation")
    || sales.any (fun line => TaxKernel.K.«sub».str line == "tzMinisterApprovedEducation"))

def educationKindListed (line : Lean.Json) : Bool :=
  ["prePrimarySchool", "primarySchool", "secondarySchool", "technicalCollege",
   "communityCollege", "university", "adultEducationInstitution",
   "vocationalTrainingInstitution", "literacyInstitution",
   "technicalEducationInstitution", "disabilityEducationInstitution",
   "sportspersonTrainingInstitution"].contains (TaxKernel.K.«vatEducationInstitutionKind».str line)

def educationLineReady (g : CanonGlobal) (line : Lean.Json) : Bool :=
  TaxKernel.K.«sub».str line == "tzMinisterApprovedEducation"
  -- Schedule Part I item 12: named exact qualified category carries student tuition and listed institution.
  && (match line.getObjVal? TaxKernel.K.«vatStudentTuitionOrInstruction».name with
      | .error _ => true
      | .ok (.bool qualified) => qualified
      | _ => false)
  && (match line.getObjVal? TaxKernel.K.«vatEducationInstitutionKind».name with
      | .error _ => true
      | .ok _ => educationKindListed line)
  && (match isoYmd? (TzGlobal.tzLineDate line g) with
      | some (y, _, _) => y == g.year && (y == 2025 || y == 2026)
      | none => false)

def educationVatReady (g : CanonGlobal) : Bool :=
  if !educationVatActive g then false
  else if g.entity == .company then
    let co := g.raw.getObjValD TaxKernel.K.«company».name
    let raw := TaxKernel.K.«sales».arr co
    !g.company.sales.isEmpty && raw.size == g.company.sales.length
      && TaxKernel.K.«vatMainlandDomestic».bool co false
      && g.company.inputs.isEmpty && TaxKernel.K.«inputVat».int co 0 == 0
      && (g.company.sales.zipIdx).all (fun (sale, i) =>
        let line := (raw[i]?).getD Lean.Json.null
        sale.good == .education && educationLineReady g line
          && 0 <= sale.net && !sale.exported)
  else
    let raw := TaxKernel.K.«consumption».arr g.raw
    !g.consumption.isEmpty && raw.size == g.consumption.length
      && (g.consumption.zipIdx).all (fun (supply, i) =>
        let line := (raw[i]?).getD Lean.Json.null
        supply.good == .education && educationLineReady g line
          && TaxKernel.K.«vatMainlandDomestic».bool line false
          && !TaxKernel.K.«imported».bool line false && 0 <= supply.amount)

def educationVatAmbiguous (g : CanonGlobal) : Bool :=
  educationVatActive g && !educationVatReady g

def educationVat : Family :=
  { name := "5111 qualified education supply", covers := [.vat],
    run := fun _ g _ =>
      if educationVatReady g then
        let company := g.entity == .company
        [charge .vat "Value Added Tax"
          (if company then isum (g.company.sales.map (·.net)) else isum (g.consumption.map (·.amount)))
          id (fun _ => 0) (eventTag := some (if company then .supplies else .basket))
          (bearer := .consumer)
          (statute := "VAT Act Cap. 148 R.E. 2023 s. 6(1), Schedule Part I item 12(a)-(e): tuition or instruction for students by a Minister-approved listed institution; FA2025 s. 135 and FA2026 s. 96 leave item 12 unchanged")]
      else [] }

/-! Mainland Tanzania, VAT Act Cap. 148 R.E. 2023 s. 5(1):
"the value added tax rate, which shall be eighteen percent". The named
nonlife property-insurance supply uses this ordinary rate in 2025 and 2026.
Schedule Part I item 13 lists "Insurance premiums for aircraft", "Life
insurance or health insurance", "Insurance for workers compensation",
"Crop agricultural insurance" and "Livestock farming insurance". FA2025
s. 135 adds "Reinsurance" from 1 July 2025; FA2026 s. 96 leaves item 13
unchanged. These exceptions use an explicitly stated vatInsuranceKind;
an unknown stated class remains uncomputed. Missing exception facts do
not suppress the ordinary rule. Household amounts include VAT; company
net sales exclude VAT and require established domestic registered liability,
no input VAT and no withholding. Both keys retain supply-date checks.
Held official VAT Act Cap. 148 R.E. 2023 PDF, TRA Acts index
https://www.tra.go.tz/resource-center/8, SHA-256
f23548971722ae028c7015087ad5066e08f3bb83e75744ec35b76ef3e7dd9e49;
FA2025 (30 June 2025) a294f4b5bfb17bc58035b09d26b433b8a84fd2be0f001f2842f27e24e185e641;
FA2026 (30 June 2026) ea7ad0181a36a7d23b78670e430868903a6a55e2a9d05ed2c8e77c8bd619e9f7.
-/
def insuranceBroadAmbiguous (g : CanonGlobal) : Bool :=
  let basket := TaxKernel.K.«consumption».arr g.raw
  let sales := TaxKernel.K.«sales».arr (g.raw.getObjValD TaxKernel.K.«company».name)
  (g.year == 2025 || g.year == 2026)
  && (basket.any (fun line => TaxKernel.K.«sub».str line == "tzNonlifePropertyInsurance")
    || sales.any (fun line => TaxKernel.K.«sub».str line == "tzNonlifePropertyInsurance"))

def propertyInsuranceLines (g : CanonGlobal) : List Lean.Json :=
  (if g.entity == .company then TaxKernel.K.«sales».arr (g.raw.getObjValD TaxKernel.K.«company».name)
   else TaxKernel.K.«consumption».arr g.raw).toList

def propertyInsuranceLineRate (g : CanonGlobal) (line : Lean.Json) : Option Int :=
  if TaxKernel.K.«good».str line != "insurance" ||
      TaxKernel.K.«sub».str line != "tzNonlifePropertyInsurance" then none
  else
    let kind := (line.getObjValAs? String "vatInsuranceKind").toOption.getD "ordinaryProperty"
    if kind == "ordinaryProperty" then some 1800 -- VAT Act s. 5(1), 18%, both years.
    else if ["aircraft", "life", "health", "workersCompensation", "cropAgricultural",
             "livestockFarming"].contains kind then some 0 -- Schedule Part I item 13(2)-(6).
    else if kind == "reinsurance" then
      some (if TzGlobal.tzLineDate line g < "2025-07-01" then 1800 else 0) -- FA2025 s. 135.
    else none

def propertyInsuranceVatReady (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  let lines := propertyInsuranceLines g
  insuranceBroadAmbiguous g && !lines.isEmpty &&
  (if g.entity == .company then
    lines.length == g.company.sales.length && g.company.inputs.isEmpty && TaxKernel.K.«inputVat».int co 0 == 0 &&
    TaxKernel.K.«vatDomesticResident».bool co false && TaxKernel.K.«vatLiabilityEstablished».bool co false &&
    TaxKernel.K.«vatMainlandDomestic».bool co false && TaxKernel.K.«vatBuyerRegistered».bool co false &&
    TaxKernel.K.«vatNoWithholding».bool co false &&
    ["tzRegistered2025", "tzRegistered2026"].contains (TaxKernel.K.«vatRegime».str co)
   else g.entity == .household && lines.length == g.consumption.length) &&
  lines.all (fun line =>
    (propertyInsuranceLineRate g line).isSome && (match isoYmd? (TzGlobal.tzLineDate line g) with | some (y, _, _) => y == g.year && (y == 2025 || y == 2026) | none => false) &&
    !TaxKernel.K.«imported».bool line false &&
    (if g.entity == .company then !TaxKernel.K.«exported».bool line false && 0 <= TaxKernel.K.«net».int line (-1)
     else TaxKernel.K.«vatPaidCash».bool line false && TaxKernel.K.«vatMainlandDomestic».bool line false &&
       0 <= TaxKernel.K.«amount».int line (-1)))

def propertyInsuranceVat : Family :=
  { name := "5111 nonlife property insurance supply", covers := [.vat],
    run := fun _ g _ =>
      if propertyInsuranceVatReady g then
        let company := g.entity == .company
        (propertyInsuranceLines g).map fun line =>
          let rate := (propertyInsuranceLineRate g line).getD 1800
          charge .vat "Value Added Tax" (intField line (if company then "net" else "amount") 0)
            id (fun n => divR .down (n * rate) (if company then 10000 else 10000 + rate))
            (eventTag := some (if company then .supplies else .basket)) (bearer := .consumer)
            (statute := "VAT Act Cap. 148 R.E. 2023 s. 5(1): eighteen percent; s. 6(1), Schedule Part I item 13(2)-(6); FA2025 s. 135 item 13(7), unchanged by FA2026 s. 96")
      else [] }

/-! VAT Act Cap. 148 R.E. 2023 Schedule Part I item 27:
"A supply of double refined edible oil from locally grown seeds by a local
manufacturer from 1st July, 2022 to 30th June, 2024." FA2024 s. 110(e),
FA2025 s. 135(ix) and FA2026 s. 96(a)(iv) successively extend the period
through 30 June 2027. FA2024 s.110(e) substitutes "1st July, 2024 to
30th June, 2025"; FA2025 s.135(ix) substitutes "1st July, 2025 to 30th June,
2026"; FA2026 s.96(a)(iv) substitutes "1st July, 2026 to 30th June, 2027".
The named subtype is an exact qualified category (tz_stage10_grids.py:3/16),
carrying double refinement, locally grown seeds and local-manufacturer supply.
An explicitly false or malformed `vatLocalManufacturer` field disqualifies it;
absence retains the exact category facts. Both 2025 and 2026 use these periods.
Held official PDF SHA-256: VAT Act
f23548971722ae028c7015087ad5066e08f3bb83e75744ec35b76ef3e7dd9e49;
FA2024 bd5951f198eafa40c37f778dcdbf6fb7b374569d557dd951c89937a60493d2d8;
FA2025 a294f4b5bfb17bc58035b09d26b433b8a84fd2be0f001f2842f27e24e185e641;
FA2026 ea7ad0181a36a7d23b78670e430868903a6a55e2a9d05ed2c8e77c8bd619e9f7.
TRA Acts index: https://www.tra.go.tz/resource-center/8.
-/
def oilVatActive (g : CanonGlobal) : Bool :=
  let basket := TaxKernel.K.«consumption».arr g.raw
  let sales := TaxKernel.K.«sales».arr (g.raw.getObjValD TaxKernel.K.«company».name)
  (g.year == 2025 || g.year == 2026) &&
    (basket.any (fun line => TaxKernel.K.«sub».str line == "tzLocalDoubleRefinedOilLocalSeeds") ||
     sales.any (fun line => TaxKernel.K.«sub».str line == "tzLocalDoubleRefinedOilLocalSeeds"))

def oilLineDateReady (g : CanonGlobal) (line : Lean.Json) : Bool :=
  match isoYmd? (TzGlobal.tzLineDate line g) with
  | some (y, _, _) => y == g.year && (y == 2025 || y == 2026)
  | none => false

def oilVatReady (g : CanonGlobal) : Bool :=
  if !oilVatActive g then false
  else if g.entity == .company then
    let co := g.raw.getObjValD TaxKernel.K.«company».name
    let raw := TaxKernel.K.«sales».arr co
    !g.company.sales.isEmpty && raw.size == g.company.sales.length
      && TaxKernel.K.«vatMainlandDomestic».bool co false
      && g.company.inputs.isEmpty && TaxKernel.K.«inputVat».int co 0 == 0
      && (g.company.sales.zipIdx).all (fun (sale, i) =>
        let line := (raw[i]?).getD Lean.Json.null
        sale.good == .food && TaxKernel.K.«sub».str line == "tzLocalDoubleRefinedOilLocalSeeds"
          -- Schedule Part I item 27: exact qualified category states local-manufacturer supply.
          && (match line.getObjVal? TaxKernel.K.«vatLocalManufacturer».name with
              | .error _ => true
              | .ok (.bool qualified) => qualified
              | _ => false)
          && oilLineDateReady g line && 0 <= sale.net && !sale.exported)
  else
    let raw := TaxKernel.K.«consumption».arr g.raw
    !g.consumption.isEmpty && raw.size == g.consumption.length
      && (g.consumption.zipIdx).all (fun (supply, i) =>
        let line := (raw[i]?).getD Lean.Json.null
        supply.good == .food && TaxKernel.K.«sub».str line == "tzLocalDoubleRefinedOilLocalSeeds"
          -- Schedule Part I item 27: exact qualified category states local-manufacturer supply.
          && (match line.getObjVal? TaxKernel.K.«vatLocalManufacturer».name with
              | .error _ => true
              | .ok (.bool qualified) => qualified
              | _ => false)
          && TaxKernel.K.«vatMainlandDomestic».bool line false
          && !TaxKernel.K.«imported».bool line false
          && oilLineDateReady g line && 0 <= supply.amount)

def oilVat : Family :=
  { name := "5111 qualified local edible-oil supply", covers := [.vat],
    run := fun _ g _ =>
      if oilVatReady g then
        let company := g.entity == .company
        [charge .vat "Value Added Tax"
          (if company then isum (g.company.sales.map (·.net)) else isum (g.consumption.map (·.amount)))
          id (fun _ => 0) (eventTag := some (if company then .supplies else .basket))
          (bearer := .consumer)
          (statute := "VAT Act Cap. 148 R.E. 2023 s. 6(1), Schedule Part I item 27: double refined edible oil from locally grown seeds supplied by a local manufacturer; FA2024 s. 110(e), FA2025 s. 135(ix), FA2026 s. 96(a)(iv) extend the exemption through 30 June 2027")]
      else [] }

/-! Stamp Duty Act Cap. 189 R.E. 2023 Schedule item 22(c),
"for conveyance of agricultural land". Finance Act 2026 s. 69(d)
replaces the item's TShs. 500 with "0.5% of the value" from 1 July 2026.
The generic item 22(a)-(b) conveyance bands are not the item 22(c) rate.
The raw `agricultural` flag distinguishes the land class. A missing flag
cannot establish which item 22 rate applies. Even a true flag does not establish
the instrument, exemptions, prior agreement duty or the 2026 value basis.
Land purchases without an explicit false flag remain grade C.
Held official PDF SHA-256: Stamp Duty Act
de7601d8d59148de2f1503c6bb89989e169f5f35ee43a35839046657dea43a31;
Finance Act 2026 ea7ad0181a36a7d23b78670e430868903a6a55e2a9d05ed2c8e77c8bd619e9f7.
TRA Acts index: https://www.tra.go.tz/resource-center/8.
-/
def unresolvedLandStampEvents (g : CanonGlobal) : List String :=
  let raw := TaxKernel.K.«purchases».arr g.raw
  if g.year != 2025 && g.year != 2026 then [] else
    g.purchases.zipIdx.filterMap fun (p, i) =>
      let line := (raw[i]?).getD Lean.Json.null
      let nonagricultural :=
        match line.getObjVal? TaxKernel.K.«agricultural».name with
        | .ok (.bool false) => true
        | _ => false
      if p.kind == .land && !nonagricultural then
        some s!"purchase {i + 1}"
      else none

/-! Stamp Duty Act Cap. 189 R.E. 2023 Schedule item 61(a) applies to a
"TRANSFER, whether with or without consideration" of shares in an incorporated
company and charges "1 percent of the value of the shares approved by the Board".
The item also credits a previously stamped sale agreement and has a distinct
liquidator-transfer amount. A generic purchase price or assessed value does
not establish Board approval or the kind of transfer instrument. No figure is
assigned until those facts are supplied. FA2026 s. 69 leaves item 61 unchanged.
Held official PDF SHA-256: Stamp Duty Act
de7601d8d59148de2f1503c6bb89989e169f5f35ee43a35839046657dea43a31;
FA2026 ea7ad0181a36a7d23b78670e430868903a6a55e2a9d05ed2c8e77c8bd619e9f7.
TRA Acts index: https://www.tra.go.tz/resource-center/8.
-/
def unresolvedShareStampEvents (g : CanonGlobal) : List String :=
  if g.year != 2025 && g.year != 2026 then [] else
    g.purchases.zipIdx.filterMap fun (p, i) =>
      if p.kind == .unlistedShares then some s!"purchase {i + 1}"
      else none

def ownerStampFamilies (year : String) (fs : List Family) : List Family :=
  fs.map fun f =>
    if (year == "2025" || year == "2026") &&
       (f.id == some TzGlobal.FamilyIds.fam4400StampDutyOnConveyancesOnSaleImmov) then
      { f with run := fun es g rs =>
          let blocked := unresolvedLandStampEvents g
          (f.run es g rs).filter (fun c => !blocked.contains c.event) }
    else if (year == "2025" || year == "2026") &&
            (f.id == some TzGlobal.FamilyIds.fam4400StampDutyOnTransfersOfSharesUnlis) then
      { f with run := fun es g rs =>
          let blocked := unresolvedShareStampEvents g
          (f.run es g rs).filter (fun c => !blocked.contains c.event) }
    else f

/-! Exact SDL employer exemptions on both year keys.
Vocational Education and Training Act Cap. 82 R.E. 2023 s. 19(1):
"The provisions of section 14 shall not apply to" (b) "Diplomatic
Missions", (c) "the United Nations and its organisations", and (h) "local
government authority". Finance Act 2024 s. 112 adds only item (k);
Finance Act 2026 ss. 2, 98 changes only item (a), leaving these three
categorical exemptions in 2025 and 2026. A raw `sdlExempt:true` with one
of these exact item citations suppresses the generated charge; another or
missing item leaves the exemption unclassified (grade C).
Held official PDF SHA-256: Cap. 82
eac6e92d2f04b6782fa6f564fce518d49177d38a3715b247948a16a99b29d71e;
FA2024 bd5951f198eafa40c37f778dcdbf6fb7b374569d557dd951c89937a60493d2d8;
FA2026 ea7ad0181a36a7d23b78670e430868903a6a55e2a9d05ed2c8e77c8bd619e9f7.
TRA Acts index: https://www.tra.go.tz/resource-center/8.
-/
def sdlExemptionStatus (line : Lean.Json) : Nat :=
  if !TaxKernel.K.«sdlExempt».bool line false then 0
  else if ["19(1)(b)", "19(1)(c)", "19(1)(h)"].contains (TaxKernel.K.«sdlExemptionItem».str line) then 1
  else 2

def sdlSuppressedEvents (g : CanonGlobal) : List String :=
  if g.entity == .company then
    if 0 < g.company.payroll && sdlExemptionStatus (g.raw.getObjValD TaxKernel.K.«company».name) != 0 then
      ["payroll"] else []
  else
    g.household.adults.zipIdx.filterMap fun (adult, i) =>
      if 0 < adult.wages && sdlExemptionStatus (adultJson g i) != 0 then
        some s!"adult {i + 1} wages" else none

def sdlUnclassifiedExemptionNotes (g : CanonGlobal) : List String :=
  if g.entity == .company then
    if 0 < g.company.payroll && sdlExemptionStatus (g.raw.getObjValD TaxKernel.K.«company».name) == 2 then
      ["3000 Skills and Development Levy: payroll: claimed section 19 exemption item not established (grade C)"]
    else []
  else
    g.household.adults.zipIdx.filterMap fun (adult, i) =>
      if 0 < adult.wages && sdlExemptionStatus (adultJson g i) == 2 then
        some s!"3000 Skills and Development Levy: adult {i + 1} wages: claimed section 19 exemption item not established (grade C)"
      else none

def ownerSdlFamilies (year : String) (fs : List Family) : List Family :=
  fs.map fun f =>
    if (year == "2025" || year == "2026") &&
       (f.id == some TzGlobal.FamilyIds.fam3000SkillsAndDevelopmentLevy35OfGross) then
      { f with run := fun es g rs =>
          let blocked := sdlSuppressedEvents g
          (f.run es g rs).filter (fun c => !blocked.contains c.event) }
    else f

/-! Excise (Management and Tariff) Act Cap. 147 R.E. 2023 s. 137:
"Scheduled articles remaining on board and exported in the aircraft or
vessels in which they are imported, whether as stores or otherwise, shall
be exempted from liability to the duty." Section 139: an article entered
under bond for export/transhipment/transit or aircraft/vessel stores and
proved to the Commissioner General to have been duly exported or so used
is exempt. Finance Acts 2025 Part VIII and 2026 Part IV leave ss. 137/139
unchanged. Exact input facts are required; incomplete claims remain grade C.
Official held Cap147 PDF SHA-256
c76627e27923c9d4a4bdced0b1e993b253c386c1f825c2d9227df61c2656fefb;
FA2025/26 SHA-256 respectively
a294f4b5bfb17bc58035b09d26b433b8a84fd2be0f001f2842f27e24e185e641,
ea7ad0181a36a7d23b78670e430868903a6a55e2a9d05ed2c8e77c8bd619e9f7.
-/
def exciseRawTrue (line : Lean.Json) (key : String) : Bool :=
  match line.getObjVal? key with | .ok (.bool true) => true | _ => false

def exciseExemptionStatus (line : Lean.Json) : Nat :=
  match line.getObjVal? TaxKernel.K.«exciseExempt».name with
  | .error _ => 0
  | .ok (.bool false) => 0
  | .ok (.bool true) =>
    let item := TaxKernel.K.«exciseExemptionItem».str line
    if item == "137" && exciseRawTrue line "imported" &&
       ["aircraft", "vessel"].contains (TaxKernel.K.«exciseImportCarrier».str line) &&
       exciseRawTrue line "exciseRemainedOnBoard" &&
       exciseRawTrue line "exciseExported" &&
       exciseRawTrue line "exciseExportedSameCarrier" then 1
    else if item == "139" && exciseRawTrue line "exciseEnteredUnderBond" &&
            ["export", "transhipment", "transit", "aircraftStores", "vesselStores"].contains
              (TaxKernel.K.«exciseBondedPurpose».str line) &&
            exciseRawTrue line "exciseDulyExportedOrUsed" &&
            exciseRawTrue line "exciseCommissionerSatisfied" then 1
    else 2
  | .ok _ => 2

def exciseExemptionNotes (g : CanonGlobal) : List String :=
  let raw := TaxKernel.K.«consumption».arr g.raw
  g.consumption.zipIdx.filterMap fun (_, i) =>
    let line := (raw[i]?).getD Lean.Json.null
    if exciseExemptionStatus line == 2 then
      some s!"5121 consumption line {i + 1}: section 137/139 exemption facts not established (grade C)"
    else none

/-! Excise (Management and Tariff) Act Cap. 147 R.E. 2023 s. 130(2)
permits the Minister "by Order published in the Gazette" to remit duty
"in whole or in part" on imported or purchased goods in the public
interest. Sections 130(4)-(6) require the relevant approval and Gazette
order, identified goods, time limit and conditions, and end remission on
transfer to a person who is not entitled. Finance Act 2026 No. 2 s. 9
adds s. 146B from 1 July 2026 for qualifying mining construction goods,
again requiring Cabinet approval and a Gazette order with goods, period
and conditions; petroleum products are excluded. No individual order is
established here. An explicit remission claim therefore has no computed
excise amount until its order and terms are known, on either year key.
Official held Cap. 147 PDF SHA-256
c76627e27923c9d4a4bdced0b1e993b253c386c1f825c2d9227df61c2656fefb;
FA2026 PDF SHA-256
ea7ad0181a36a7d23b78670e430868903a6a55e2a9d05ed2c8e77c8bd619e9f7.
-/
def exciseRemissionClaimed (line : Lean.Json) : Bool :=
  match line.getObjVal? TaxKernel.K.«exciseRemission».name with
  | .error _ => false
  | .ok (.bool false) => false
  | .ok _ => true

def exciseRemissionNotes (g : CanonGlobal) : List String :=
  let raw := TaxKernel.K.«consumption».arr g.raw
  g.consumption.zipIdx.filterMap fun (_, i) =>
    let line := (raw[i]?).getD Lean.Json.null
    if exciseRemissionClaimed line && exciseExemptionStatus line != 1 then
      some s!"5121 consumption line {i + 1}: Gazette remission order, goods, period or entitlement not established (grade C)"
    else none

/-! Domestic beer made from 100% locally grown barley, Cap. 147 Fourth Schedule
HS 2203.00.10/.90. Finance Act 2025 No. 11 s. 34(h) prints old/new
"Made from 100 % Locally Grown Barley" TZS 620/630 per litre, effective
1 July 2025 (s. 2). Finance Act 2026 No. 2 ss. 2, 10 prints old/new
TZS 630/680.40 per litre, effective 1 July 2026. This path requires an
explicit domestic-production flag and exact barley class. Other classes use
the existing excise family. Held official PDFs: FA2025 SHA-256
a294f4b5bfb17bc58035b09d26b433b8a84fd2be0f001f2842f27e24e185e641;
FA2026 SHA-256 ea7ad0181a36a7d23b78670e430868903a6a55e2a9d05ed2c8e77c8bd619e9f7.
-/
def localBarleyRule (rate den : Int) (fromDate toDate : Option TaxKernel.Global.CalDay) : ExciseRule :=
  { good := .beer, sub := TzGlobal.TzSub.«localBarley100».text, imported := some false,
    name := "Excise duty (beer, 100% locally grown barley)",
    perUnitNum := rate, perUnitDen := den,
    validFrom := fromDate, validTo := toDate,
    statute := "Excise (Management and Tariff) Act Cap. 147 Fourth Schedule HS 2203.00.10/.90; Finance Act 2025 s. 34(h), Finance Act 2026 s. 10: locally produced beer made from 100% locally grown barley" }

def localBarleyRules (year : String) : List ExciseRule :=
  if year == "2025" then
    [localBarleyRule 620 1 none (some (TaxKernel.Global.CalDay.ymd 2025 7 1)),
     localBarleyRule 630 1 (some (TaxKernel.Global.CalDay.ymd 2025 7 1)) none]
  else if year == "2026" then
    [localBarleyRule 630 1 none (some (TaxKernel.Global.CalDay.ymd 2026 7 1)),
     localBarleyRule 68040 100 (some (TaxKernel.Global.CalDay.ymd 2026 7 1)) none]
  else []

def localBarleyActive (g : CanonGlobal) : Bool :=
  (consumptionX g).any fun (s, x) => s.good == .beer && TzGlobal.TzSub.ofText x.sub == TzGlobal.TzSub.«localBarley100»

def localBarleyCharges (year : String) (g : CanonGlobal) : List Charge :=
  if year != "2025" && year != "2026" then [] else
    let raw := TaxKernel.K.«consumption».arr g.raw
    (consumptionX g).zipIdx.flatMap fun ((s, x), i) =>
      let line := (raw[i]?).getD Lean.Json.null
      if s.good == .beer && TzGlobal.TzSub.ofText x.sub == TzGlobal.TzSub.«localBarley100» &&
         (match line.getObjVal? TaxKernel.K.«imported».name with | .ok (.bool false) => true | _ => false) &&
         (dayOfYear? g.year x.date.text).isSome &&
         exciseExemptionStatus line == 0 && !exciseRemissionClaimed line then
        ((localBarleyRules year).filter (·.appliesTo g.year s x)).map (·.toCharge g.year s x)
      else []

def localBarleyFamily (year : String) : Family :=
  { name := "5121 beer from 100% locally grown barley", covers := [.excise],
    run := fun _ g _ => localBarleyCharges year g }

def localBarleyNotes (g : CanonGlobal) : List String :=
  let raw := TaxKernel.K.«consumption».arr g.raw
  (consumptionX g).zipIdx.filterMap fun ((s, x), i) =>
    let line := (raw[i]?).getD Lean.Json.null
    if exciseExemptionStatus line != 0 || exciseRemissionClaimed line then none
    else if s.good == .beer && TzGlobal.TzSub.ofText x.sub == TzGlobal.TzSub.«localBarley100» &&
       !(match line.getObjVal? TaxKernel.K.«imported».name with | .ok (.bool false) => true | _ => false) then
      some s!"5121 beer line {i + 1}: domestic production not established (grade C)"
    else if s.good == .beer && TzGlobal.TzSub.ofText x.sub == TzGlobal.TzSub.«localBarley100» &&
            (dayOfYear? g.year x.date.text).isNone then
      some s!"5121 beer line {i + 1}: dated supply required for the applicable rate (grade C)"
    else none

/-! Imported nonliquid margarine, HS 1517.10.00, under the Cap. 147
Fourth Schedule. Finance Act 2025 No. 11 ss. 2, 34(a) adds TZS 500/kg
from 1 July 2025 (old column N/A). Finance Act 2026 No. 2 ss. 2, 10
raises it to TZS 540/kg from 1 July 2026 (old column 500).
Original English: "Margarine, excluding liquid margarine — Imported".
Cap. 147 R.E. 2023 s. 130(2), (4) allows Gazette remissions;
ss. 137 and 139 exempt goods remaining aboard the importing vessel or
aircraft and certain bonded exports, transit and stores. This exact
Mainland import path requires explicit no-remission and no-exemption facts. Held official SHA-256:
FA2025 a294f4b5bfb17bc58035b09d26b433b8a84fd2be0f001f2842f27e24e185e641;
FA2026 ea7ad0181a36a7d23b78670e430868903a6a55e2a9d05ed2c8e77c8bd619e9f7;
Cap147 c76627e27923c9d4a4bdced0b1e993b253c386c1f825c2d9227df61c2656fefb.
-/
def margarineExciseRule (rate : Int) (fromDate toDate : Option TaxKernel.Global.CalDay) : ExciseRule :=
  { good := .food, sub := TzGlobal.TzSub.«tzImportedNonliquidMargarine».text, imported := some true,
    name := "Excise duty (imported nonliquid margarine)",
    perKgNum := rate, validFrom := fromDate, validTo := toDate,
    statute := "Excise (Management and Tariff) Act Cap. 147 Fourth Schedule HS 1517.10.00; Finance Act 2025 s. 34(a), Finance Act 2026 s. 10; imported nonliquid margarine by kg, no remission" }

def margarineExciseRules (year : String) : List ExciseRule :=
  if year == "2025" then [margarineExciseRule 500 (some (TaxKernel.Global.CalDay.ymd 2025 7 1)) none]
  else if year == "2026" then
    [margarineExciseRule 500 none (some (TaxKernel.Global.CalDay.ymd 2026 7 1)),
     margarineExciseRule 540 (some (TaxKernel.Global.CalDay.ymd 2026 7 1)) none]
  else []

def margarineExciseReady (g : CanonGlobal) (line : Lean.Json) (x : SpendX) : Bool :=
  (match line.getObjVal? TaxKernel.K.«imported».name with | .ok (.bool true) => true | _ => false) &&
  (match line.getObjVal? TaxKernel.K.«exciseRemission».name with | .ok (.bool false) => true | _ => false) &&
  (match line.getObjVal? TaxKernel.K.«exciseExempt».name with | .ok (.bool false) => true | _ => false) &&
  (match line.getObjVal? TaxKernel.K.«exciseMainland».name with | .ok (.bool true) => true | _ => false) &&
  0 < x.massG && (dayOfYear? g.year x.date.text).isSome

def margarineExciseCharges (year : String) (g : CanonGlobal) : List Charge :=
  if year != "2025" && year != "2026" then [] else
    let raw := TaxKernel.K.«consumption».arr g.raw
    (consumptionX g).zipIdx.flatMap fun ((s, x), i) =>
      let line := (raw[i]?).getD Lean.Json.null
      if s.good == .food && TzGlobal.TzSub.ofText x.sub == TzGlobal.TzSub.«tzImportedNonliquidMargarine» &&
         margarineExciseReady g line x then
        let measured := { s with quantity := x.massG }
        ((margarineExciseRules year).filter (·.appliesTo g.year measured x)).map (·.toCharge g.year measured x)
      else []

def margarineExciseFamily (year : String) : Family :=
  { name := "5121 imported nonliquid margarine", covers := [.excise],
    run := fun _ g _ => margarineExciseCharges year g }

def margarineExciseNotes (g : CanonGlobal) : List String :=
  let raw := TaxKernel.K.«consumption».arr g.raw
  (consumptionX g).zipIdx.filterMap fun ((s, x), i) =>
    let line := (raw[i]?).getD Lean.Json.null
    if exciseExemptionStatus line != 0 || exciseRemissionClaimed line then none
    else if s.good == .food && TzGlobal.TzSub.ofText x.sub == TzGlobal.TzSub.«tzImportedNonliquidMargarine» &&
       !(g.year == 2025 && (dayOfYear? g.year x.date.text).isSome && x.date.text < "2025-07-01") &&
       !margarineExciseReady g line x then
      some s!"5121 margarine line {i + 1}: Mainland import, positive mass, date, no-remission or no-exemption fact not established (grade C)"
    else none

/-! Cap. 147 Fourth Schedule HS 2203.00.10/.90 separates locally produced
beer "Made from 100 % Locally Grown Barley" from beer "Made from wholly
or partially Imported Barley" and imported beer. Finance Act 2025 No. 11
ss. 2, 34(h) and Finance Act 2026 No. 2 ss. 2, 10 print distinct rates
from 1 July of each year. An unclassified local beer line cannot select
either domestic rate; a line without its dated supply cannot select a
half-year rate. The generated families still calculate exact dated classes.
Held official FA2025/26 PDF SHA-256 respectively
a294f4b5bfb17bc58035b09d26b433b8a84fd2be0f001f2842f27e24e185e641,
ea7ad0181a36a7d23b78670e430868903a6a55e2a9d05ed2c8e77c8bd619e9f7.
-/
def beerBaseBlocked (g : CanonGlobal) (s : Spend) (x : SpendX) (line : Lean.Json) : Bool :=
  if s.good != .beer || TzGlobal.TzSub.ofText x.sub == TzGlobal.TzSub.«localBarley100» then false
  else if (dayOfYear? g.year x.date.text).isNone ||
          !(x.date.text.startsWith s!"{g.year}-") then true
  else if x.imported then false
  else !(TzGlobal.TzSub.ofText x.sub == TzGlobal.TzSub.«importedBarley» &&
    (match line.getObjVal? TaxKernel.K.«imported».name with | .ok (.bool false) => true | _ => false))

def beerBaseNotes (g : CanonGlobal) : List String :=
  let raw := TaxKernel.K.«consumption».arr g.raw
  (consumptionX g).zipIdx.filterMap fun ((s, x), i) =>
    let line := (raw[i]?).getD Lean.Json.null
    if exciseExemptionStatus line != 0 || exciseRemissionClaimed line || s.good != .beer || TzGlobal.TzSub.ofText x.sub == TzGlobal.TzSub.«localBarley100» then none
    else if (dayOfYear? g.year x.date.text).isNone ||
            !(x.date.text.startsWith s!"{g.year}-") then
      some s!"5121 beer line {i + 1}: dated supply in the tax year required (grade C)"
    else if beerBaseBlocked g s x line then
      some s!"5121 beer line {i + 1}: domestic production and barley class not established (grade C)"
    else none

def ownerExciseFamilies (year : String) (fs : List Family) : List Family :=
  fs.map fun f =>
    if (year == "2025" || year == "2026") &&
       f.id == some TzGlobal.FamilyIds.fam5121ExciseDuty then
      { f with run := fun es g rs =>
          let raw := TaxKernel.K.«consumption».arr g.raw
          (consumptionX g).zipIdx.flatMap fun ((s, x), i) =>
            let line := (raw[i]?).getD Lean.Json.null
            if exciseExemptionStatus line != 0 || exciseRemissionClaimed line || beerBaseBlocked g s x line then []
            else
              let one := { g with consumption := [s] }
              let one := { one with raw := g.raw.setObjVal! TaxKernel.K.«consumption».name (Lean.Json.arr #[line]) }
              -- L057 (reviewer D16): a line of the declared class localBarley100 is priced by localBarleyFamily, not here
              -- (typed: the line's sub read into TzSub; every charge this family makes for the line carries the line's
              -- sub as its event, so this is the former drop of the charges whose event text was "localBarley100")
              if TzGlobal.TzSub.ofText x.sub == TzGlobal.TzSub.«localBarley100» then [] else f.run es one rs }
    else f

def ownerVatFamilies (m : GlobalModel) : List Family :=
  m.families.map fun f =>
    if (m.year == 2025 || m.year == 2026) && (f.id == some TzGlobal.FamilyIds.fam5111ValueAddedTax) then
      { f with run := fun es g rs =>
          if educationVatActive g || insuranceBroadAmbiguous g || exemptCompanyVat26Active g || oilVatActive g then [] else f.run es g rs }
    else f

/-! Mainland resident private investment shares, 2025 and 2026.
ITA Cap.332 R.E.2023 s.9(2)(b): "net gains from the realisation of investment
assets"; First Schedule para.1(2) limits the special portion to domestic
share/security gains less their losses. Para.1(3) reserves the greater of
other income or Tshs.3,240,000/= for the ordinary scale, then says "the balance
of the total income shall be taxed at the rate of ten percent".
Section 115(10): "An instalment payer shall be entitled to a tax credit".
Only an actual reported disposal taxPaid is credited; no instalment is inferred.
The typed unlistedShares category is distinct from s.3(d)'s DSE-listed shares.
This path requires a resident individual, Mainland, a domestic private-share
investment, dated acquisition/sale, identified owner and documented nonnegative
gain. Explicit dealer/business/reorganisation cases, losses and unresolved
ordinary-income classifications remain uncomputed with a note. Household
capitalGains retains its existing category; typed gains belong to their owner.
FA2024 s.46, FA2025 s.60 and FA2026 s.27 do not amend paragraph1's rates.
Held official The_Income_Tax_Act.pdf, Cap.332 R.E.2023, TRA
https://www.tra.go.tz/resource-center/8, SHA256
a128d3293c3d9c5c019a36d1b3a0d2d1c30d4c79b524eeee6818af5ee3560516.
-/
def privateShareLines (g : CanonGlobal) : List Lean.Json :=
  (TaxKernel.K.«disposals».arr g.raw).toList.filter (fun j => TaxKernel.K.«kind».str j == "unlistedShares")

def privateShareLineReady (g : CanonGlobal) (j : Lean.Json) : Bool :=
  let owner := TaxKernel.K.«person».int j (-1)
  let cost := TaxKernel.K.«cost».int j (-1)
  let proceeds := TaxKernel.K.«proceeds».int j (-1)
  let costs := TaxKernel.K.«costs».int j 0
  0 <= owner && owner < Int.ofNat g.household.adults.length
  -- a typed unlistedShares disposal of a resident's household line is a domestic private shareholding unless the
  -- line says otherwise (sourceCountry another State, foreign true): ITA s. 9(2)(b), First Schedule para. 1(2)-(3)
  && (TaxKernel.K.«sourceCountry».str j == "TZ" || TaxKernel.K.«sourceCountry».str j == "")
  && !TaxKernel.K.«listed».bool j false && !TaxKernel.K.«business».bool j false
  && !TaxKernel.K.«dealer».bool j false && !TaxKernel.K.«reorganisation».bool j false
  && !TaxKernel.K.«reorganization».bool j false && !TaxKernel.K.«foreign».bool j false
  && 0 <= cost && 0 <= costs && cost + costs <= proceeds
  && 0 <= TaxKernel.K.«taxPaid».int j 0 && TaxKernel.K.«withheld».int j 0 == 0
  -- dates, when stated, must be coherent and the sale in the year of the line; undated records are the year's
  && (TaxKernel.K.«acquired».str j == "" || (isoYmd? (TaxKernel.K.«acquired».str j)).isSome)
  && (TaxKernel.K.«acquired».str j == "" || TaxKernel.K.«date».str j == "" || TaxKernel.K.«acquired».str j <= TaxKernel.K.«date».str j)
  && (TaxKernel.K.«date».str j == "" || (match isoYmd? (TaxKernel.K.«date».str j) with
      | some (y, _, _) => y == g.year
      | none => false))

def privateShareReady (g : CanonGlobal) : Bool :=
  let lines := privateShareLines g
  g.entity == .household && (g.year == 2025 || g.year == 2026) && !lines.isEmpty
  && TaxKernel.K.«region».str g.raw != "zanzibar" && TaxKernel.K.«region».str g.household.raw != "zanzibar"
  && TaxKernel.K.«taxResident».bool g.raw true && TaxKernel.K.«taxResident».bool g.household.raw true
  && lines.all (privateShareLineReady g)
  && g.incomes.all (fun x => x.kind == .interest || x.kind == .dividend || x.kind == .rent)
  && (TzGlobal.ResidentInterest.items g).all (fun (x, j, _) =>
      TzGlobal.ResidentInterest.supported g x && TzGlobal.ResidentInterest.scope x j != 0)

def privateShareFamily : Family :=
  { name := "1100 Domestic private-share investment gains", covers := [.pit],
    run := fun _ g _ =>
      if !privateShareReady g then [] else
      g.household.adults.zipIdx.flatMap fun (_, i) =>
        let lines := (privateShareLines g).filter (fun j => TaxKernel.K.«person».int j (-1) == Int.ofNat i)
        let gain := isum (lines.map (fun j => TaxKernel.K.«proceeds».int j 0 - TaxKernel.K.«cost».int j 0 - TaxKernel.K.«costs».int j 0))
        let paid := isum (lines.map (fun j => TaxKernel.K.«taxPaid».int j 0))
        let interest := isum ((TzGlobal.ResidentInterest.items g).filterMap fun (x, j, _) =>
          if x.person == i && TzGlobal.ResidentInterest.scope x j == 1 then some (pos x.amount) else none)
        let ordinary := TzGlobal.ResidentInterest.ordinaryBase g i + interest
        let other := TzTax.gainSplit g.household i (TzTax.taxableCapitalGains g.household)
        let special := TzTax.gainSplit g.household i
          (min (TzTax.taxableCapitalGains g.household) (pos (TaxKernel.K.«tzShareSecurityNetGains».int g.household.raw 0)))
        let gross := TzTax.taxWithGains ordinary (other + gain) (special + gain)
          - TzTax.taxWithGains ordinary other special
        let event := s!"private shares adult {i + 1}"
        if lines.isEmpty then [] else
        (if paid > 0 then [flatCharge .pit "Share-disposal instalment paid" paid
          (event := event) (base := gain) (statute := "ITA Cap.332 s.115(1),(10): actual instalment credited")] else []) ++
        [{ (flatCharge .pit "Domestic private-share gain assessment" (gross - paid)
          (event := event) (base := gain)
          (statute := "ITA Cap.332 ss.3,9(2)(b),115(10); First Schedule para.1(1)-(3): ordinary reserve and ten-percent balance"))
          with gross := gross, credit := paid }] }

def privateShareNotes (g : CanonGlobal) : List String :=
  if !(privateShareLines g).isEmpty && !privateShareReady g then
    ["1100 private-share disposal: residence, source, owner, dates, gain basis, ordinary income or tax-payment classification not established"]
  else []

def withOwner (m : GlobalModel) : GlobalModel :=
  { m with
    families := ownerExciseFamilies (toString m.year) (ownerStampFamilies (toString m.year) (ownerSdlFamilies (toString m.year) (ownerVatFamilies m))) ++ [vehicleLevyFamily m, motorcycleRegistrationFamily m, localBarleyFamily (toString m.year), margarineExciseFamily (toString m.year), ordinaryCashVat26, exemptCashVat26, exemptBankVat25, exemptCompanyVat26, oilVat, educationVat, propertyInsuranceVat, privateShareFamily],
    unsupported := fun args g =>
      privateShareNotes g ++
      (if oilVatActive g || educationVatReady g then
        (ordinaryCashNotes26 m args g).filter (fun n =>
          !(n.startsWith "5111 grade C: qualified Mainland2025" ||
            n.startsWith "VAT Act Cap. 148 Schedule (exemptions) not read" ||
            n.startsWith "VAT Act Cap. 148 s. 5 (6)"))
       else ordinaryCashNotes26 m args g) ++
      (if oilVatActive g && !oilVatReady g then
        ["5111 edible-oil supply: local manufacturer or other exemption facts not established (grade C)"] else []) ++
      (if !(unresolvedLandStampEvents g).isEmpty then
        ["4400 land conveyance: agricultural class, instrument, exemption or value facts not established (grade C)"] else []) ++
      (if !(unresolvedShareStampEvents g).isEmpty then
        ["4400 unlisted-share transfer: Board-approved value or instrument facts not established (grade C)"] else []) ++
      (if educationVatAmbiguous g then
        ["5111 education supply: tuition or listed institution kind not established (grade C)"] else []) ++
      (if insuranceBroadAmbiguous g && !propertyInsuranceVatReady g then
        ["5111 nonlife property insurance: stated class, date or domestic liability facts not supported (grade C)"] else []) ++
      (if exemptCompanyVat26Active g && !exemptCompanyVat26Ready g then
        ["5111 2026 named exempt company supplies: mixed or incomplete exemption facts (grade C)"] else []) ++
      (if m.year == 2025 || m.year == 2026 then
        vehicleTaxUnknown "HIV Response Levy on first registration" (levyTaxes (toString m.year)) g ++ unhandledVehicleKinds (toString m.year) g ++
        motorcycleRegistrationNotes (toString m.year) g ++ localBarleyNotes g ++ beerBaseNotes g ++ margarineExciseNotes g ++ exciseExemptionNotes g ++ exciseRemissionNotes g ++ sdlUnclassifiedExemptionNotes g
       else []) }

def dated (d : DatedModel) : DatedModel :=
  { d with base := TzGlobal.ResidentInterest.wrap (withOwner d.base), years := d.years.map (fun m => TzGlobal.ResidentInterest.wrap (withOwner m)) }

section L057D16
open TaxKernel TaxKernel.Global

/-- L057 (reviewer D16 2026-12-12): household lines of 2025 (both halves) and 2026 buying beer of each declared barley class
and unstated, local spirits and wine, and holding interest records. -/
private def d16Probe : List CanonGlobal :=
  (["\"year\":2025,\"date\":\"2025-03-15\"", "\"year\":2025,\"date\":\"2025-09-15\"", "\"year\":2026,\"date\":\"2026-03-15\"", "\"year\":2026,\"date\":\"2026-09-15\""].flatMap fun y =>
    ["localBarley100", "importedBarley", ""].map fun sb =>
      s!"\{\"schema\":\"global/2.0\",\"entity\":\"household\",{y},\"id\":\"p\",\"household\":\{\"id\":\"h\",\"adults\":[\{\"age\":40,\"wages\":6000000}],\"children\":[]},\"incomes\":[\{\"kind\":\"interest\",\"amount\":100000}],\"consumption\":[\{\"good\":\"beer\",\"amount\":50000,\"quantity\":10000,\"abvBp\":500,\"sub\":\"{sb}\",\"imported\":false,\"domestic\":true},\{\"good\":\"spirits\",\"amount\":50000,\"quantity\":1000,\"abvBp\":4000,\"sub\":\"localVodka\"},\{\"good\":\"wine\",\"amount\":50000,\"quantity\":1000,\"abvBp\":1200}]}")
  |>.filterMap fun l =>
    match (Lean.Json.parse l).bind parseGlobal with
    | .ok g => some g
    | .error _ => none

private def d16Models : List GlobalModel :=
  let inner := TzGlobal.HouseholdConcepts.dated TzGlobal.MF.dated
  [TzGlobal.model, TzGlobal.Y2026.model, TzGlobal.MF.dated.base] ++ TzGlobal.MF.dated.years ++ [inner.base] ++ inner.years ++
    [withOwner inner.base] ++ inner.years.map withOwner

-- provenance: property (L057 reviewer D16: on the base, 2026, MF, pre-Owner and pre-ResidentInterest models the typed family ids select exactly the families the former name tests did (5121 excise; 1100 final withholding on residents' interest), and each occurs)
#guard d16Models.all fun m =>
  (m.families.all fun f => (f.id == some TzGlobal.FamilyIds.fam5121ExciseDuty) == (f.name == "5121 excise duty (Cap. 147 Fourth Schedule, FA 2025)") &&
    (f.id == some TzGlobal.FamilyIds.fam1100FinalWhtInterestResidents) == (f.name == "1100 " ++ TzGlobal.ResidentInterest.oldTax)) &&
  m.families.any (·.id == some TzGlobal.FamilyIds.fam5121ExciseDuty) && m.families.any (·.id == some TzGlobal.FamilyIds.fam1100FinalWhtInterestResidents)

-- provenance: property (L057 reviewer D16: ownerExciseFamilies now skips a localBarley100 line instead of dropping the charges whose event text is "localBarley100": on d16Probe, for every line run alone through the 5121 family of the pre-Owner models, every charge's event is "localBarley100" exactly when the line's sub reads as the declared class, so both forms select the same charges; such lines occur and are charged)
#guard d16Probe.length == 12 && ([TzGlobal.MF.dated.base] ++ TzGlobal.MF.dated.years ++ (let inner := TzGlobal.HouseholdConcepts.dated TzGlobal.MF.dated; [inner.base] ++ inner.years)).all fun m =>
  (m.families.filter (·.id == some TzGlobal.FamilyIds.fam5121ExciseDuty)).all fun f => d16Probe.all fun g =>
    let raw := TaxKernel.K.«consumption».arr g.raw
    (consumptionX g).zipIdx.all fun ((s, x), i) =>
      let line := (raw[i]?).getD Lean.Json.null
      let one := { g with consumption := [s] }
      let one := { one with raw := g.raw.setObjVal! TaxKernel.K.«consumption».name (Lean.Json.arr #[line]) }
      (f.run [] one []).all fun c => (c.event == "localBarley100") == (TzGlobal.TzSub.ofText x.sub == TzGlobal.TzSub.«localBarley100»)
#guard (d16Probe.filter fun g => g.year == 2025 && (consumptionX g).any fun (_, x) => TzGlobal.TzSub.ofText x.sub == TzGlobal.TzSub.«localBarley100»).any fun g =>
  (TzGlobal.MF.dated.base.families.filter (·.id == some TzGlobal.FamilyIds.fam5121ExciseDuty)).any fun f => (f.run [] g []).any (·.event == "localBarley100")

end L057D16

end TzGlobal.Owner
