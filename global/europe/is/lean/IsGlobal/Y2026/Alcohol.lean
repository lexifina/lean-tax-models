import IsGlobal.Consumption
import TaxKernel.Global2

/-! ActualSkatturinn January2026customs notice read, section1 and commencement:
VX156.45ISK/clofalcoholabove2.25%,VY142.50above2.25%,VZ192.85above0%;
law99/2025article2, appliesunclearedgoods1January2026. Alcoholclass/certified
exemptions retained from Regulation505/1998 represented2025facts, qualification
untiloperativeclassification/exemption text re-read. No2025family edit. -/
namespace IsGlobal.Y2026.AlcoholRead
open TaxKernel TaxKernel.Global

def chargeOf (s : Spend) (x : SpendX) : List Charge :=
  if s.good != .beer && s.good != .wine && s.good != .spirits then [] else
  if s.quantity <= 0 then [] else
  let exempt := s.abvBp <= 225 || IsGlobal.Consumption.alcoholExempt25 x
  let fermented := x.sub == "unfortifiedGrape" || x.sub == "unfortified"
  let otherWine := x.sub == "fortified" || x.sub == "distilledWine"
  if s.good == .wine && !exempt && !fermented && !otherWine then [] else
  let reducedWine := s.good == .wine && fermented && s.abvBp <= 1500
  let rate := if s.good == .beer then 15645 else if reducedWine then 14250 else 19285
  let strength := if s.good == .beer || reducedWine then max 0 (s.abvBp - 225) else s.abvBp
  let due := if exempt then 0 else divR .down (s.quantity * strength * rate) 10000000
  [charge .excise "Áfengisgjald" s.amount id (fun _ => due) (bearer := .consumer)
    (statute := "ActualSkatturinn Jan2026 notice section1, law99/2025article2: VX156.45/VY142.50/VZ192.85ISK/cl; thresholds2.25/2.25/0%; appliesunclearedgoods1Jan2026. ActualcurrentIsland.is Regulation505/1998 arts1-4/8/11-12/15 read: beerHS2203/2206, fermentedundistilledwine<=15%, otheralcoholfullstrength; importclearance/domesticrelease, certifiedexemptions, dutyincludedVATbase. Oldregulationnominalamounts supersededby2026authoritynotice. Moneyfloor/representativeHSclass andlateramendmentsqualified")]

def charges (g : CanonGlobal) : List Charge := (consumptionX g).flatMap fun (s,x) => chargeOf s x

end IsGlobal.Y2026.AlcoholRead
