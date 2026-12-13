import IsGlobal.Sub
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
  let fermented := IsGlobal.IsSub.ofText x.sub == IsGlobal.IsSub.«unfortifiedGrape» || IsGlobal.IsSub.ofText x.sub == IsGlobal.IsSub.«unfortified»
  let otherWine := IsGlobal.IsSub.ofText x.sub == IsGlobal.IsSub.«fortified» || IsGlobal.IsSub.ofText x.sub == IsGlobal.IsSub.«distilledWine»
  if s.good == .wine && !exempt && !fermented && !otherWine then [] else
  let reducedWine := s.good == .wine && fermented && s.abvBp <= 1500
  let rate := if s.good == .beer then 15645 else if reducedWine then 14250 else 19285
  let strength := if s.good == .beer || reducedWine then max 0 (s.abvBp - 225) else s.abvBp
  let due := if exempt then 0 else divR .down (s.quantity * strength * rate) 10000000
  [charge .excise "Áfengisgjald" s.amount id (fun _ => due) (bearer := .consumer)
    (statute := "ActualSkatturinn Jan2026 notice section1, law99/2025article2: VX156.45/VY142.50/VZ192.85ISK/cl; thresholds2.25/2.25/0%; appliesunclearedgoods1Jan2026. ActualcurrentIsland.is Regulation505/1998 arts1-4/8/11-12/15 read: beerHS2203/2206, fermentedundistilledwine<=15%, otheralcoholfullstrength; importclearance/domesticrelease, certifiedexemptions, dutyincludedVATbase. Oldregulationnominalamounts supersededby2026authoritynotice. Moneyfloor/representativeHSclass andlateramendmentsqualified")]

def charges (g : CanonGlobal) : List Charge := (consumptionX g).flatMap fun (s,x) => chargeOf s x

end IsGlobal.Y2026.AlcoholRead

-- B6 statute tests: begin (krónur, 2026 household lines read by parseGlobal; expected values by arithmetic from the anchored rates (IsGlobal/Anchors.lean); not the model's output)
section B6Alcohol
private def b6g (s : String) : TaxKernel.Global.CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match TaxKernel.Global.parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
/- Áfengisgjald 2026 (lög 99/2025 2. gr.): beer 156,45, unfortified wine up to 15 % 142,50, other 192,85 kr a centilitre
   of alcohol, the first 2,25 % free for beer and wine.
   10 l beer at 5 %: 1 000 cl x 2,75 % = 27,5 cl x 156,45 = 4 302,38 -> 4 302
   0,75 l unfortified wine at 12 %: 75 cl x 9,75 % = 7,3125 cl x 142,50 = 1 042,03 -> 1 042
   1 l spirits at 40 %: 40 cl x 192,85 = 7 714; 1 l beer at 2,25 %: 0 -/
-- provenance: statute (lög 99/2025 2. gr. (áfengisgjald), via anchor anchor_IsGlobal_Y2026_AlcoholRead_chargeOf)
#guard (IsGlobal.Y2026.AlcoholRead.charges (b6g "{\"id\":\"i\",\"year\":2026,\"household\":{\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"beer\",\"amount\":10000,\"quantity\":10000,\"abvBp\":500},{\"good\":\"wine\",\"sub\":\"unfortified\",\"amount\":5000,\"quantity\":750,\"abvBp\":1200},{\"good\":\"spirits\",\"amount\":20000,\"quantity\":1000,\"abvBp\":4000},{\"good\":\"beer\",\"amount\":1000,\"quantity\":1000,\"abvBp\":225}]}")).map (·.due) == [4302, 1042, 7714, 0]
end B6Alcohol
-- B6 statute tests: end
