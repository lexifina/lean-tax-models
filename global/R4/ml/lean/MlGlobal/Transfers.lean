import R4Common

/-! # ML 2025: Transfers (P3-P7; generated from specs/pkgs/ml.json)

National CGI, DGI consolidation 23 August 2017, carried to both 2025 and 2026; not a verified 2026 tariff. -/

namespace MlGlobal
open TaxKernel TaxKernel.Global

/-- CGI art. 301(2): « Jusqu’à 250.000 », « 250.000 à 1.000.000 », « 1.000.000 à 5.000.000 »,
« Au-delà de 5.000.000 », « Maximum »; « Entre autres personnes 35 % 40 % 45 % 50 % 45 % ». -/
private def unrelatedGiftSchedule : Schedule :=
  Schedule.ofList [(0, 3500), (250000, 4000), (1000000, 4500), (5000000, 5000)]

/-- CGI arts. 261–263: « aux cinq cents francs inférieurs », « au multiple de cinq le plus voisin »,
« Il ne peut être perçu moins de 1.250 FCFA ». The minimum is per chargeable act, not per household. -/
private def unrelatedGiftDuty (roundedBase : Int) : Int :=
  let ticks := min (unrelatedGiftSchedule.ticks roundedBase) (roundedBase * 4500)
  max 1250 (5 * divR .halfUp ticks (5 * BP))

private def ordinaryField (facts : Lean.Json) (key : String) (expected : Lean.Json) : Bool :=
  match facts.getObjVal? key with | .error _ => true | .ok actual => actual == expected

/-- CGI arts. 254, 301(2), 304–309, 323. A bare amount-only unrelated gift denotes a completed domestic
private cash gift of full ownership. Each event is a separate instrument; `prior` concerns the same donor.
The recipient's living/represented child count may be given as `recipientChildren` on the transfer. -/
private def giftScope (g : CanonGlobal) (transfer : Transfer) (index : Nat) : Except String Unit := do
  let records := arrField g.raw "transfers"
  let facts : Lean.Json := records[index]?.getD Lean.Json.null
  if g.entity != .household || transfer.kind != .gift || transfer.relation != .unrelated ||
      (facts != Lean.Json.null && strField facts "relation" != "unrelated") then
    throw "ordinary private gift between unrelated natural persons required; other relationship or succession not assessed"
  if !(g.household.adults[transfer.person]?.any fun adult => adult.age >= 18) || transfer.recipientAge < 18 then
    throw "recipient not identified as an adult in the household"
  let children := match facts.getObjVal? "recipientChildren" with
    | .error _ => some g.household.children.length
    | .ok value => value.getNat?.toOption
  if !(children.any fun count => count < 3) then throw "art. 305 recipient child relief requires separate assessment"
  if !transfer.prior.isEmpty || !ordinaryField facts "prior" (.arr #[]) then
    throw "art. 307 prior gifts from the same donor require their registration and relief history"
  if let .ok donor := facts.getObjVal? "donorId" then
    if donor != Lean.Json.null && (records.toList.take index).any (fun previous =>
        strField previous "kind" == "gift" && natField previous "person" == transfer.person &&
        (previous.getObjVal? "donorId").toOption == some donor) then
      throw "art. 307 another gift from the same identified donor requires its registration history"
  if transfer.statutoryValue <= 0 || transfer.value <= 0 || transfer.homeValue != 0 || transfer.businessValue != 0 ||
      !ordinaryField facts "assetKind" (.str "cash") then throw "positive net cash share required; other valuation not assessed"
  if !(["domestic", "documented", "completed", "fullOwnership"].all fun key => ordinaryField facts key (.bool true)) ||
      !(["foreign", "agentOnly", "renunciation", "specialRelief", "marriageContract", "donationPartage"].all fun key => ordinaryField facts key (.bool false)) ||
      !ordinaryField facts "giftForm" (.str "ordinary") then
    throw "domestic documented outright gift required; special instrument, other beneficiary or relief not assessed"

def giftFamily : Family :=
  { name := "4300 Droits de mutation sur les donations entre personnes non parentes", covers := [.estate],
    run := fun _ g _ => g.transfers.zipIdx.filterMap fun (transfer, index) =>
      match giftScope g transfer index with
      | .error _ => none
      | .ok _ => some (charge .estate "Droits de mutation sur donation" transfer.statutoryValue
          (toMultiple .down 500) unrelatedGiftDuty (event := s!"gift {index + 1}")
          (statute := "CGI DGI 2017 arts. 254, 261-263, 301(2), 304-309, 323; standing tariff carried forward")) }

def transfersNotes (g : CanonGlobal) : List String :=
  g.transfers.zipIdx.filterMap fun (transfer, index) => match giftScope g transfer index with
    | .ok _ => none
    | .error message => some s!"4300 transfer {index + 1}: {message}"

end MlGlobal
