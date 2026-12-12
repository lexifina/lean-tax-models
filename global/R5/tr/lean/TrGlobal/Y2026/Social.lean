import TrGlobal.Social
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! # Türkiye 2026: employer social security premiums (2200)

5510 s. 81 (1) (a) as amended by Kanun 7566 md. 23 (RG 19.12.2025, in force at the start of January 2026): MYÖ premium
21 %, employer share 12 % ("“%11’i” ibaresi “%12’si”"); GSS 12,5 % with the employer's 7,5 % not amended by 7566 (other
acts not checked). Ceiling 5510 s. 82 (1) as amended by 7566 md. 24: 9 x the 2026 minimum wage 33 030 TL = 297 270 TL a
month. The ordinary company/household branches use `sgkFullYear` for 360 insured days. Law 5510 provisional art. 108
retains five points of Treasury support through 31 December 2026 for confirmed eligible manufacturing months. -/

namespace TrGlobal.Y2026
open TaxKernel TaxKernel.Global R5Common

def annualCeiling26 : Int := 12 * (3303000 * 18 / 2) / 100
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard annualCeiling26 = 3567240

def treasurySupport26 (g : CanonGlobal) : Int × Int :=
  let (rate, key) := match (g.raw.getObjValAs? Bool "sgkManufacturingSector").toOption with
    | some true => (500, "sgkManufacturingTreasuryEligibleMonths2026")
    | some false => (200, "sgkNonmanufacturingTreasuryEligibleMonths2026")
    | none => (0, "")
  let months := (g.raw.getObjValAs? Int key).toOption.getD 0
  if g.year != 2026 || g.entity != .household || !(TaxKernel.K.«sgkFullYear».bool g.raw) ||
      rate == 0 || months < 1 || months > 12 || TrGlobal.sgdpEligible g.household 0 then (0, 0)
  else match g.household.adults with
    | [adult] => if 396360 ≤ adult.wages && adult.wages ≤ annualCeiling26 then (rate, months) else (0, 0)
    | _ => (0, 0)

def treasuryNotes26 (g : CanonGlobal) (notes : List String) : List String :=
  if (treasurySupport26 g).2 == 0 then notes else
    (notes.filter fun note => !note.startsWith "SGK employer: Treasury incentives,") ++
      ["SGK employer: Treasury support uses declared eligible months, sector and constant assessed earnings (Law 5510 art. 81(ı), provisional art. 108). Eligibility and other incentives are not assessed. Treasury-funded amounts are not deductible; income or corporation tax costs are not recalculated here."]

def sgkPart26 (name statute : String) (bp : Int) (g : CanonGlobal) (gapOnly : Bool := false)
    (treasuryMonths : Int := 0) (treasuryBp : Int := 0) : List Charge :=
  let full := (g.raw.getObjValAs? Bool "sgkFullYear").toOption.getD false
  let amountBase := fun (w n : Int) =>
    if gapOnly then (if full then pos (396360 * n - w) else 0) else
    min (annualCeiling26 * n) (if full then max (396360 * n) (pos w) else pos w)
  if g.entity == .company then
    let n := pos g.company.employees
    if n == 0 || (g.company.payroll <= 0 && !full) then [] else
    [charge .sscEmployer name g.company.payroll (fun w => amountBase w n)
      (fun b => divR .down (bp * b) BP) (level := .social) (bearer := .entity) (statute := statute)]
  else (g.household.adults.zipIdx.filter fun (a, k) =>
      (a.wages > 0 || full) && !TrGlobal.sgdpEligible g.household k).map fun (a, k) =>
    charge .sscEmployer name a.wages (fun w => amountBase w 1)
      (fun b => divR .down (bp * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer)
      (credit := divR .down (treasuryBp * amountBase a.wages 1 * treasuryMonths) (12 * BP)) (statute := statute)

def social26 : Family :=
  { TrGlobal.social with
    run := fun _ g _ =>
      let (reliefRate, months) := treasurySupport26 g
      let statute := "5510art81(a),7566art23/38(c), read:12% employer fromJan2026; art82/7566art24/38(b):9times minimum; wageCommission2025/1 daily1101TL all2026"
      let statute := if reliefRate == 500 then
        statute ++ "; art. 81(ı), provisional art. 108: five points for confirmed eligible manufacturing months"
        else if reliefRate == 200 then
          statute ++ "; art. 81(ı), Law 7566 arts. 23 and 38(c): two points for confirmed eligible nonmanufacturing months"
        else statute
      sgkPart26 "MYÖ primi (işveren)" statute 1200 g (treasuryMonths := months) (treasuryBp := reliefRate)
      ++ sgkPart26 "GSS primi (işveren)" "5510art81(f)/82, officialconsolidated2026 text read:7.5% employer, assessed contribution base" 750 g
      ++ sgkPart26 "Kısa vadeli sigorta kolları (işveren)" "5510art81(c)/82, officialconsolidated2026 text read:employer2.25%; special adjustments and incentives uncomputed" 225 g
      ++ sgkPart26 "İşsizlik sigortası (işveren)" "4447art49, officialconsolidated2026 text read:2% employer on5510art80/82 contribution base; 2026 change affects State share" 200 g
      ++ sgkPart26 "SGK lower-base employee-share adjustment" "5510art82 paragraphs2/3 and4447art49, read:employer pays all premiums on shortfall below statutory lower base, including employee9+5+1=15%; sgkFullYear declares360insured days; all2026 dailyminimum1101TL" 1500 g true }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (social26.run [] { id := "company-check", entity := .company, household := { id := "company-check" }, company := { payroll := 1000000, employees := 10 } } []).map (·.due) == [120000, 75000, 22500, 20000, 0]

def socialFamilies26 : List Family := [social26]

end TrGlobal.Y2026
