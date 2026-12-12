import UkGlobal.Y2026.PitLine
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# UK 2026-27: VCT income tax relief 5-year disposal withdrawal (ITA 2007 ss. 263(2), 266(1)-(4))

## Official statutory sources (2026-27 tax year, in force from 6 April 2026)
* **ITA 2007 s. 262(3)** (`https://www.legislation.gov.uk/ukpga/2007/3/section/262/2007-04-06`,
  corpus `united-kingdom-law:ukpga/2007/3/section/262.md`, SHA-256 `62f2568e29eb79a97e449e977c3cd76fc367a2c8b47d50528101638de8b12b92`):
  "A is not entitled to claim VCT relief for any tax year on an amount of more than £200,000."
* **ITA 2007 s. 263(2)-(3)** (`https://www.legislation.gov.uk/ukpga/2007/3/section/263/2026-04-06`,
  corpus `united-kingdom-law:ukpga/2007/3/section/263.md`, SHA-256 `df6464ac2327cd38c65e192e84aa19e4f684cd4d8c334d44036b60eee90b9cce`)
  as amended by **Finance Act 2026 (c. 11) s. 15(2), (9)** (`https://www.legislation.gov.uk/ukpga/2026/11/section/15/2026-03-18`,
  corpus `united-kingdom-law:ukpga/2026/11/section/15.md`, SHA-256 `8ce329f45518d935b148af87ff6812a7609d9ec1df787aba5043968d6705e216`):
  "The tax reduction is equal to 20% of the amount in respect of which the claim is made."
  "The amendments made by this section come into force on 6 April 2026."
* **ITA 2007 s. 27(4)-(5)** (`https://www.legislation.gov.uk/ukpga/2007/3/section/27`,
  SHA-256 `24307faacf8e7b7c0fd8bd0a50a7e56ff105c3cac4a7b0705330703824508a2d`):
  VCT relief (Chapter 2 of Part 6) is deducted first at Step 6 of s. 23, limited to the individual's income tax liability.
* **ITA 2007 s. 264A** (`https://www.legislation.gov.uk/ukpga/2007/3/section/264A/2018-03-15`,
  SHA-256 `31f0820b5918a4f97ccdcd71f4f8e236fd7be6652a7ecd0d0259099372bc95a2`):
  linked sales of shares in the same VCT within 6 months reduce the subscribed amount (not below nil).
* **ITA 2007 s. 266(1)-(4)** (`https://www.legislation.gov.uk/ukpga/2007/3/section/266/2007-04-06`,
  corpus `united-kingdom-law:ukpga/2007/3/section/266.md`, SHA-256 `2e23d7245e0834d1efb251613a8b9fb61406da188c265dd9c30f60e71c73e7a4`;
  s. 266(4) not amended by Finance Act 2026 s. 15):
  - s. 266(1): applies (subject to s. 267) if an individual obtains VCT relief in respect of eligible shares in a VCT
    and makes a disposal of those shares within 5 years of their issue to the individual.
  - s. 266(2): non-arm's-length disposal — any VCT relief obtained by reference to the shares disposed of must be withdrawn.
  - s. 266(3): arm's-length disposal — "if the VCT relief obtained by reference to the shares disposed of is greater than A,
    it must be reduced by A, and otherwise, it must be withdrawn" (`min(reliefObtained, A)`).
  - s. 266(4): "A is 30% of the amount or value of the consideration which the individual receives for the shares."
* **ITA 2007 s. 267(1)** (`https://www.legislation.gov.uk/ukpga/2007/3/section/267/2007-04-06`,
  SHA-256 `811c88f164c2bfef5bdd7dad0d58de0feece186bd8b3a7ca6839f3dc8e73c94c`):
  s. 266 does not apply to a disposal to a spouse or civil partner while living together; s. 267(2)-(4) transferee steps
  into transferor's shoes.
* **ITA 2007 s. 268** (`https://www.legislation.gov.uk/ukpga/2007/3/section/268/2007-04-06`,
  SHA-256 `b1afff81aada858de2ced666c88e7942977c3b28ae04701a8f10526069d73b4c`):
  withdrawal of VCT approval (other than under s. 281(3)) is treated as a non-arm's-length disposal immediately before
  withdrawal takes effect.
* **ITA 2007 s. 270(2)** (`https://www.legislation.gov.uk/ukpga/2007/3/section/270/2014-07-17`,
  SHA-256 `9c676dbef53735368dbbd4083b4cd7c384a5db02d18606b09e866d6ce285bd05`):
  "No assessment for the withdrawal or reduction of VCT relief may be made because of any event occurring after the death
  of the individual."

## Provision conditions and modelling status
* Eligible shares & £200,000 annual subscription cap (s. 262(3)): modelled via `vctSubscription` (capped at £200,000).
* Linked sales within 6 months (s. 264A): modelled via `vctSaleProceedsLinked`.
* 20% 2026-27 relief rate capped at adult's income tax liability (ss. 263(2), 27(5)): modelled via `pitLine26` (or explicit `vctReliefObtained`).
* Disposal within 5 years of issue (ss. 266(1)(b), 264(3)): modelled via `vctDisposalWithin5Years`, `vctIssueDate`+`vctDisposalDate`,
  `vctDaysHeld` (< 1826), `vctYearsHeld` (< 5), or implied when `vctSubscription > 0` (same-year subscription).
* Arm's-length vs non-arm's-length bargain (s. 266(2)-(4)): modelled (`vctDisposalArmsLength`, default `true`).
* Spouse / civil partner living-together exemption (s. 267(1)): modelled (`vctDisposalToSpouse`, `vctSpouseLivingTogether`).
* Loss of VCT approval (s. 268, excluding s. 281(3)): modelled (`vctApprovalWithdrawn`, `vctApprovalNeverGiven`).
* Post-death exclusion (s. 270(2)): modelled (`vctDisposalAfterDeath`).
* Partial disposal / tranche tracking (s. 266(5)-(7)): modelled via `vctDisposalCost` / `vctDisposals[]` entries; automatic
  cross-year share-register FIFO matching is not modelled.
* Linked loans (s. 264), relief subsequently found not due (s. 269), 6-year assessment time limit (s. 270(1)), 60-day notice
  (s. 271): not modelled.
* Sub-national level: none (UK-wide central government income tax).

## New optional input keys (on `household.adults[i]`, tax year 2026-27 only)
Flat single-disposal keys:
* `vctDisposalProceeds` (number, GBP): amount or value of consideration received on disposal (trigger key).
* `vctDisposalArmsLength` (bool, default `true`): `false` for non-arm's-length disposal under s. 266(2) (trigger key when `false`).
* `vctDisposalWithin5Years` (bool, optional): explicit 5-year test override.
* `vctYearsHeld` (number, optional): years held; strictly `< 5` is within 5 years.
* `vctDaysHeld` (int, optional): days held; `0 <= d < 1826` is within 5 years.
* `vctIssueDate`, `vctDisposalDate` (ISO `YYYY-MM-DD`, optional): exact check strictly before 5th anniversary.
* `vctDisposalCost` (number, optional): GBP subscription cost of relieved shares disposed of (for partial disposal).
* `vctReliefObtained` (number, optional): explicit GBP VCT relief previously obtained on the disposed shares
  (supports prior-year 30% shares or s. 267(2)-(4) transferee).
* `vctDisposalToSpouse` (bool, default `false`): disposal to spouse/civil partner (trigger key when `true`).
* `vctSpouseLivingTogether` (bool, default `true`): living-together requirement for s. 267(1).
* `vctApprovalWithdrawn` (bool, default `false`): s. 268 withdrawal of VCT approval (trigger key when `true`).
* `vctApprovalNeverGiven` (bool, default `false`): s. 281(3) exclusion from s. 268.
* `vctDisposalAfterDeath` (bool, default `false`): s. 270(2) post-death exclusion.

Multi-disposal array key on `household.adults[i]`:
* `vctDisposals` (array of objects): each entry accepts short keys `proceeds` (`consideration`), `armsLength`,
  `within5Years`, `yearsHeld`, `daysHeld`, `issueDate`, `disposalDate`, `cost`, `reliefObtained`, `toSpouse`,
  `spouseLivingTogether`, `approvalWithdrawn`, `approvalNeverGiven`, `afterDeath` (or the `vct*` equivalents).

When none of the trigger keys is present on an adult, this family emits no charges (`[]`).
-/

namespace UkGlobal.Y2026.Req50Vct266
open TaxKernel TaxKernel.Global Lean

private def hasKey (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok Json.null => false | .ok _ => true | .error _ => false

private def optInt (j : Json) : List String → Option Int
  | [] => none
  | k :: ks => if hasKey j k then some (intField j k) else optInt j ks

private def optBool (j : Json) : List String → Option Bool
  | [] => none
  | k :: ks => if hasKey j k then some (boolField j k) else optBool j ks

private def optStr (j : Json) : List String → Option String
  | [] => none
  | k :: ks => if hasKey j k then some (strField j k) else optStr j ks

private def optNum (j : Json) : List String → Option JsonNumber
  | [] => none
  | k :: ks =>
    match j.getObjVal? k with
    | .ok (.num n) => some n
    | _ => optNum j ks

private def bp (x r : Int) : Int := x * r / 10000

private def parseDate (s : String) : Option (Int × Int × Int) :=
  match s.splitOn "-" with
  | [ys, ms, ds] =>
    match ys.toInt?, ms.toInt?, ds.toInt? with
    | some y, some m, some d =>
      if 1 ≤ m && m ≤ 12 && 1 ≤ d && d ≤ 31 then some (y, m, d) else none
    | _, _, _ => none
  | _ => none

private def dateLt (a b : Int × Int × Int) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.2.2 < b.2.2)))

private def dateLe (a b : Int × Int × Int) : Bool :=
  dateLt a b || a == b

/-- ITA 2007 s. 266(1)(b) & s. 264(3): within 5 years of issue (ending immediately before the 5th anniversary). -/
private def within5YearsByDate (issueStr dispStr : String) : Option Bool :=
  match parseDate issueStr, parseDate dispStr with
  | some (iy, im, id), some d =>
    some (dateLe (iy, im, id) d && dateLt d (iy + 5, im, id))
  | _, _ => none

private def within5Years (d : Json) (hasSameYearSub : Bool) : Bool :=
  match optBool d [TaxKernel.K.«within5Years».name, TaxKernel.K.«vctDisposalWithin5Years».name] with
  | some b => b
  | none =>
    match optStr d [TaxKernel.K.«issueDate».name, TaxKernel.K.«vctIssueDate».name], optStr d [TaxKernel.K.«disposalDate».name, TaxKernel.K.«vctDisposalDate».name] with
    | some is, some ds =>
      match within5YearsByDate is ds with
      | some b => b
      | none => false
    | _, _ =>
      match optInt d [TaxKernel.K.«daysHeld».name, TaxKernel.K.«vctDaysHeld».name] with
      | some days => 0 ≤ days && days < 1826
      | none =>
        match optNum d ["yearsHeld", "vctYearsHeld"] with
        | some n => n.mantissa ≥ 0 && n.mantissa < 5 * ((10 : Int) ^ n.exponent)
        | none => hasSameYearSub

private def hasFlatTrigger (a : Json) : Bool :=
  TaxKernel.K.«vctDisposalProceeds».has a
  || TaxKernel.K.«vctApprovalWithdrawn».bool a
  || (TaxKernel.K.«vctDisposalArmsLength».has a && !TaxKernel.K.«vctDisposalArmsLength».bool a true)
  || TaxKernel.K.«vctDisposalToSpouse».bool a

private def adultDisposals (a : Json) : List Json :=
  let ds := (TaxKernel.K.«vctDisposals».arr a).toList
  if !ds.isEmpty then ds
  else if hasFlatTrigger a then [a]
  else []

/-- Single VCT disposal calculation; returns `(withdrawal, base, nextRemCost, nextRemRelief)`. -/
private def evalOne (d : Json) (hasSameYearSub : Bool) (remCost remRelief : Int) :
    Int × Int × Int × Int :=
  let toSpouse := (optBool d [TaxKernel.K.«toSpouse».name, TaxKernel.K.«vctDisposalToSpouse».name]).getD false
  let livingTogether := (optBool d [TaxKernel.K.«spouseLivingTogether».name, TaxKernel.K.«vctSpouseLivingTogether».name]).getD true
  let afterDeath := (optBool d [TaxKernel.K.«afterDeath».name, TaxKernel.K.«vctDisposalAfterDeath».name]).getD false
  let appWithdrawn := (optBool d [TaxKernel.K.«approvalWithdrawn».name, TaxKernel.K.«vctApprovalWithdrawn».name]).getD false
  let appNeverGiven := (optBool d [TaxKernel.K.«approvalNeverGiven».name, TaxKernel.K.«vctApprovalNeverGiven».name]).getD false
  let hasProc := TaxKernel.K.«proceeds».has d || TaxKernel.K.«consideration».has d || TaxKernel.K.«vctDisposalProceeds».has d
  let explicitArms := optBool d [TaxKernel.K.«armsLength».name, TaxKernel.K.«vctDisposalArmsLength».name]
  let actualDisp := hasProc || explicitArms == some false || toSpouse
  let s268Deemed := appWithdrawn && !appNeverGiven
  let armsLength := if s268Deemed then false else explicitArms.getD true
  let proceeds := pos ((optInt d [TaxKernel.K.«proceeds».name, TaxKernel.K.«consideration».name, TaxKernel.K.«vctDisposalProceeds».name]).getD 0)
  let in5y := within5Years d hasSameYearSub
  let (reliefForDisp, nextCost, nextRelief) :=
    match optInt d [TaxKernel.K.«reliefObtained».name, TaxKernel.K.«vctReliefObtained».name] with
    | some r => (pos r, remCost, remRelief)
    | none =>
      if remCost ≤ 0 || remRelief ≤ 0 then (0, remCost, remRelief)
      else
        let dispCost :=
          match optInt d [TaxKernel.K.«cost».name, TaxKernel.K.«vctDisposalCost».name] with
          | some c => min (pos c) remCost
          | none => remCost
        let rel := if dispCost == remCost then remRelief else remRelief * dispCost / remCost
        let consume := s268Deemed || actualDisp
        if consume then (rel, pos (remCost - dispCost), pos (remRelief - rel))
        else (0, remCost, remRelief)
  let withdrawal :=
    if afterDeath then 0
    else if toSpouse && livingTogether then 0
    else if appWithdrawn && appNeverGiven && !actualDisp then 0
    else if !in5y || reliefForDisp ≤ 0 then 0
    else if !armsLength then reliefForDisp
    else min reliefForDisp (bp proceeds 3000)
  let baseAmt := if proceeds > 0 then proceeds else reliefForDisp
  (withdrawal, baseAmt, nextCost, nextRelief)

private def adultLiability (pj : Json) (i : Nat) : Int :=
  let persons := (TaxKernel.K.«persons».arr (pj.getObjValD TaxKernel.K.«detail».name)).toList
  pos (TaxKernel.K.«liability».int (persons.getD i Json.null))

private def statuteText : String :=
  "ITA 2007 ss. 262-263(2) (20% VCT relief from 6 April 2026, FA 2026 s. 15; £200,000 cap; limited to income tax liability, s. 27(5)), s. 266(1)-(4) (5-year disposal withdrawal: arm's-length min(relief obtained, 30% of consideration); non-arm's-length full relief), s. 267(1) (spouse/civil partner exemption), s. 268 (VCT approval withdrawal), s. 270(2) (post-death exclusion)"

def charges (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  let h := g.household.raw
  let ads := (TaxKernel.K.«adults».arr h).toList
  let active := ads.zipIdx.filter (fun (a, _) => !(adultDisposals a).isEmpty)
  if active.isEmpty then [] else
  let pj := UkGlobal.Y2026.pitLine26 args h
  active.flatMap fun (a, i) =>
    let eligSub := min 200000 (pos (TaxKernel.K.«vctSubscription».int a - TaxKernel.K.«vctSaleProceedsLinked».int a))
    let liab := adultLiability pj i
    -- ITA 2007 s. 263(2) (20% in 2026-27, FA 2026 s. 15) & s. 27(5) (VCT first at Step 6, capped at liability)
    let totalRelief := min liab (bp eligSub 2000)
    let ds := adultDisposals a
    let rec go (xs : List Json) (remC remR accW accB : Int) : Int × Int :=
      match xs with
      | [] => (accW, accB)
      | d :: rest =>
        let (w, b, remC', remR') := evalOne d (eligSub > 0) remC remR
        go rest remC' remR' (accW + w) (accB + b)
    let (totalW, totalB) := go ds eligSub totalRelief 0 0
    [flatCharge .pit "VCT income tax relief withdrawal (ITA 2007 s. 266)" totalW
      (base := totalB) (event := s!"adult {i + 1}") (statute := statuteText)]

def family : Family :=
  { name := "1100 VCT relief withdrawal (ITA 2007 s. 266)", covers := [],
    run := fun args g _ => charges args g }

/-! ## Statutory verification guards (2026-27) -/

private def mkCase (adultExtra : String) (wages : Int := 150000) (vctSub : Int := 100000) : CanonGlobal :=
  let s := "{\"id\":\"u\",\"year\":2026,\"adults\":[{\"age\":45,\"wages\":" ++ toString wages
    ++ ",\"vctSubscription\":" ++ toString vctSub ++ adultExtra ++ "}]}"
  match Json.parse s with
  | .ok j => match parseCanon j with
    | .ok c => { id := "u", year := 2026, household := c, raw := Json.mkObj [("household", j)] }
    | .error _ => default
  | .error _ => default

-- Bare example UK_vct266 (no disposal keys): silent ([])
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (charges [] (mkCase "")).isEmpty
-- 2026-27 £100k subscription -> £20k relief (20%, FA 2026 s. 15); arm's-length disposal within 5y for £60k:
-- s. 266(4) A = 30% * £60,000 = £18,000 < £20,000 -> £18,000 withdrawn
#guard (charges [] (mkCase ",\"vctDisposalProceeds\":60000")).map (·.due) == [18000]
-- Arm's-length disposal for £66,667: A = 30% * £66,667 = £20,000 -> full £20,000 withdrawn
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (charges [] (mkCase ",\"vctDisposalProceeds\":66667")).map (·.due) == [20000]
-- Arm's-length disposal for £80,000 / £100,000: A = £24,000 / £30,000 >= £20,000 -> capped at £20,000 (s. 266(3)(b))
#guard (charges [] (mkCase ",\"vctDisposalProceeds\":80000")).map (·.due) == [20000]
#guard (charges [] (mkCase ",\"vctDisposalProceeds\":100000")).map (·.due) == [20000]
-- Arm's-length disposal for £0: A = £0 -> £0 withdrawn
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (charges [] (mkCase ",\"vctDisposalProceeds\":0")).map (·.due) == [0]
-- Non-arm's-length disposal at £10,000 (s. 266(2)): full £20,000 withdrawn regardless of proceeds
#guard (charges [] (mkCase ",\"vctDisposalProceeds\":10000,\"vctDisposalArmsLength\":false")).map (·.due) == [20000]
-- Non-arm's-length gift with no proceeds key (s. 266(2)): full £20,000 withdrawn
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (charges [] (mkCase ",\"vctDisposalArmsLength\":false")).map (·.due) == [20000]
-- VCT approval withdrawn within 5 years (s. 268): full £20,000 withdrawn; s. 281(3) exclusion -> £0
#guard (charges [] (mkCase ",\"vctApprovalWithdrawn\":true")).map (·.due) == [20000]
#guard (charges [] (mkCase ",\"vctApprovalWithdrawn\":true,\"vctApprovalNeverGiven\":true")).map (·.due) == [0]
-- Spouse / civil partner exemption (s. 267(1)): living together -> £0; separated -> £18,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (charges [] (mkCase ",\"vctDisposalProceeds\":60000,\"vctDisposalToSpouse\":true")).map (·.due) == [0]
#guard (charges [] (mkCase ",\"vctDisposalProceeds\":60000,\"vctDisposalToSpouse\":true,\"vctSpouseLivingTogether\":false")).map (·.due) == [18000]
-- Post-death exclusion (s. 270(2)): £0
#guard (charges [] (mkCase ",\"vctDisposalProceeds\":60000,\"vctDisposalAfterDeath\":true")).map (·.due) == [0]
-- 5-year holding boundary (ss. 266(1)(b), 264(3)): 5 years or 5th anniversary -> £0; 4.99 years or day before -> £18,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (charges [] (mkCase ",\"vctDisposalProceeds\":60000,\"vctYearsHeld\":5")).map (·.due) == [0]
#guard (charges [] (mkCase ",\"vctDisposalProceeds\":60000,\"vctYearsHeld\":4.99")).map (·.due) == [18000]
#guard (charges [] (mkCase ",\"vctDisposalProceeds\":60000,\"vctIssueDate\":\"2026-04-06\",\"vctDisposalDate\":\"2031-04-06\"")).map (·.due) == [0]
#guard (charges [] (mkCase ",\"vctDisposalProceeds\":60000,\"vctIssueDate\":\"2026-04-06\",\"vctDisposalDate\":\"2031-04-05\"")).map (·.due) == [18000]
-- Partial disposal: £50k cost out of £100k sub -> £10k relief; sold at £30k -> £9k; sold at £40k -> capped at £10k
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (charges [] (mkCase ",\"vctDisposalCost\":50000,\"vctDisposalProceeds\":30000")).map (·.due) == [9000]
#guard (charges [] (mkCase ",\"vctDisposalCost\":50000,\"vctDisposalProceeds\":40000")).map (·.due) == [10000]
-- Liability-capped relief (s. 27(5)): wages £50k -> income tax £7,486; VCT sub £100k -> relief obtained £7,486
#guard (charges [] (mkCase ",\"vctDisposalProceeds\":60000" (wages := 50000))).map (·.due) == [7486]
#guard (charges [] (mkCase ",\"vctDisposalProceeds\":20000" (wages := 50000))).map (·.due) == [6000]
-- Linked sale (s. 264A): £100k sub - £30k linked sale = £70k eligible -> £14k relief; sold at £60k -> capped at £14k
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (charges [] (mkCase ",\"vctSaleProceedsLinked\":30000,\"vctDisposalProceeds\":60000")).map (·.due) == [14000]
-- £200,000 subscription cap (s. 262(3)): £250k sub -> £200k eligible -> £40k relief; sold at £150k -> capped at £40k
#guard (charges [] (mkCase ",\"vctDisposalProceeds\":150000" (wages := 150000) (vctSub := 250000))).map (·.due) == [40000]
-- Prior-year shares (`vctSubscription: 0`): no duration -> £0 (not presumed within 5y); `vctYearsHeld: 3` -> £18,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (charges [] (mkCase ",\"vctReliefObtained\":30000,\"vctDisposalProceeds\":60000" (vctSub := 0))).map (·.due) == [0]
#guard (charges [] (mkCase ",\"vctReliefObtained\":30000,\"vctYearsHeld\":3,\"vctDisposalProceeds\":60000" (vctSub := 0))).map (·.due) == [18000]
-- Multi-disposal array (`vctDisposals`): two £50k tranches sold at £30k (£9k) and £40k (capped at £10k) -> £19,000 total
#guard (charges [] (mkCase ",\"vctDisposals\":[{\"cost\":50000,\"proceeds\":30000},{\"cost\":50000,\"proceeds\":40000}]")).map (·.due) == [19000]

end UkGlobal.Y2026.Req50Vct266
