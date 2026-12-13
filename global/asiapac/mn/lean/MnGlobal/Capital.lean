import MnGlobal.Pit
import TaxKernel.Global2.Records
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Mongolia 2025 & 2026: personal income tax on capital income, disposals and lottery winnings (1100)

Grade A. Official sources:
* Хувь хүний орлогын албан татварын тухай хууль (Law on Personal Income Tax, 2019-03-22,
  https://legalinfo.mn/mn/detail?lawId=14410), read in `mongolia-law.git` commit
  `fde23fa3066192315c2731e3d7d18e811278688c` (`law/2019/14410/zuil-6.md`, `10.md`, `11.md`, `12.md`,
  `16.md`, `17.md`, `18.md`, `19.md`, `21.md`, `22.md`, `23.md`, `24.md`, current consolidation to
  2026-10-28) and archived official snapshots `wb_14410_20250625081427.html` (SHA-256
  `7e1a7c25a13ae98efedd632f6d74221a5dc616bfb191d7e3c2bd36918fdccf80`) and
  `wb_14410_20260315021737.html` (SHA-256
  `ff11fb9d3163ead0a5ceca7aeb81e6de6448164f6b19befa72cc7be1cc20a905`).
* Аж ахуйн нэгжийн орлогын албан татварын тухай хууль (Corporate Income Tax Law, 2019-03-22,
  https://legalinfo.mn/mn/detail?lawId=14407), art. 23 (incorporated by PIT Law art. 24.3), read in
  `mongolia-law.git` commit `fde23fa3066192315c2731e3d7d18e811278688c` (`law/2019/14407/zuil-23.md`) and
  archived official snapshot 2026-05-18 (SHA-256 `961c73e31e84c975ef603da765beb115bd18a17409a490cf9e09aae427714094`).

All provisions below apply identically in 2025 and 2026 (the 2026-06-26 amendments to arts. 21.1 and
22.1.11 apply from 2027-01-01 only):
* **art. 6.1**: worldwide taxation of Mongolian resident individuals ("Монгол Улсад болон Монгол Улсаас
  эх үүсвэртэй, түүнчлэн гадаад улсад олсон орлогод албан татвар ногдоно").
* **arts. 16.1.1-16.1.4 & 21.2.4**: rent (net of documented costs), royalties ("эрхийн шимтгэлийн орлогыг нийт
  дүнгээр"), dividends ("ногдол ашгийн орлогыг нийт дүнгээр") and interest ("хүүгийн орлогыг нийт дүнгээр"),
  domestic or foreign, at 10 % ("10 хувиар"). Art. 21.5/25.1.7: resident-issued publicly traded share
  dividends use 5 % ("НОГДОЛ АШГИЙН ОРЛОГОД 5 ХУВИАР"), with explicit listed/issuerResident receipt facts.
  The corresponding publicly traded debt/unit interest classification is not modelled.
* **arts. 24.1-24.3 & CIT Law arts. 23.1, 23.3.2, 23.5**: ordinary foreign tax credit for foreign tax paid
  by a resident individual on foreign-source income, capped at Mongolian tax due on that foreign income,
  non-refundable and without carryforward (EOI partner list art. 23.8 and certification arts. 23.6-23.7 flagged).
* **arts. 10.1.1, 17.1.1 & 21.2.1**: sale of immovable property at 2 % of gross proceeds ("нийт дүнгээр", "2 хувиар").
* **arts. 10.1.2, 10.1.3, 17.1.2 & 21.2.4**: sale of land-use rights, intangibles and movable property
  ("газар эзэмших, ашиглах эрх болон бусад биет бус хөрөнгө", "хөдлөх эд хөрөнгө") at 10 % of net gain.
* **arts. 10.1.4, 17.1.3 & 21.2.4**: sale of shares, securities and other financial instruments ("хувьцаа, үнэт цаас
  болон санхүүгийн бусад хэрэгсэл борлуулсны орлого") at 10 % of net gain. Art. 23.17 grants a 90 % credit
  (1 % effective, 2024-2034) only for securities publicly traded on the domestic primary/secondary market
  (domestic vs foreign exchange not distinguished: flagged).
* **arts. 12.1.2, 19.1.2 & 21.2.3** (as amended 2025-05-30): cash and in-kind lottery winnings
  ("эд мөнгөний хонжворт сугалааны хонжворын орлого") at 40 % ("40 хувиар") of gross winnings.
-/

namespace MnGlobal.Capital
open TaxKernel TaxKernel.Global

/-- Charge 10 % PIT on domestic or foreign capital income (arts. 6.1, 16.1, 21.2.4) and, for foreign income,
credit foreign tax paid up to the Mongolian tax on that income (PIT arts. 24.1-24.3, CIT arts. 23.1, 23.3.2, 23.5). -/
def capItem (label flabel stat fstat : String) (i : Income) (k : Nat) (rateBp : Int := 1000) : List Charge :=
  let gross := divR .down (rateBp * pos i.amount) BP
  let c0 := charge .pit (if i.foreign then flabel else label) i.amount pos
    (fun b => divR .down (rateBp * b) BP) (event := s!"income {k + 1}") (level := .central)
    (statute := if i.foreign then fstat else stat)
  let cred := if i.foreign then min (pos i.withheld) gross else 0
  if cred > 0 then
    [c0, flatCharge .pit "ХХОАТ гадаад улсад төлсөн татварын хөнгөлөлт (FTC)" (-cred)
      (event := s!"income {k + 1}") (level := .central) (base := pos i.withheld)
      (statute := "PIT law (2019) arts. 24.1-24.3; CIT law (2019) arts. 23.1, 23.3.2, 23.5 (ordinary FTC capped at MN tax due)")]
  else [c0]

def fam0 : Family :=
  { name := "1100 capital income (final/schedular)", covers := [.pit],
    run := fun _ g _ => if g.entity == .company then [] else
      ((g.incomes.zipIdx.filter fun (i, _) => i.kind == .dividend).flatMap fun (i, k) =>
        -- PIT 21.5/25.1.7: "НЭЭЛТТЭЙ АРИЛЖААЛАГДАХ ... НОГДОЛ АШГИЙН ОРЛОГОД 5 ХУВИАР".
        let raw := (TaxKernel.K.«incomes».arr g.raw).getD k Lean.Json.null
        let qualifies := (g.year == 2025 || g.year == 2026) && MnTax.qualifyingPublicDividend raw
        if qualifies then
          capItem "ХХОАТ нээлттэй арилжаалах хувьцааны ногдол ашиг (5 %)" "ХХОАТ нээлттэй арилжаалах хувьцааны ногдол ашиг (5 %)"
            "PIT law (2019) arts. 16.1.3, 21.5, 25.1.7 (5 %; resident issuer, publicly traded shares)"
            "PIT law (2019) arts. 6.1, 16.1.3, 21.5, 25.1.7 (5 %; resident issuer, publicly traded shares)" i k 500
        else capItem "ХХОАТ ногдол ашиг (10 %)" "ХХОАТ гадаадын ногдол ашиг (10 %)"
          "PIT law (2019) arts. 16.1.3, 21.2.4 (10 %)" "PIT law (2019) arts. 6.1, 16.1.3, 21.2.4 (10 % worldwide)" i k)
      ++ ((g.incomes.zipIdx.filter fun (i, _) => i.kind == .interest).flatMap fun (i, k) =>
        capItem "ХХОАТ хүү (10 %)" "ХХОАТ гадаадын хүү (10 %)"
          "PIT law (2019) arts. 16.1.4, 21.2.4 (10 %)" "PIT law (2019) arts. 6.1, 16.1.4, 21.2.4 (10 % worldwide)" i k)
      ++ ((g.incomes.zipIdx.filter fun (i, _) => i.kind == .rent).flatMap fun (i, k) =>
        capItem "ХХОАТ түрээс (10 %)" "ХХОАТ гадаадын түрээс (10 %)"
          "PIT law (2019) arts. 16.1.1, 21.2.4 (10 %)" "PIT law (2019) arts. 6.1, 16.1.1, 21.2.4 (10 % worldwide)" i k)
      ++ ((g.incomes.zipIdx.filter fun (i, _) => i.kind == .royalty).flatMap fun (i, k) =>
        capItem "ХХОАТ эрхийн шимтгэл (10 %)" "ХХОАТ гадаадын эрхийн шимтгэл (10 %)"
          "PIT law (2019) arts. 16.1.2, 21.2.4 (10 %)" "PIT law (2019) arts. 6.1, 16.1.2, 21.2.4 (10 % worldwide)" i k)
      ++ ((g.incomes.zipIdx.filter fun (i, _) => i.kind == .selfEmployment).flatMap fun (i, k) =>
        capItem "ХХОАТ үйл ажиллагааны орлого (10 %)" "ХХОАТ гадаадын үйл ажиллагааны орлого (10 %)"
          "PIT law (2019) arts. 8.1, 15.1, 21.2.4 (10 % of net business income)" "PIT law (2019) arts. 6.1, 8.1, 15.1, 21.2.4 (10 % worldwide)" i k) }

/-- PIT law (2019) art. 21.2.1: "энэ хуулийн 17.1.1-д заасан орлогын дүнд 2 хувиар" (basis points; in force 2026). -/
def pitRealEstateRateBp : Int := 200

/-- PIT law (2019) art. 21.2.3: "энэ хуулийн 19.1.2-т заасан орлогын дүнд 40 хувиар" (basis points; in force 2026). -/
def pitLotteryRateBp : Int := 4000

def propF : Family :=
  { name := "1100 PIT on immovable property sales", covers := [.pit],
    run := fun _ g _ => if g.entity == .company then [] else (g.disposals.zipIdx.filter fun (d, _) => d.kind.isRealEstate).map fun (d, i) =>
      charge .pit "ХХОАТ үл хөдлөх хөрөнгө борлуулсан (2 %)" d.proceeds pos (fun b => divR .down (pitRealEstateRateBp * b) BP) (event := s!"disposal {i + 1}") (onDisposal := true) (statute := "PIT law (2019) arts. 10.1.1, 17.1.1, 21.2.1 (2 % of gross proceeds)") }

def secF : Family :=
  { name := "1100 PIT on securities and share disposals", covers := [.pit],
    run := fun _ g _ => if g.entity == .company then [] else
      (g.disposals.zipIdx.filter fun (d, _) => d.kind.isShares || d.kind == .bonds).map fun (d, i) =>
        charge .pit "ХХОАТ хувьцаа, үнэт цаас борлуулсан (10 %)" d.gain pos (fun b => divR .down (1000 * b) BP) (event := s!"disposal {i + 1}") (onDisposal := true) (statute := "PIT law (2019) arts. 10.1.4, 17.1.3, 21.2.4 (10 % of net gain)") }

def otherDispF : Family :=
  { name := "1100 PIT on movable property and intangibles disposals", covers := [.pit],
    run := fun _ g _ => if g.entity == .company then [] else
      (g.disposals.zipIdx.filter fun (d, _) => d.kind == .vehicle || d.kind == .business || d.kind == .other).map fun (d, i) =>
        charge .pit "ХХОАТ хөдлөх болон биет бус хөрөнгө борлуулсан (10 %)" d.gain pos (fun b => divR .down (1000 * b) BP) (event := s!"disposal {i + 1}") (onDisposal := true) (statute := "PIT law (2019) arts. 10.1.2, 10.1.3, 17.1.2, 21.2.4 (10 % of net gain)") }

def isPlayerLottery (r : Lean.Json) : Bool :=
  let kindOk := match readKey r TaxKernel.K.«kind».name (readKindVal .gambling) with | .text "lottery" => true | _ => false
  let roleOk := match TaxKernel.K.«role».readText r with | .absent | .text "player" => true | _ => false
  kindOk && roleOk

def lotteryCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  match readRecs g.raw .gambling with
  | .list items => items.zipIdx.filterMap fun (r, idx) =>
      if !isPlayerLottery r then none else
      match TaxKernel.K.«winnings».readNum r with
      | .num w => if w > 0 then some (charge .pit "ХХОАТ хонжворт сугалааны орлого (40 %)" w pos
          (fun b => divR .down (pitLotteryRateBp * b) BP) (event := s!"gambling {idx + 1}") (level := .central)
          (statute := "PIT law (2019) arts. 12.1.2, 19.1.2, 21.2.3 (40 % of gross lottery winnings)")) else none
      | _ => none
  | _ => []

def lotteryFam : Family :=
  { name := "1100 PIT on lottery winnings (40 %)", covers := [.pit],
    run := fun _ g _ => lotteryCharges g }

def families : List Family := [fam0, propF, secF, otherDispF, lotteryFam]

def absent : List Absent :=
  []

def notes : List String := []

def hasAdultPos (g : CanonGlobal) (k : String) : Bool :=
  ((TaxKernel.K.«adults».arr g.household.raw).toList).any fun a => intField a k > 0

def hasAdultFlag (g : CanonGlobal) (k : String) : Bool :=
  ((TaxKernel.K.«adults».arr g.household.raw).toList).any fun a => boolField a k

def hasEmployerHousing (g : CanonGlobal) : Bool := hasAdultPos g "employerHousingValue" 

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if g.entity == .company then [] else
  (if g.disposals.any (fun d => d.kind == .listedShares || d.kind == .bonds) then
    ["PIT law art. 23.17 grants a 90 % credit (1 % effective, 2024-2034) on gains from securities publicly traded on the domestic primary/secondary market; domestic vs foreign exchange not distinguished, ordinary 10 % rate (art. 21.2.4) applied"] else [])
  ++ (if g.disposals.any (fun d => d.kind == .land) then
    ["PIT law arts. 10.1.1 vs 10.1.2: land ownership transfers are taxed at 2 % of gross proceeds (modelled), whereas land possession/use rights are taxed at 10 % of net gain under art. 17.1.2/17.2 (and family or ger-area redevelopment transfers may be exempt under arts. 22.1.6, 22.1.10)"] else [])
  ++ (if g.disposals.any (fun d => d.kind == .deposits || d.kind == .pensionFund) then
    ["disposals of deposits or pension funds (pensions exempt under PIT law art. 22.1.1) are not modelled as taxable asset sales"] else [])
  ++ (if g.incomes.any (fun i => i.foreign && i.withheld > 0 && (i.kind == .dividend || i.kind == .interest || i.kind == .rent || i.kind == .royalty || i.kind == .selfEmployment)) then
    ["foreign tax credit (PIT law arts. 24.1-24.3, CIT law art. 23): ordinary per-item credit capped at MN tax due is applied; EOI-partner jurisdiction list (CIT art. 23.8), tax-office certification (arts. 23.6-23.7), non-creditable penalties/refundable taxes (art. 23.2), and cross-item per-country pooling (art. 23.4) are not checked"] else [])
  ++ (if hasEmployerHousing g then
    ["employer housing (employerHousingValue): modelled as in-kind indirect income under PIT law arts. 11.1.2, 11.3, 18.1, 21.1 (10/15/20 % PIT only, no SI/HI, no art. 23.1 credit); cash housing allowances paid directly to the employee are also subject to social insurance under SIGL art. 19.1.3"] else [])
  ++ (if hasAdultPos g "employerPensionContribution" then
    ["employer pension contribution (employerPensionContribution): modelled as taxable indirect income under PIT law arts. 11.1.7, 11.3, 18.1, 21.1 (10/15/20 % PIT only, no SI/HI, no art. 23.1 credit); art. 11.2.7 exempts only employer-paid voluntary life, health, accident and professional liability insurance premiums"] else [])
  ++ (if hasAdultFlag g "simplifiedRegime" && hasAdultPos g "businessRevenue" then
    ["PIT simplified regime (arts. 15.6, 15.7, 21.3, 22.2, 23.12): 1 % of gross business revenue applied (no revenue cap in 2025-2026; 1 bn MNT cap from 2027-01-01); requires tax-office registration and forfeits PIT exemptions/credits under arts. 22 and 23"] else [])
  ++ (if hasAdultPos g "farmIncome" then
    ["farm income (farmIncome): taxed at ordinary 10 % under PIT law arts. 8.1, 15.1, 21.2.4 (herder exemption art. 22.1.4 repealed 2020-11-13); art. 23.2 50 % relief applies only to resident production of grain, potatoes, vegetables, fruit, fodder crops and tree seedlings (not separated)"] else [])
  ++ (if hasAdultPos g "employeeShareBenefit" then
    ["employee share benefit (employeeShareBenefit): taxed as stacked 10/15/20 % PIT indirect income under PIT law arts. 7.1.1, 11.1.11, 11.3, 18.1, 21.1 (no preferential ESOP/share-scheme regime in Mongolia; cash-settled share bonuses also carry SI/HI under SIGL art. 19.1.3)"] else [])
  ++ (if hasAdultPos g "terminationPayment" then
    ["termination payment (terminationPayment): Labor Law (2021) art. 82.1 statutory redundancy floor (1/2/3/4 months base salary by serviceYears) is exempted under PIT law art. 22.1.1 when serviceYears and wages are given, and any excess is taxed at stacked 10/15/20 % PIT under arts. 7.1.2, 21.1 (no SI/HI under SIGL art. 19.1.1); contractual severance outside Labor Law arts. 65.4.2, 80.1.1-80.1.3 is fully taxable under art. 7.1.2"] else [])
  ++ (if hasAdultPos g "retirementLumpSum" then
    ["retirement lump sum (retirementLumpSum): statutory pensions and statutory one-time retirement allowances paid under Mongolian law (e.g. Social Insurance or Civil Service Law) are exempt under PIT law art. 22.1.1 (0 tax booked); non-statutory private retirement fund lump sums are not exempt under art. 22.1.1"] else [])
  ++ (if ((TaxKernel.K.«children».arr g.household.raw).toList).any (fun c => TaxKernel.K.«childEmployedByParent».bool c && TaxKernel.K.«childEarnings».int c > 0) then
    ["family-member wages deduction (childEmployedByParent, PIT law art. 15.5): child wages up to the annual SI ceiling (95,040,000 MNT) deducted from adult 1 business income assuming compulsory SI contributions are paid on those wages"] else [])
  ++ (if ((TaxKernel.K.«disposals».arr g.raw).toList).any (fun d => TaxKernel.K.«donatedToCharity».bool d) then
    ["asset donated to charity (donatedToCharity, PIT law arts. 10.1, 17.1, 23.8): removed from taxable sales with no general charitable PIT credit; only documented donations for cultural heritage preservation/restoration qualify for a credit under art. 23.8"] else [])
  ++ (if TaxKernel.K.«homeLoanInterest».int g.household.raw > 0 then
    ["mortgage interest (homeLoanInterest, PIT law arts. 23.3, 23.13): Mongolia has no general mortgage interest deduction; art. 23.3 grants a credit only for the interest-rate spread between the Government maximum mortgage rate and the subsidized mortgage rate on a citizen's first home (mutually exclusive with art. 23.4 6m MNT credit), which requires the rate-spread fact not carried on homeLoanInterest"] else [])
  ++ (if TaxKernel.K.«investmentLoanInterest».int g.household.raw > 0 then
    ["investment loan interest (investmentLoanInterest, PIT law art. 16.1): dividends, interest and royalties are taxed gross (arts. 16.1.2-16.1.4) with no interest deduction; documented rental expenses are deductible only against rental income (art. 16.1.1)"] else [])
  ++ (let rawIncs := (TaxKernel.K.«incomes».arr g.raw).toList
      (if rawIncs.any (fun j => TaxKernel.K.«kind».str j == "other" && TaxKernel.K.«amount».int j > 0) then
        ["other income (incomes kind=other, PIT law arts. 6.3, 7.1.5, 12.1.1-12.1.3, 21.1, 21.2.2-21.2.3, 21.4): Mongolia has a schedular PIT with no generic residual rate (art. 12.1.1 sports/artistic prizes 5 %, art. 12.1.2 lottery 40 %, art. 12.1.3 micro-trade patent set by local Khural, art. 7.1.5 awards/bonuses 10/15/20 %); unclassified other income requires category facts (grade C)"] else [])
      ++ (if rawIncs.any (fun j => TaxKernel.K.«kind».str j == "alimony" && TaxKernel.K.«amount».int j > 0) then
        ["alimony (incomes kind=alimony): family maintenance is outside the 6 taxable income heads of PIT law art. 6.3 (0 tax booked)"] else [])
      ++ (if g.incomes.any (fun i => i.kind == .pension && i.foreign && i.amount > 0) then
        ["foreign pension (incomes kind=pension, foreign=true): PIT law art. 22.1.1 exempts pensions paid under Mongolian law; non-statutory or foreign pension taxability depends on statutory/treaty classification (0 booked, grade C)"] else []))
    ++ (if TaxKernel.K.«tuitionPaid».int g.household.raw > 0 then
    ["tuition tax credit (tuitionPaid, PIT law arts. 23.5, 23.6, 23.14, 28.1): 10 % non-refundable credit capped at household PIT due applied; Mongolian citizenship, first bachelor/diploma/TVET degree eligibility, receipt documentation, and interaction with >120m progressive brackets are not checked"] else [])
  ++ (match readRecs g.raw .gambling with
      | .absent => []
      | .bad _ => ["gambling: unreadable record list; PIT law arts. 12.1.2, 19.1.2, 21.2.3 (40 % on lottery winnings) not computed"]
      | .list items =>
          if items.any (fun r => !isPlayerLottery r) then
            ["non-lottery gambling/betting or operator records not taxed: amending law of 2025-05-30 repealed betting/gambling excises (Excise Law arts. 6.4-6.5) and restricted PIT arts. 12.1.2, 19.1.2, 21.2.3 (40 %) to cash/in-kind lottery winnings (эд мөнгөний хонжворт сугалаа)"]
          else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fam0.run [] { id := "t", household := { id := "t" }, incomes := [{ kind := .dividend, amount := 100000 }] } []).map (·.due) == [10000]
#guard (fam0.run [] { id := "t", year := 2025, household := { id := "t" }, incomes := [{ kind := .dividend, amount := 4752000 }], raw := (Lean.Json.parse "{\"incomes\":[{\"listed\":true,\"issuerResident\":true}]}").toOption.getD Lean.Json.null } []).map (·.due) == [237600]
#guard (fam0.run [] { id := "t", year := 2026, household := { id := "t" }, incomes := [{ kind := .dividend, amount := 23760000 }], raw := (Lean.Json.parse "{\"incomes\":[{\"listed\":true,\"issuerResident\":true}]}").toOption.getD Lean.Json.null } []).map (·.due) == [1188000]
#guard (fam0.run [] { id := "t", household := { id := "t" }, incomes := [{ kind := .dividend, amount := 100000, withheld := 5000 }] } []).map (·.due) == [10000]
#guard (fam0.run [] { id := "t", household := { id := "t" }, incomes := [{ kind := .dividend, amount := 100000, foreign := true, withheld := 0 }] } []).map (·.due) == [10000]
#guard (fam0.run [] { id := "t", household := { id := "t" }, incomes := [{ kind := .dividend, amount := 100000, foreign := true, withheld := 5000 }] } []).map (·.due) == [10000, -5000]
#guard (fam0.run [] { id := "t", household := { id := "t" }, incomes := [{ kind := .dividend, amount := 100000, foreign := true, withheld := 25000 }] } []).map (·.due) == [10000, -10000]
#guard (fam0.run [] { id := "t", household := { id := "t" }, incomes := [{ kind := .royalty, amount := 250000 }] } []).map (·.due) == [25000]
#guard (secF.run [] { id := "t", household := { id := "t" }, disposals := [{ kind := .unlistedShares, proceeds := 1500000, cost := 500000, costs := 100000 }] } []).map (·.due) == [90000]
#guard (secF.run [] { id := "t", household := { id := "t" }, disposals := [{ kind := .listedShares, proceeds := 500000, cost := 1000000 }] } []).map (·.due) == [0]
#guard (secF.run [] { id := "t", household := { id := "t" }, disposals := [{ kind := .bonds, proceeds := 1200000, cost := 1000000 }] } []).map (·.due) == [20000]
#guard (otherDispF.run [] { id := "t", household := { id := "t" }, disposals := [{ kind := .other, proceeds := 1500000, cost := 500000, costs := 100000 }] } []).map (·.due) == [90000]
#guard (otherDispF.run [] { id := "t", household := { id := "t" }, disposals := [{ kind := .vehicle, proceeds := 500000, cost := 1000000 }] } []).map (·.due) == [0]
#guard (lotteryCharges { id := "t", household := { id := "t" }, raw := (Lean.Json.parse "{\"gambling\":[{\"kind\":\"lottery\",\"winnings\":1000000}]}").toOption.getD Lean.Json.null }).map (·.due) == [400000]
#guard (lotteryCharges { id := "t", household := { id := "t" }, raw := (Lean.Json.parse "{\"gambling\":[{\"kind\":\"betting\",\"winnings\":1000000}]}").toOption.getD Lean.Json.null }).map (·.due) == []

end MnGlobal.Capital
