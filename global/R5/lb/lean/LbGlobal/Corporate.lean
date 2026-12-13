import TaxKernel.Global
import R5Common
import TaxKernel.Keys
import TaxKernel.WellFormed

/-!
# Lebanon 2025 & 2026: tax on the profits of industrial, commercial and non-commercial professions (1200)

Decree-Law No 144 of 12/06/1959 (قانون ضريبة الدخل):
* **Art. 32** as replaced by **Budget Law No 324 of 12/02/2024 art. 46** (OG No 7 of 15/02/2024; held
  `law/legiliban_budget324_2024_art46-50.txt`, sha256 `57f2017ac55d...`; no 2025 amendment in Decree 56/2025):
  - "أما أرباح شركات الأموال (الشركات المغفلة- الشركات المحدودة المسؤولية- شركات التوصية بالأسهم بالنسبة للشركاء
    الموصين) فتخضع لضريبة نسبية قدرها 17% (سبعة عشرة بالمئة)": capital companies (SAL, SARL, partnerships limited by
    shares for the limited partners) **17 %** flat.
  - other taxpayers on real profit (individuals, partnerships: flag `personsCompany`): 4 % to LBP 540 m, 7 % to 1,440 m,
    12 % to 3,240 m, 16 % to 6,240 m, 21 % to 13,500 m, 25 % above. Art. 31 personal allowance (Law 324/2024 art. 49:
    LBP 450 m per natural person, one allowance per de facto company) deducted first for `personsCompany`.
  - "يترك من الربح الخاضع لها ما كان دون العشرة الاف ليرة": taxable profit stepped down to whole LBP 10,000.
* **Art. 9** as amended by Law 27 of 19/07/1980 (held MoF consolidated Income Tax Law `world/B06-mena/lb/law/itl.nfkc.txt`):
  "إن أنصبة الأرباح التي تحصل عليها شركات أموال لبنانية نتيجة حيازتها أسهماً وحصصاً في شركات أموال لبنانية أخرى، تنزل في كامل
  قيمتها من وارداتها الخاضعة للضريبة المنصوص عليها في هذا الباب لكنها تبقى خاضعة عند إعادة توزيعها للضريبة المنصوص عليها في
  المادة 72 مكررة جديدة": **100 % deduction** of domestic intercompany dividends received (`dividendsReceived`) for Lebanese
  capital companies (`!personsCompany`), with no minimum stake or holding-period requirement.
* **Art. 16** as amended by Law 10 of 15/11/2022 (`http://legiliban.ul.edu.lb/LawArticles.aspx?LawArticleID=754703&LawID=185603`):
  "اذا وقع عجز في سنة معينة اعتبر هذا العجز من اعباء السنة التالية ونزل من الربح الحقيقي الذي يكون قد حصل خلال السنة المذكورة،
  واذا لم يكف هذا الربح لتغطية العجز بكامله نزل رصيد العجز من ارباح السنة الثانية، واذا بقي منه شيء نزل من ارباح السنة الثالثة":
  **100 % deduction** of eligible carried-forward losses (`lossesForward`, 3-year statutory window; no percentage cap).
* **Art. 45 para. 3 (ثالثاً)** as amended by Law 64 of 20/10/2017 (`http://legiliban.ul.edu.lb/LawArticles.aspx?LawArticleID=1082889&LawID=185603`):
  "ثالثاً: يخضع ربح التحسين الناتج عن تفرغ كلي او جزئي لضريبة الدخل بمعدل 15%" & "كما يعفى ربح التحسين الناتج عن التفرغ
  بقدر ما يستعمل منه في اطفاء الخسائر اللاحقة بالمؤسسة": capital gains on disposal of fixed assets (`g.disposals` on company
  lines) taxed at **15 %** flat, after offsetting any unused current-year operating loss or excess art. 16 carried-forward
  losses of the enterprise. Reinvestment relief (employee housing within 2 years) is not modelled.
* **Foreign capital company branch deemed distribution tax — Art. 72 bis** (held `law/legiliban_itl_art41_72.txt`,
  sha256 `c1268918...`): "اما شركات الاموال الاجنبية العاملة في لبنان فتعتبر ارباحها موزعة بكاملها وتخضع للضريبة المنصوص
  عنها في هذه المادة بعد ان ينزل منها ما يلي: - ضريبة الباب الاول المترتبة على الارباح. - الاحتياطي البالغ 10% المنصوص
  عنه في المادة 133 من قانون النقد والتسليف": when `co.flags` carries `"branch"` or `"foreignBranch"` (and `!personsCompany`),
  after-CIT profit (`pos (base - cit)`) is deemed distributed in full and taxed at **10 %** (bank 10 % statutory reserve
  under Code of Money and Credit art. 133 noted in `unsupported`).
* **Withholding on payments abroad** (arts. 41-43, 70, 72, 72 bis; held `law/legiliban_itl_art41_72.txt`,
  `law/legiliban_budget324_2024_sections.html` arts. 17, 54; `owners/LB/law/mof_decree3692_2016_art41_43.pdf` sha256 `c9425d70...`;
  `owners/LB/law/legiliban_dec646_2024_art42.html` sha256 `92986a8d...`):
  - Services: **8.5 %** (50 % deemed net profit x 17 %, DL 144/1959 arts. 41-42, Law 324/2024 art. 54).
  - Royalties: **8.5 %** (50 % deemed net profit x 17 %; Decree 3692/2016 art. 3(b) "الإتاوات لقاء استعمال براءة اختراع أو
    ملكية فكرية أو صناعية أو تجارية أو لقاء حق نسخ وتوزيع البرامج المعلوماتية أو لقاء الحقوق المماثلة لها" & MoF Decision
    646/2024 arts. 3-4 applying 50 % x 17 % to art. 3(a)-(c) from 01/04/2024 through 2025 & 2026).
  - Dividends: **10 %** (art. 72 bis, Law 64/2017).
  - Interest: **10 %** (arts. 70, 72; bank-deposit & bond interest at 7 % under art. 69 noted).
**Grade A** (dated primary statute & decree texts read).
-/

namespace LbGlobal
open TaxKernel TaxKernel.Global R5Common

def personsCompany (co : Company) : Bool := co.flags.contains "personsCompany"

/-- art. 32 progressive scale (LBP), Budget Law 324/2024 art. 46. -/
def art32Scale : Schedule :=
  Schedule.ofUpper [(540000000, 400), (1440000000, 700), (3240000000, 1200), (6240000000, 1600),
    (13500000000, 2100)] 2500

-- provenance: property (well-formedness of the parameter record)
theorem art32Scale_valid : TaxKernel.Schedule.wf art32Scale = true := by decide

/-- art. 31 allowance for persons (Law 324/2024 art. 49): LBP 450 m, one per de facto company. -/
def art31Allowance : Int := 450000000

def stepDown (x : Int) : Int := divR .down (pos x) 10000 * 10000

/-- Read optional `company.charitableDonations` from raw JSON (DL 144/1959 art. 7(9); Decree 14913/1970 as amended by Decree 1785/1979). -/
def corpCharitable (g : CanonGlobal) : Int :=
  match g.raw.getObjVal? TaxKernel.K.«company».name with
  | .ok co =>
    match co.getObjValAs? Int "charitableDonations" with
    | .ok n => pos n
    | .error _ => 0
  | .error _ => 0

/-- Taxable Title I profit base after art. 9 intercompany dividend deduction (capital companies), art. 16 losses forward,
and art. 7(9) charitable donations to public-benefit institutions capped at 10 % of net profit (Decree 14913/1970, Decree 1785/1979). -/
def taxableBaseWith (co : Company) (donations : Int := 0) : Int :=
  let divEx := if personsCompany co then 0 else pos co.dividendsReceived
  let preDon := pos (co.profit + co.addBacks - co.exemptIncome - divEx - pos co.lossesForward)
  let donDed := min (pos donations) (divR .down (1000 * preDon) BP)
  pos (preDon - donDed)

def taxableBase (co : Company) : Int := taxableBaseWith co 0

def profitsTaxWith (co : Company) (donations : Int := 0) : Int :=
  let base := taxableBaseWith co donations
  if personsCompany co then art32Scale.tax {} (stepDown (base - art31Allowance))
  else divR .down (stepDown base * 1700) 10000

def profitsTax (co : Company) : Int := profitsTaxWith co 0

def isForeignBranch (co : Company) : Bool :=
  !personsCompany co && (co.flags.contains "branch" || co.flags.contains "foreignBranch")

/-- Unused operating/carry-forward loss available to absorb fixed-asset disposal gains under DL 144/1959 art. 45(3). -/
def unusedEnterpriseLoss (co : Company) : Int :=
  let divEx := if personsCompany co then 0 else pos co.dividendsReceived
  let signedPre := co.profit + co.addBacks - co.exemptIncome - divEx - pos co.lossesForward
  pos (-signedPre)

/-- Same-year capital losses on fixed-asset disposals (MoF Decision 517/2018 art. 13, OG 20 of 26/04/2018,
held `legiliban_dec517_2018_art45.html`, sha256 `ff780371...`): offset same-year capital gains first, with any excess
same-year capital loss offsetting Title I operating profit (`الربح الإيرادي`). -/
def sameYearCapLoss (g : CanonGlobal) : Int :=
  isum (g.disposals.map fun d => pos (-d.gain))

def sameYearCapGain (g : CanonGlobal) : Int :=
  isum (g.disposals.map fun d => pos d.gain)

def excessCapLossForOp (g : CanonGlobal) : Int :=
  if g.entity != .company then 0 else pos (sameYearCapLoss g - sameYearCapGain g)

/-- Art. 45 para. 3 (Law 64/2017) & MoF Decision 517/2018 arts. 13-14: 15 % capital gains tax on company disposals of
fixed assets, after absorbing same-year capital losses (art. 13) and unused enterprise operating/carry-forward losses (art. 14). -/
def corpDisposalCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company then [] else
  let lossPool := unusedEnterpriseLoss g.company + sameYearCapLoss g
  let (_, revCharges) := g.disposals.zipIdx.foldl (fun (acc : Int × List Charge) (pair : Disposal × Nat) =>
    let (remLoss, cs) := acc
    let (d, i) := pair
    let gain := pos d.gain
    if gain == 0 then (remLoss, cs) else
    let usedLoss := min remLoss gain
    let taxableGain := pos (gain - usedLoss)
    let remLoss' := pos (remLoss - usedLoss)
    if taxableGain == 0 then (remLoss', cs) else
    let ch := charge .cit "ضريبة أرباح التحسين (المادة 45)" gain (fun _ => taxableGain) (fun b => divR .down (1500 * b) BP)
      (event := s!"disposal {i + 1}") (onDisposal := true)
      (statute := "DL 144/1959 art. 45(3) (Law 64/2017) & MoF Decision 517/2018 arts. 13-14 (15 % CGT on fixed assets, net of same-year capital losses & enterprise losses)")
    (remLoss', ch :: cs)) (lossPool, [])
  revCharges.reverse

/-- Art. 72 bis: deemed 10 % distribution tax on after-CIT profits of foreign capital company branches operating in Lebanon. -/
def branchProfitsCharges (co : Company) (donations : Int := 0) : List Charge :=
  if !isForeignBranch co then [] else
  let base := taxableBaseWith co donations
  let cit := profitsTaxWith co donations
  let afterTax := pos (base - cit)
  if afterTax == 0 then [] else
  [charge .cit "ضريبة توزيع أرباح فروع الشركات الأجنبية (المادة 72 مكرر)" afterTax id
    (fun b => divR .down (1000 * b) BP)
    (event := "branch deemed distribution")
    (statute := "DL 144/1959 art. 72 bis (foreign capital company branches in Lebanon: 10 % on profits after Title I CIT)")]

/-- Withholding on payments to non-residents (DL 144/1959 arts. 41-42, 70, 72, 72 bis; Budget Law 324/2024 art. 54;
Decree 3692/2016 art. 3(b) & MoF Decision 646/2024 arts. 3-4):
* Services: 50 % deemed net x 17 % = 8.5 % of gross.
* Royalties: 50 % deemed net x 17 % = 8.5 % of gross (Decree 3692/2016 art. 3(b) & MoF Decision 646/2024 arts. 3-4).
* Dividends: 10 % in all cases (art. 72 bis, Law 64/2017).
* Loan interest: 10 % of gross (arts. 70, 72). -/
def lbWht : Wht :=
  { name := "الضريبة على غير المقيمين ورؤوس الأموال المنقولة",
    rules := [{ kind := .services, rateBp := 850, statute := "DL 144/1959 arts. 41-42 (Budget Law 324/2024 art. 54; Decree 3692/2016 art. 3(a); MoF Decision 646/2024 arts. 3-4: 50 % x 17 % = 8.5 %)" },
              { kind := .royalty, rateBp := 850, statute := "DL 144/1959 arts. 41-42 (Budget Law 324/2024 art. 54; Decree 3692/2016 art. 3(b) royalties; MoF Decision 646/2024 arts. 3-4: 50 % x 17 % = 8.5 %)" },
              { kind := .selfEmployment, rateBp := 850, statute := "DL 144/1959 arts. 41-42 (Budget Law 324/2024 art. 54; Decree 3692/2016 art. 3(b) independent professional/artistic activities; MoF Decision 646/2024 arts. 3-4: 50 % x 17 % = 8.5 %)" },
              { kind := .other, rateBp := 340, statute := "DL 144/1959 arts. 41-42 (Budget Law 324/2024 art. 54; Decree 3692/2016 art. 3(d)-(e) goods/equipment/construction/other revenues; MoF Decision 646/2024 arts. 3-4: 20 % x 17 % = 3.4 % from 01/04/2024)" },
              { kind := .dividend, rateBp := 1000, statute := "DL 144/1959 art. 72 bis (Law 64/2017: distributions 10 % in all cases)" },
              { kind := .interest, rateBp := 1000, statute := "DL 144/1959 arts. 70, 72 (movable-capital income, 10 % of gross)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem lbWht_valid : TaxKernel.Global.Wht.wf lbWht = true := by decide

/-- DL 144/1959 arts. 70, 72, 77, 82 (MoF consolidated itl.nfkc.txt): foreign shares and foreign private/public debt
securities owned by Lebanese resident legal persons ("أشخاص حقيقيون أو معنويون يقيمون في لبنان") bear 10 % Title III tax. -/
def corpForeignCapitalCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company then [] else
  let incs := if !g.incomes.isEmpty then g.incomes else
    match g.raw.getObjVal? TaxKernel.K.«incomes».name with
    | .ok (.arr a) => a.toList.map parseIncome
    | _ => []
  incs.zipIdx.filterMap fun (inc, i) =>
    let amt := pos inc.amount
    if !inc.foreign || amt == 0 then none
    else match inc.kind with
      | .dividend =>
        some (charge .cit "ضريبة رؤوس الأموال المنقولة الأجنبية (المادتان 77 و82 - أرباح أسهم)" amt id
          (fun b => divR .down (1000 * b) BP)
          (event := s!"income {i + 1} (foreign dividend)")
          (statute := "DL 144/1959 arts. 70, 72, 77, 82 (10 % Title III tax on foreign shares/dividends owned by Lebanese resident legal persons)"))
      | .interest =>
        some (charge .cit "ضريبة رؤوس الأموال المنقولة الأجنبية (المادتان 77 و82 - فوائد)" amt id
          (fun b => divR .down (1000 * b) BP)
          (event := s!"income {i + 1} (foreign interest)")
          (statute := "DL 144/1959 arts. 70, 72, 77, 82 (10 % Title III tax on foreign debt/interest owned by Lebanese resident legal persons)"))
      | _ => none

/-- DL 144/1959 art. 45(III)(a), Laws 324/2024 and 330/2024, applies in 2025 and 2026:
«يخضع ربح التحسين الناتج عن تفرغ كلي أو جزئي لضريبة الدخل بمعدل 15%».
Official consolidated text: https://legiliban.ul.edu.lb/LawView.aspx?opt=view&LawID=185603,
fetched 2026-11-28, SHA256 101ff32980a3c79100de2d7088cc965213bff5ecd7dbaf04ceeea06973d16ed5.
The composer includes company.shareGain in company.profit. Price that investment-share gain with
other fixed-asset disposals (15%, including the existing enterprise/capital-loss relief), after removing
it from the ordinary profit base. Explicit disposals and shareGain describe separate amounts. -/
def companyShareGainsToDisposals (g : CanonGlobal) : CanonGlobal :=
  let gain := match g.raw.getObjVal? TaxKernel.K.«company».name with
    | .ok co => match co.getObjValAs? Int "shareGain" with
      | .ok n => pos n
      | .error _ => 0
    | .error _ => 0
  if g.entity != .company || gain == 0 then g else
  { g with
    company := { g.company with profit := g.company.profit - gain }
    disposals := g.disposals ++ [{ kind := .other, proceeds := gain, cost := 0 }] }

def corporate : Family :=
  { name := "1200 ضريبة الأرباح", covers := [.cit, .incomeOther],
    run := fun _ g _ =>
      if g.entity != .company then [] else
      let g := companyShareGainsToDisposals g
      let co0 := g.company
      let capLossOp := excessCapLossForOp g
      let co := if capLossOp > 0 then { co0 with lossesForward := co0.lossesForward + capLossOp } else co0
      let don := corpCharitable g
      let base := taxableBaseWith co don
      [charge .cit "ضريبة الأرباح (المادة 32)" base (fun b => if personsCompany co then stepDown (b - art31Allowance) else stepDown b)
        (fun _ => profitsTaxWith co don)
        (statute := if personsCompany co then "DL 144/1959 art. 16, 31-32 (Budget Law 324/2024 art. 46, 49: scale 4-25 %)"
          else "DL 144/1959 art. 9, 16, 32 (Budget Law 324/2024 art. 46: capital companies 17 %)")]
      ++ branchProfitsCharges co don ++ corpDisposalCharges g ++ corpForeignCapitalCharges g ++ lbWht.charges co }

def corporateUnsupported (g : CanonGlobal) : List String :=
  corpInputsUnread g false true true false
  ++ (if g.entity == .company && g.company.dividendsReceived ≠ 0 && !personsCompany g.company then
       ["art. 9 intercompany dividend deduction assumes dividends from Lebanese capital companies; foreign dividends follow Title III (10 %)"] else [])
  ++ (if g.entity == .company && g.company.dividendsPaid ≠ 0 then
       ["distribution tax on dividends paid (art. 72 bis, 10 %): booked on paymentsAbroad and on resident household dividends; domestic company-to-company dividends exempt under art. 9"] else [])
  ++ (if g.entity == .company && g.company.paymentsAbroad.any (fun p => p.kind == .interest) then
       ["interest paid abroad taken as art. 70/72 (10 %); bank-deposit and bond interest (art. 69, 7 %) not distinguished"] else [])
  ++ (if g.entity == .company && corpCharitable g > 0 then
       ["art. 7(9) & Decree 14913/1970 (Decree 1785/1979): 10 % net-profit donation cap assumes recognized public-benefit institutions"] else [])
  ++ (if g.entity == .company && isForeignBranch g.company then
       ["art. 72 bis branch deemed distribution tax (10 % after CIT): 10 % statutory bank reserve deduction (Code of Money & Credit art. 133) not applied for non-bank branches"] else [])

-- capital company: profit 1,000,000,005 -> 1,000,000,000 x 17 % = 170,000,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard profitsTax { profit := 1000000005 } == 170000000
-- art. 9 + art. 16: profit 1,000 m, dividendsReceived 300 m, lossesForward 200 m -> base 500 m x 17 % = 85 m
#guard profitsTax { profit := 1000000000, dividendsReceived := 300000000, lossesForward := 200000000 } == 85000000
-- personsCompany does not take art. 9 capital-company dividend deduction, but takes art. 16 lossesForward
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard profitsTax { profit := 1650000000, lossesForward := 200000000, flags := ["personsCompany"] } == 53800000
#guard lbWht.amount { kind := .services, amount := 1000000 } == 85000
#guard lbWht.amount { kind := .royalty, amount := 1000000 } == 85000
#guard lbWht.amount { kind := .dividend, amount := 1000000 } == 100000
-- persons company: 1,450 m - 450 m = 1,000 m: 540 m x 4 % + 460 m x 7 % = 21.6 m + 32.2 m = 53.8 m
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard profitsTax { profit := 1450000000, flags := ["personsCompany"] } == 53800000
-- art. 7(9) & Decree 1785/1979: profit 1,000 m, donations 150 m -> capped at 10 % (100 m) -> base 900 m x 17 % = 153 m
#guard profitsTaxWith { profit := 1000000000 } 150000000 == 153000000
#guard profitsTaxWith { profit := 1000000000 } 50000000 == 161500000
#guard profitsTax { profit := 0 } == 0
-- Art. 72 bis foreign branch: profit 1,000 m -> CIT 170 m, after-CIT 830 m x 10 % = 83 m
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (branchProfitsCharges { profit := 1000000000, flags := ["branch"] }).map (·.due) == [83000000]
-- Art. 45(3) loss offset: operating loss -300 m absorbs 300 m of a 500 m disposal gain -> 200 m x 15 % = 30 m
#guard (corpDisposalCharges { id := "c1", household := { id := "c1" }, entity := .company, company := { profit := -300000000 }, disposals := [{ kind := .realEstate, proceeds := 800000000, cost := 300000000 }] }).map (·.due) == [30000000]
-- Non-resident WHT .selfEmployment (8.5 %) & .other (3.4 % = 20 % x 17 %, Decision 646/2024)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard lbWht.amount { kind := .selfEmployment, amount := 1000000 } == 85000
#guard lbWht.amount { kind := .other, amount := 1000000 } == 34000
-- Arts. 77 & 82 corporate foreign movable capital income: 10 % on foreign dividend/interest, 0 on domestic
-- MoF Decision 517/2018 art. 13: same-year capital loss -200 m offsets +500 m capital gain -> 300 m x 15 % = 45 m
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (corpDisposalCharges { id := "c2", household := { id := "c2" }, entity := .company, company := { profit := 1000000000 }, disposals := [{ kind := .realEstate, proceeds := 800000000, cost := 300000000 }, { kind := .realEstate, proceeds := 100000000, cost := 300000000 }] }).map (·.due) == [45000000]
-- Excess same-year capital loss -300 m offsets operating profit 1,000 m -> 700 m x 17 % = 119 m
#guard (corporate.run [] { id := "c3", household := { id := "c3" }, entity := .company, company := { profit := 1000000000 }, disposals := [{ kind := .realEstate, proceeds := 100000000, cost := 400000000 }] } []).map (·.due) == [119000000]
#guard (corpForeignCapitalCharges { id := "cf1", household := { id := "cf1" }, entity := .company, incomes := [{ kind := .dividend, amount := 500000000, foreign := true }, { kind := .interest, amount := 200000000, foreign := true }, { kind := .dividend, amount := 300000000, foreign := false }] }).map (·.due) == [50000000, 20000000]

end LbGlobal
