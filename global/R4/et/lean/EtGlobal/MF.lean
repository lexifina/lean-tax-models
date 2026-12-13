import EtGlobal.Model
import EtGlobal.Y2026.Model
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# ET: statutory corrections to household Schedule D aggregates and corporate intercompany dividends, 2025 and 2026 keys

Held official sources:
1. Income Tax (Amendment) Proclamation No. 1395/2025, Federal Negarit Gazette 31st Year No. 64, 1 September 2025
   (`R4/et/law/et_proc1395_2025.pdf`, sha256 `aab1118b602dc387fa5aecdf53d9f48bc4d4d604c11050fb031383504dc214f5`;
   `world/B10-anglophone-africa/et/law/mor_proc_1395.txt`).
2. Federal Income Tax Proclamation No. 979/2016, Federal Negarit Gazette 22nd Year No. 104, 18 August 2016
   (`world/B10-anglophone-africa/et/law/mor_proc_979.pdf`, sha256
   `29e01d8decc53e3938c71070835c1a94b8abf53ebfff0995ffa839525b90e981`; `mor_proc_979.txt`).
3. Tax Administration (Amendment) Proclamation No. 1434/2026 (`R4/et/law/et_proc1434_2026.pdf`, sha256
   `64ccf96be3c6ce612017decf4657a073f0d74bf175f7046c0139425bf19dfad9`; MoR proclamation uploads archived 22.10.2026
   confirm no post-1395/2025 income tax amendment for 2026).

Rules modelled on both year keys (2025 and 2026):
* Company `dividendsReceived` (domestic intercompany dividend exemption):
  - Proclamation 1395/2025 art. 2(27) adding art. 68(1)(t) (Schedule E exempt income, effective 8 July 2025 per art.
    4(3)): "(t) Dividend paid by any Company to a Company in Ethiopia which directly or indirectly held 12.5% (Tewelve
    point Five percent)of the voting right and has controlling share in the first mentioned Company;" ("ማናቸውም ኩባንያ
    በኩባንያው ውስጥ በቀጥታ ወይም በተዘዋዋሪ መንገድ ከ12.5% (አስራ ሁለት ነጥብ አምስት በመቶ) ያላነሰ ድምጽ የመስጠት መብት እና የኩባንያውን ውሳኔዎች የመቆጣጠር መብት ላለው
    በኢትዮጵያ ነዋሪ ለሆነ ኩባንያ የሚፈጽመው የአክሲዮን ትርፍ ድርሻ ክፍያ").
  - Proclamation 1395/2025 art. 2(20) replacing art. 57(3)-(5) (effective 7 August 2025 per art. 4(2)): group company
    distribution excluded where the controlling company "owns more than 50% (Fiftey percent) of the shares".
  - Conditions: recipient is a resident company (`g.entity == .company`: modelled); domestic payer (`foreignDividendsReceived`
    excluded: modelled); shareholding > 50 % (`5001 <= g.company.participationBp`: modelled, satisfying both >= 12.5 %
    voting power and majority controlling share; minority de facto control between 12.5 % and 50 % is not modelled as no
    separate controlling-share input flag exists). Holdings at or below 50 % (`<= 5000` bp) remain subject to ordinary
    tax.
* Household `interest` aggregate (Schedule D final tax, art. 64(2), net of domestic `incomes[]` interest records already
  priced by `EtGlobal.intTax` so final withholding is never double-counted):
  - Key 2025 (`y26 = false`): when `otherPayer g "interest"` (`incomePayers.interest.payer` is `company`, `individual`,
    `fund`, or `other`, i.e. non-financial-institution interest), Proclamation 979/2016 art. 56(1)(b) ("በሌላ በማንኛውም ሁኔታ
    ወለድ የሚያገኝ ከሆነ በጠቅላላው የወለድ ገቢ ላይ 10% (አስር በመቶ) የገቢ ግብር የመክፈል ግዴታ አለበት", to 6 August 2025) and Proclamation
    1395/2025 art. 2(21) replacing art. 58(1) ("10% (Ten percent) of the gross amount of the interest", from 7 August
    2025 per art. 4(2)) both charge 10 %. Likewise, when an explicit payment date on or after `2025-08-07` is given, all
    resident interest bears 10 % under new art. 58(1). When undated or dated before `2025-08-07` without a non-bank payer
    in 2025, an explicit `incomePayers.interest.instrument = savingsDeposit` and bank payer on 8 July through 6 August
    establish the 5 % rule in art. 56(1)(a) ("በገንዘብ ተቋማት ገንዘቡን በቁጠባ አስቀምጦ ... 5% (አምስት በመቶ)").
    Otherwise the ambiguous early or undated aggregate is reported in `unsupported` with `(grade C)`.
  - Key 2026 (`y26 = true`): every date is after 7 August 2025, so all resident `0 < aggInt` bears 10 % under
    Proclamation 979/2016 art. 58(1) as replaced by Proclamation 1395/2025 art. 2(21).
* Household `dividends` aggregate (Schedule D final tax, art. 64(2), net of domestic `incomes[]` dividend records
  already priced by `EtGlobal.divTax` so final withholding is never double-counted):
  - Key 2025 (`y26 = false`): when an explicit payment date is given (`incomePayers.dividends.date`, `household.date`, or
    top-level `date`), payments before `2025-08-07` bear 10 % under Proclamation 979/2016 art. 55(1) ("፲% (አስር በመቶ)")
    and payments from `2025-08-07` bear 15 % under Proclamation 1395/2025 art. 2(20) replacing art. 57(1) ("15% (Fifteen
    percent) of the gross amount of the dividend", effective 7 August 2025 per art. 4(2)). When no payment date is given
    in 2025, the aggregate is not silently zeroed: it is reported in `unsupported` as `1100 ... (grade C)`.
  - Key 2026 (`y26 = true`): every calendar-2026 payment is after 7 August 2025, so all resident `0 < aggDiv` bears 15 %
    under Proclamation 979/2016 art. 57(1) as replaced by Proclamation 1395/2025 art. 2(20).
* Household `capitalGains` aggregate (Schedule D final tax, art. 64(2), when no typed `disposals[]` records are present so
  disposals governed by `EtGlobal.shareGainFamily` are never double-counted or bypassed):
  - Proclamation 979/2016 art. 59 as replaced by Proclamation 1395/2025 art. 2(23), new art. 61(2),(3),(7) (effective
    7 August 2025 per art. 4(2)): "(2) The rate of income tax under Sub-Article (1) of this Article shall be 15% (Fifteen
    percent)." ("በዚህ አንቀጽ ንዐስ አንቀጽ (፩) መሰረት በሚከፈሇው ግብር ሊይ ተፈጻሚ የሚሆነው መጣኔ 15% (አስራ አምስት በመቶ) ይሆናሌ።").
  - Conditions: resident household (`!g.companyOnly && g.entity != .company`: modelled); taxable gain after statutory
    basis adjustment represented in `household.capitalGains` (`pos g.household.capitalGains`: modelled); no typed
    `disposals[]` present (`!EtGlobal.shareGainEligible g && g.disposals.isEmpty`: modelled); exempt residential building
    disposal / share reorganization exemptions (art. 61(7)(a)-(b), art. 35): not modelled separately for the aggregate
    field (assumed already excluded from taxable `capitalGains`). Independent of marital status and adult count (flat 15 %).
  - Key 2025 (`y26 = false`): explicit disposal date on or after `2025-08-07` (`incomePayers.capitalGains.date`,
    `household.date`, or top-level `date`) bears uniform 15 %. Undated or pre-`2025-08-07` 2025 aggregates are reported
    in `unsupported` with `(grade C)` because Proclamation 979/2016 art. 59(2) distinguished Class A (15 %) and Class B (30 %).
  - Key 2026 (`y26 = true`): every calendar-2026 disposal is after 7 August 2025, so all `0 < aggCg` bears 15 %
    (unchanged for 2026 per MoR proclamation register archived 22.10.2026).
-/

namespace EtGlobal.MF
open TaxKernel TaxKernel.Global Lean

def pct (bp x : Int) : Int := divR .down (bp * x) BP

/-- Commencement of Schedule D amendments under Proclamation No. 1395/2025 art. 4(2) (7 August 2025). -/
def aug7_2025 : Nat := dayOrd 2025 8 7

/-- Who pays a household aggregate (`incomePayers.<k>.payer`: bank, company, government, fund, individual, other;
"" when not given). -/
def payerOf (g : CanonGlobal) (k : String) : String :=
  match g.raw.getObjVal? TaxKernel.K.«incomePayers».name with
  | .ok o => (match o.getObjVal? k with
      | .ok f => (match f.getObjVal? TaxKernel.K.«payer».name with | .ok (.str s) => s | _ => "")
      | _ => "")
  | _ => ""

/-- The aggregate is paid by a non-bank, non-government payer (company, individual, fund, other). -/
def otherPayer (g : CanonGlobal) (k : String) : Bool :=
  let p := payerOf g k
  p == "company" || p == "individual" || p == "fund" || p == "other"

/-- Explicit ISO payment date (`dayOrd`) for household aggregate `k`: `incomePayers.<k>.date`, else `household.date`,
else top-level `date`. -/
def aggDay (g : CanonGlobal) (k : String) : Option Nat :=
  let pDate := match g.raw.getObjVal? TaxKernel.K.«incomePayers».name with
    | .ok o => (match o.getObjVal? k with | .ok f => TaxKernel.K.«date».str f | _ => "")
    | _ => ""
  let hDate := TaxKernel.K.«date».str g.household.raw
  let topDate := TaxKernel.K.«date».str g.raw
  match R4.isoDay? pDate with
  | some d => some d
  | none => match R4.isoDay? hDate with
    | some d => some d
    | none => R4.isoDay? topDate

/-- Explicit bank savings-deposit status and date for the 2025 household aggregate:
    Proclamation 979/2016 art. 56(1)(a), "በገንዘብ ተቋማት ገንዘቡን በቁጠባ
    አስቀምጦ ... 5% (አምስት በመቶ)". Held official Gazette 18 August 2016,
    world/B10-anglophone-africa/et/law/mor_proc_979.pdf, SHA-256
    29e01d8decc53e3938c71070835c1a94b8abf53ebfff0995ffa839525b90e981,
    https://www.mor.gov.et/domestic-proclamations. The 5% rule is modelled for
    8 July through 6 August 2025; art. 58(1) as amended by 1395/2025 arts. 2(21),4(2)
    gives "የወሇዴ ገቢ ሊይ 10% (አስር በመቶ)" from 7 August 2025 and throughout key 2026. -/
def earlySavingsAggregate (g : CanonGlobal) : Bool :=
  let details := match g.raw.getObjVal? TaxKernel.K.«incomePayers».name with
    | .ok obj => (match obj.getObjVal? TaxKernel.K.«interest».name with | .ok j => j | _ => Json.null)
    | _ => Json.null
  let validDay := match aggDay g "interest" with
    | some d => R4.inWin "2025-07-08" "2025-08-07" d
    | none => false
  g.year == 2025 && payerOf g "interest" == "bank" &&
    TaxKernel.K.«instrument».str details == "savingsDeposit" && validDay

/-- Household aggregate `interest` / `dividends` not already represented in domestic `g.incomes` records (preventing
double counting with `EtGlobal.intTax` / `EtGlobal.divTax`). -/
def netAggInt (g : CanonGlobal) : Int :=
  let recInt := isum (((EtGlobal.allIncomes g).filter (fun x => x.kind == .interest && !x.foreign)).map (fun x => pos x.amount))
  pos (g.household.interest - recInt)

def netAggDiv (g : CanonGlobal) : Int :=
  let recDiv := isum (((EtGlobal.allIncomes g).filter (fun x => x.kind == .dividend && !x.foreign)).map (fun x => pos x.amount))
  pos (g.household.dividends - recDiv)

/-- Household aggregate `capitalGains` when no typed `disposals` records are present (preventing
double counting or bypassing eligibility checks in `EtGlobal.shareGainFamily`). -/
def netAggCapGain (g : CanonGlobal) : Int :=
  if EtGlobal.shareGainEligible g || !(EtGlobal.allDisposals g).isEmpty then 0
  else pos g.household.capitalGains

def charges (y26 : Bool) (g : CanonGlobal) : List Charge :=
  if g.companyOnly || g.entity == .company then [] else
  let aggInt := netAggInt g
  let aggDiv := netAggDiv g
  let intFromAug7 := match aggDay g "interest" with | some d => decide (aug7_2025 ≤ d) | none => false
  let intC :=
    if aggInt ≤ 0 then []
    else if y26 then
      [charge .pit "Schedule D interest income tax (10 %, final)" aggInt id (fun y => pct 1000 y)
        (event := "household interest")
        (statute := "Federal Income Tax Proclamation No. 979/2016 art. 58(1) as replaced by Proclamation No. 1395/2025 art. 2(21) (10 % of gross interest, effective 7 August 2025 per art. 4(2)), final under art. 64(2); 2026: unchanged per MoR proclamation register archived 22.10.2026")]
    else if earlySavingsAggregate g then
      [charge .pit "Schedule D savings-deposit interest (5 %, final)" aggInt id (fun y => pct 500 y)
        (event := "household interest")
        (statute := "Proclamation 979/2016 art. 56(1)(a), applicable before 7 August 2025 under 1395/2025 art. 4(2)")]
    else if otherPayer g "interest" then
      [charge .pit "Schedule D interest income tax (non-bank payer, 10 %, final)" aggInt id (fun y => pct 1000 y)
        (event := "household interest")
        (statute := "Federal Income Tax Proclamation No. 979/2016 art. 56(1)(b) (10 % on interest other than financial-institution savings deposits, to 6 August 2025) and art. 58(1) as replaced by Proclamation No. 1395/2025 art. 2(21) (10 % on all resident interest from 7 August 2025, art. 4(2)), final under art. 64(2)")]
    else if intFromAug7 then
      [charge .pit "Schedule D interest income tax (10 %, from 7 August 2025, final)" aggInt id (fun y => pct 1000 y)
        (event := "household interest")
        (statute := "Federal Income Tax Proclamation No. 979/2016 art. 58(1) as replaced by Proclamation No. 1395/2025 art. 2(21) (10 % of gross interest, effective 7 August 2025 per art. 4(2)), final under art. 64(2)")]
    else []
  let divC :=
    if aggDiv ≤ 0 then []
    else if y26 then
      [charge .pit "Schedule D dividend income tax (15 %, final)" aggDiv id (fun y => pct 1500 y)
        (event := "household dividends")
        (statute := "Federal Income Tax Proclamation No. 979/2016 art. 57(1) as replaced by Proclamation No. 1395/2025 art. 2(20) (15 % of gross dividend, effective 7 August 2025 per art. 4(2)), final under art. 64(2); 2026: unchanged per MoR proclamation register archived 22.10.2026")]
    else
      match aggDay g "dividends" with
      | some d =>
        if decide (d < aug7_2025) then
          [charge .pit "Schedule D dividend income tax (10 %, to 6 August 2025, final)" aggDiv id (fun y => pct 1000 y)
            (event := "household dividends")
            (statute := "Federal Income Tax Proclamation No. 979/2016 art. 55(1) (10 % of gross dividend, before 7 August 2025), final under art. 64(2)")]
        else
          [charge .pit "Schedule D dividend income tax (15 %, from 7 August 2025, final)" aggDiv id (fun y => pct 1500 y)
            (event := "household dividends")
            (statute := "Federal Income Tax Proclamation No. 979/2016 art. 57(1) as replaced by Proclamation No. 1395/2025 art. 2(20) (15 % of gross dividend, effective 7 August 2025 per art. 4(2)), final under art. 64(2)")]
      | none => []
  let aggCg := netAggCapGain g
  let cgFromAug7 := match aggDay g "capitalGains" with | some d => decide (aug7_2025 ≤ d) | none => false
  let cgC :=
    if aggCg ≤ 0 then []
    else if y26 then
      [charge .pit "Schedule D capital gains tax (15 %, final)" aggCg id (fun y => pct 1500 y)
        (event := "household capital gains")
        (statute := "Federal Income Tax Proclamation No. 979/2016 art. 59 as replaced by Proclamation No. 1395/2025 art. 2(23), new art. 61(1)-(3),(7) (15 % on taxable gain after statutory adjustment, effective 7 August 2025 per art. 4(2)), final under art. 64(2); 2026: unchanged per MoR proclamation register archived 22.10.2026")]
    else if cgFromAug7 then
      [charge .pit "Schedule D capital gains tax (15 %, from 7 August 2025, final)" aggCg id (fun y => pct 1500 y)
        (event := "household capital gains")
        (statute := "Federal Income Tax Proclamation No. 979/2016 art. 59 as replaced by Proclamation No. 1395/2025 art. 2(23), new art. 61(1)-(3),(7) (15 % on taxable gain after statutory adjustment, effective 7 August 2025 per art. 4(2)), final under art. 64(2)")]
    else []
  intC ++ divC ++ cgC

def mfUnsupported (y26 : Bool) (g : CanonGlobal) : List String :=
  if g.companyOnly || g.entity == .company || y26 then [] else
  let aggInt := netAggInt g
  let aggDiv := netAggDiv g
  let aggCg := netAggCapGain g
  let intFromAug7 := match aggDay g "interest" with | some d => decide (aug7_2025 ≤ d) | none => false
  let cgFromAug7 := match aggDay g "capitalGains" with | some d => decide (aug7_2025 ≤ d) | none => false
  (if 0 < aggInt && !otherPayer g "interest" && !intFromAug7 && !earlySavingsAggregate g then
    ["1100 Schedule D interest income tax (household aggregate): undated or before 7 August 2025 without non-bank payer (Proclamation 979/2016 art. 56(1)(a) 5 % on savings deposits vs 10 % other before 7 August 2025; 10 % from 7 August 2025 under Proclamation 1395/2025 art. 58(1), art. 4(2)): not computed (grade C)"]
   else []) ++
  (if 0 < aggDiv && (aggDay g "dividends").isNone then
    ["1100 Schedule D dividend income tax (household aggregate): payment date not given in 2025 and the rate changed on 7 August 2025 (10 % before 7 August 2025 under Proclamation 979/2016 art. 55(1); 15 % from 7 August 2025 under Proclamation 1395/2025 art. 2(20), new art. 57(1), art. 4(2)): not computed (grade C)"]
   else []) ++
  (if 0 < aggCg && !cgFromAug7 then
    ["1100 Schedule D capital gains tax (household aggregate): disposal date not given or before 7 August 2025 in 2025, when the rate depended on asset class (15 % Class A buildings vs 30 % Class B shares/bonds under Proclamation 979/2016 art. 59(2)(a)-(b); uniform 15 % from 7 August 2025 under Proclamation 1395/2025 art. 2(23), new art. 61(2), art. 4(2)) (grade C)"]
   else [])

/-- Domestic intercompany dividends excluded from corporate profit when the recipient company holds a controlling share
(> 50 %, `5001 <= participationBp`), leaving `foreignDividendsReceived` outside the domestic rule. -/
def exemptDivs (g : CanonGlobal) : Int :=
  let co := g.company
  let fgn := pos (TaxKernel.K.«foreignDividendsReceived».int (match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Json.null) 0)
  let dom := pos (co.dividendsReceived - fgn)
  min (pos co.dividendsReceived) (if decide (5001 ≤ co.participationBp) then dom else 0)

def dropDivs (g : CanonGlobal) (ex : Int) : CanonGlobal :=
  let co := g.company
  let co' : Company := { co with profit := co.profit - ex, dividendsReceived := co.dividendsReceived - ex }
  { g with company := co' }

def wrapCit (f : Family) : Family :=
  if f.covers.any (· == .cit) then
    { f with run := fun a g p =>
        let ex := if g.entity == .company then exemptDivs g else 0
        if ex ≤ 0 then f.run a g p else f.run a (dropDivs g ex) p }
  else f

def family (y26 : Bool) : Family :=
  { name := "statutory corrections (household Schedule D aggregates)", covers := [],
    run := fun _ g _ => charges y26 g }

def withMF (y26 : Bool) (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families.map wrapCit ++ [family y26],
    unsupported := fun args g => m.unsupported args g ++ mfUnsupported y26 g }

-- base: EtGlobal.dated
def before : DatedModel := EtGlobal.dated

def dated : DatedModel :=
  { before with base := withMF false before.base, years := before.years.map (withMF true) }

def parseG (s : String) : CanonGlobal :=
  match Json.parse s with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default

-- Boundary #guards on both 2025 and 2026:
def m25 : GlobalModel := dated.base
def m26 : GlobalModel := (dated.forYear 2026).getD dated.base
def nonZeroDues (m : GlobalModel) (s : String) : List Int :=
  ((m.computeGlobal [] (parseG s)).charges.filter (·.due != 0)).map (·.due)
def unsupOf (m : GlobalModel) (s : String) : List String :=
  (m.computeGlobal [] (parseG s)).unsupported

-- 1. Domestic intercompany dividend: 100 % stake (10000 bp) and 50.01 % (5001 bp) exempt; 50 % (5000 bp) taxed at 30 %
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard nonZeroDues m25 "{\"id\":\"c\",\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":2025,\"company\":{\"profit\":8000000,\"turnover\":20000000,\"dividendsReceived\":3000000,\"participationBp\":10000}}" == [1500000]
#guard nonZeroDues m26 "{\"id\":\"c\",\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":2026,\"company\":{\"profit\":8000000,\"turnover\":20000000,\"dividendsReceived\":3000000,\"participationBp\":5001}}" == [1500000]
#guard nonZeroDues m25 "{\"id\":\"c\",\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":2025,\"company\":{\"profit\":8000000,\"turnover\":20000000,\"dividendsReceived\":3000000,\"participationBp\":5000}}" == [2400000]
#guard nonZeroDues m26 "{\"id\":\"c\",\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":2026,\"company\":{\"profit\":8000000,\"turnover\":20000000,\"dividendsReceived\":3000000,\"participationBp\":5000}}" == [2400000]
-- 2. Company-paid owner interest: 10 % in both 2025 and 2026
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard nonZeroDues m25 "{\"id\":\"h\",\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2025,\"household\":{\"id\":\"h\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":0}],\"interest\":1500000},\"incomePayers\":{\"interest\":{\"payer\":\"company\"}}}" == [150000]
#guard nonZeroDues m26 "{\"id\":\"h\",\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2026,\"household\":{\"id\":\"h\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":0}],\"interest\":1500000},\"incomePayers\":{\"interest\":{\"payer\":\"company\"}}}" == [150000]
-- 3. Resident individual dividends (1,176,000 ETB): 2025-08-06 -> 10 % (117,600); 2025-08-07 -> 15 % (176,400); undated 2025 -> grade C; undated 2026 -> 15 % (176,400)
#guard nonZeroDues m25 "{\"id\":\"h\",\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2025,\"date\":\"2025-08-06\",\"household\":{\"id\":\"h\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":0}],\"dividends\":1176000}}" == [117600]
#guard nonZeroDues m25 "{\"id\":\"h\",\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2025,\"date\":\"2025-08-07\",\"household\":{\"id\":\"h\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":0}],\"dividends\":1176000}}" == [176400]
#guard nonZeroDues m25 "{\"id\":\"h\",\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2025,\"household\":{\"id\":\"h\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":0}],\"dividends\":1176000}}" == []
#guard (unsupOf m25 "{\"id\":\"h\",\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2025,\"household\":{\"id\":\"h\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":0}],\"dividends\":1176000}}").any (fun s => (s.splitOn "grade C").length > 1)
#guard nonZeroDues m26 "{\"id\":\"h\",\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2026,\"household\":{\"id\":\"h\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":0}],\"dividends\":1176000}}" == [176400]
-- 4. No double counting when both `incomes` and `household.dividends` carry the same dividend
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard nonZeroDues m26 "{\"id\":\"h\",\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2026,\"household\":{\"id\":\"h\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":0}],\"dividends\":1176000},\"incomes\":[{\"kind\":\"dividend\",\"amount\":1176000}]}" == [176400]
#guard nonZeroDues m25 "{\"id\":\"h\",\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2025,\"date\":\"2025-08-07\",\"household\":{\"id\":\"h\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":0}],\"dividends\":1176000},\"incomes\":[{\"kind\":\"dividend\",\"amount\":1176000,\"date\":\"2025-08-07\"}]}" == [176400]

-- 5. Household capital gains aggregate (Proclamation 1395/2025 art. 2(23), new art. 61(2), 15 % from 7 August 2025 and 2026)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard nonZeroDues m25 "{\"id\":\"cg1\",\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2025,\"date\":\"2025-08-07\",\"household\":{\"id\":\"cg1\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":0,\"selfEmployment\":210000}],\"capitalGains\":630000}}" == [48900, 94500]
#guard nonZeroDues m26 "{\"id\":\"cg2\",\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2026,\"household\":{\"id\":\"cg2\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":0,\"selfEmployment\":210000}],\"capitalGains\":630000}}" == [48900, 94500]
#guard nonZeroDues m25 "{\"id\":\"cg3\",\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2025,\"date\":\"2025-08-07\",\"household\":{\"id\":\"cg3\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":0}],\"capitalGains\":630000}}" == [94500]
#guard nonZeroDues m26 "{\"id\":\"cg4\",\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2026,\"household\":{\"id\":\"cg4\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":0,\"selfEmployment\":21000}],\"capitalGains\":63000}}" == [9450]
#guard nonZeroDues m26 "{\"id\":\"cg5\",\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2026,\"household\":{\"id\":\"cg5\",\"year\":2026,\"married\":true,\"adults\":[{\"age\":40,\"wages\":0,\"selfEmployment\":210000},{\"age\":38,\"wages\":0}],\"capitalGains\":630000}}" == [48900, 94500]
#guard nonZeroDues m25 "{\"id\":\"cg6\",\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2025,\"household\":{\"id\":\"cg6\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":0}],\"capitalGains\":630000}}" == []
#guard (unsupOf m25 "{\"id\":\"cg6\",\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2025,\"household\":{\"id\":\"cg6\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":0}],\"capitalGains\":630000}}").any (fun s => (s.splitOn "grade C").length > 1)

-- Proclamation 1395/2025 arts. 2(2), 2(15), new arts. 3(1)(b), 50(1)-(4): Category B sole trader
-- in 2-adult or 1-adult household with per-adult (and optional consistent household) facts;
-- 2025 and 2026 keys, plus Category A boundary (2,000,000) and conflict fallback checks.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard nonZeroDues m25 "{\"id\":\"catb_m1\",\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2025,\"household\":{\"id\":\"catb_m1\",\"year\":2025,\"married\":true,\"etCategoryBEligible\":true,\"etCategoryBGrossSales\":208031,\"adults\":[{\"age\":65,\"wages\":0,\"pension\":624094,\"selfEmployment\":208031,\"etCategoryBEligible\":true,\"etCategoryBGrossSales\":208031},{\"age\":65,\"wages\":0,\"pension\":0,\"selfEmployment\":0}]}}" == [6240]
#guard nonZeroDues m26 "{\"id\":\"catb_m1\",\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2026,\"household\":{\"id\":\"catb_m1\",\"year\":2026,\"married\":true,\"etCategoryBEligible\":true,\"etCategoryBGrossSales\":208031,\"adults\":[{\"age\":65,\"wages\":0,\"pension\":624094,\"selfEmployment\":208031,\"etCategoryBEligible\":true,\"etCategoryBGrossSales\":208031},{\"age\":65,\"wages\":0,\"pension\":0,\"selfEmployment\":0}]}}" == [6240]
#guard nonZeroDues m25 "{\"id\":\"catb_m2\",\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2025,\"household\":{\"id\":\"catb_m2\",\"year\":2025,\"married\":true,\"adults\":[{\"age\":65,\"wages\":0,\"selfEmployment\":208031,\"etCategoryBEligible\":true,\"etCategoryBGrossSales\":208031},{\"age\":65,\"wages\":0,\"selfEmployment\":0}]}}" == [6240]
#guard nonZeroDues m26 "{\"id\":\"catb_m2\",\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2026,\"household\":{\"id\":\"catb_m2\",\"year\":2026,\"married\":true,\"adults\":[{\"age\":65,\"wages\":0,\"selfEmployment\":208031,\"etCategoryBEligible\":true,\"etCategoryBGrossSales\":208031},{\"age\":65,\"wages\":0,\"selfEmployment\":0}]}}" == [6240]
#guard nonZeroDues m25 "{\"id\":\"catb_s1\",\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2025,\"household\":{\"id\":\"catb_s1\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":0,\"selfEmployment\":21000,\"etCategoryBEligible\":true,\"etCategoryBGrossSales\":21000}]}}" == [420]
#guard nonZeroDues m26 "{\"id\":\"catb_s1\",\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2026,\"household\":{\"id\":\"catb_s1\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":0,\"selfEmployment\":21000,\"etCategoryBEligible\":true,\"etCategoryBGrossSales\":21000}]}}" == [420]
#guard nonZeroDues m25 "{\"id\":\"catb_bnd\",\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2025,\"household\":{\"id\":\"catb_bnd\",\"year\":2025,\"married\":true,\"adults\":[{\"age\":65,\"wages\":0,\"selfEmployment\":208031,\"etCategoryBEligible\":true,\"etCategoryBGrossSales\":2000000},{\"age\":65,\"wages\":0,\"selfEmployment\":0}]}}" == [48210]
#guard nonZeroDues m26 "{\"id\":\"catb_bnd\",\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2026,\"household\":{\"id\":\"catb_bnd\",\"year\":2026,\"married\":true,\"adults\":[{\"age\":65,\"wages\":0,\"selfEmployment\":208031,\"etCategoryBEligible\":true,\"etCategoryBGrossSales\":2000000},{\"age\":65,\"wages\":0,\"selfEmployment\":0}]}}" == [48210]
#guard nonZeroDues m25 "{\"id\":\"catb_c1\",\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2025,\"household\":{\"id\":\"catb_c1\",\"year\":2025,\"married\":true,\"etCategoryBGrossSales\":300000,\"adults\":[{\"age\":65,\"wages\":0,\"selfEmployment\":208031,\"etCategoryBEligible\":true,\"etCategoryBGrossSales\":208031},{\"age\":65,\"wages\":0,\"selfEmployment\":0}]}}" == [48210]
#guard nonZeroDues m26 "{\"id\":\"catb_c2\",\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2026,\"household\":{\"id\":\"catb_c2\",\"year\":2026,\"married\":true,\"adults\":[{\"age\":65,\"wages\":0,\"selfEmployment\":208031,\"etCategoryBEligible\":true,\"etCategoryBGrossSales\":208031},{\"age\":65,\"wages\":0,\"selfEmployment\":0,\"etCategoryBEligible\":true}]}}" == [48210]

-- Proclamation 979/2016 art. 59 as amended by 1395/2025 art. 2(23), new art. 61(2)-(3),(7), art. 4(2):
-- listed-share disposal nested under `household.disposals` (2025 post-Aug-7, 2026, early-2025 30% boundary,
-- matching `capitalGains` without double counting, and unequal-aggregate guard).
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard nonZeroDues m25 "{\"id\":\"hd1\",\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2025,\"date\":\"2025-08-07\",\"incomePayers\":{\"interest\":{\"payer\":\"bank\",\"date\":\"2025-08-07\"}},\"household\":{\"id\":\"hd1\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":0}],\"interest\":21000,\"capitalGains\":0,\"disposals\":[{\"kind\":\"listedShares\",\"person\":0,\"cost\":10000,\"proceeds\":76000,\"indexBp\":13000,\"date\":\"2025-08-07\"}]}}" == [9450, 2100]
#guard nonZeroDues m26 "{\"id\":\"hd2\",\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2026,\"date\":\"2026-08-07\",\"incomePayers\":{\"interest\":{\"payer\":\"bank\",\"date\":\"2026-08-07\"}},\"household\":{\"id\":\"hd2\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":0}],\"interest\":21000,\"capitalGains\":0,\"disposals\":[{\"kind\":\"listedShares\",\"person\":0,\"cost\":10000,\"proceeds\":76000,\"indexBp\":13000,\"date\":\"2026-08-07\"}]}}" == [9450, 2100]
#guard nonZeroDues m25 "{\"id\":\"hd3\",\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2025,\"date\":\"2025-08-07\",\"incomePayers\":{\"interest\":{\"payer\":\"bank\",\"date\":\"2025-08-07\"}},\"household\":{\"id\":\"hd3\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":0}],\"interest\":21000,\"capitalGains\":63000,\"disposals\":[{\"kind\":\"listedShares\",\"person\":0,\"cost\":10000,\"proceeds\":76000,\"indexBp\":13000,\"date\":\"2025-08-07\"}]}}" == [9450, 2100]
#guard nonZeroDues m26 "{\"id\":\"hd4\",\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2026,\"date\":\"2026-08-07\",\"incomePayers\":{\"interest\":{\"payer\":\"bank\",\"date\":\"2026-08-07\"}},\"household\":{\"id\":\"hd4\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":0}],\"interest\":21000,\"capitalGains\":63000,\"disposals\":[{\"kind\":\"listedShares\",\"person\":0,\"cost\":10000,\"proceeds\":76000,\"indexBp\":13000,\"date\":\"2026-08-07\"}]}}" == [9450, 2100]
#guard nonZeroDues m25 "{\"id\":\"hd5\",\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2025,\"date\":\"2025-08-07\",\"incomePayers\":{\"interest\":{\"payer\":\"bank\",\"date\":\"2025-08-07\"}},\"household\":{\"id\":\"hd5\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":0}],\"interest\":204093,\"capitalGains\":612282,\"disposals\":[{\"kind\":\"listedShares\",\"person\":0,\"cost\":10000,\"proceeds\":625282,\"indexBp\":13000,\"date\":\"2025-08-07\"}]}}" == [91842, 20409]
#guard nonZeroDues m26 "{\"id\":\"hd6\",\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2026,\"date\":\"2026-08-07\",\"incomePayers\":{\"interest\":{\"payer\":\"bank\",\"date\":\"2026-08-07\"}},\"household\":{\"id\":\"hd6\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":0}],\"interest\":204093,\"capitalGains\":612282,\"disposals\":[{\"kind\":\"listedShares\",\"person\":0,\"cost\":10000,\"proceeds\":625282,\"indexBp\":13000,\"date\":\"2026-08-07\"}]}}" == [91842, 20409]
#guard nonZeroDues m25 "{\"id\":\"hd7\",\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2025,\"household\":{\"id\":\"hd7\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":0}],\"capitalGains\":0,\"disposals\":[{\"kind\":\"listedShares\",\"person\":0,\"cost\":10000,\"proceeds\":76000,\"indexBp\":10000,\"date\":\"2025-07-15\"}]}}" == [19800]
#guard nonZeroDues m25 "{\"id\":\"hd8\",\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2025,\"date\":\"2025-08-07\",\"household\":{\"id\":\"hd8\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":0}],\"capitalGains\":99999,\"disposals\":[{\"kind\":\"listedShares\",\"person\":0,\"cost\":10000,\"proceeds\":76000,\"indexBp\":13000,\"date\":\"2025-08-07\"}]}}" == []


-- O4C step 2 (13 Dec 2026): 2026 exact-value pins, expected values worked by hand from the statute.
-- provenance: statute (Proc. 1395/2025 art. 2(15), new art. 50(3), law/et_proc1395_2025.txt: Category B gross-sales tax 2 % to 100,000; 3 % 100,001-500,000; 5 % to 1,000,000; 7 % to 1,500,000; 9 % below 2,000,000; whole-band rate on total gross; floor)
#guard nonZeroDues m26 "{\"id\":\"o4c_b87654\",\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2026,\"household\":{\"id\":\"o4c_b87654\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":0,\"selfEmployment\":87654,\"etCategoryBEligible\":true,\"etCategoryBGrossSales\":87654}]}}" == [1753]  -- 87654 x rate = 1753
#guard nonZeroDues m26 "{\"id\":\"o4c_b123457\",\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2026,\"household\":{\"id\":\"o4c_b123457\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":0,\"selfEmployment\":123457,\"etCategoryBEligible\":true,\"etCategoryBGrossSales\":123457}]}}" == [3703]  -- 123457 x rate = 3703
#guard nonZeroDues m26 "{\"id\":\"o4c_b765433\",\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2026,\"household\":{\"id\":\"o4c_b765433\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":0,\"selfEmployment\":765433,\"etCategoryBEligible\":true,\"etCategoryBGrossSales\":765433}]}}" == [38271]  -- 765433 x rate = 38271
#guard nonZeroDues m26 "{\"id\":\"o4c_b1234567\",\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2026,\"household\":{\"id\":\"o4c_b1234567\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":0,\"selfEmployment\":1234567,\"etCategoryBEligible\":true,\"etCategoryBGrossSales\":1234567}]}}" == [86419]  -- 1234567 x rate = 86419
#guard nonZeroDues m26 "{\"id\":\"o4c_b1876543\",\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2026,\"household\":{\"id\":\"o4c_b1876543\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":0,\"selfEmployment\":1876543,\"etCategoryBEligible\":true,\"etCategoryBGrossSales\":1876543}]}}" == [168888]  -- 1876543 x rate = 168888
#guard nonZeroDues m26 "{\"id\":\"o4c_b100000\",\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2026,\"household\":{\"id\":\"o4c_b100000\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":0,\"selfEmployment\":100000,\"etCategoryBEligible\":true,\"etCategoryBGrossSales\":100000}]}}" == [2000]  -- 100000 x rate = 2000
#guard nonZeroDues m26 "{\"id\":\"o4c_b100001\",\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2026,\"household\":{\"id\":\"o4c_b100001\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":0,\"selfEmployment\":100001,\"etCategoryBEligible\":true,\"etCategoryBGrossSales\":100001}]}}" == [3000]  -- 100001 x rate = 3000
-- provenance: statute (same art. 50(3); two individual Category B taxpayers each taxed on own gross: 87654x2%=1753 + 765433x5%=38271 = 40024; 123457x3%=3703 + 1234567x7%=86419 = 90122; 1876543x9%=168888 + 1999999x9%=179999 = 348887)
#guard nonZeroDues m26 "{\"id\":\"o4c_p87654\",\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2026,\"household\":{\"id\":\"o4c_p87654\",\"year\":2026,\"married\":true,\"adults\":[{\"age\":40,\"wages\":0,\"selfEmployment\":87654,\"etCategoryBEligible\":true,\"etCategoryBGrossSales\":87654},{\"age\":38,\"wages\":0,\"selfEmployment\":765433,\"etCategoryBEligible\":true,\"etCategoryBGrossSales\":765433}]}}" == [40024]
#guard nonZeroDues m26 "{\"id\":\"o4c_p123457\",\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2026,\"household\":{\"id\":\"o4c_p123457\",\"year\":2026,\"married\":true,\"adults\":[{\"age\":40,\"wages\":0,\"selfEmployment\":123457,\"etCategoryBEligible\":true,\"etCategoryBGrossSales\":123457},{\"age\":38,\"wages\":0,\"selfEmployment\":1234567,\"etCategoryBEligible\":true,\"etCategoryBGrossSales\":1234567}]}}" == [90122]
#guard nonZeroDues m26 "{\"id\":\"o4c_p1876543\",\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2026,\"household\":{\"id\":\"o4c_p1876543\",\"year\":2026,\"married\":true,\"adults\":[{\"age\":40,\"wages\":0,\"selfEmployment\":1876543,\"etCategoryBEligible\":true,\"etCategoryBGrossSales\":1876543},{\"age\":38,\"wages\":0,\"selfEmployment\":1999999,\"etCategoryBEligible\":true,\"etCategoryBGrossSales\":1999999}]}}" == [348887]
-- provenance: statute (art. 50(1): Category B only below 2,000,000; at 2,000,000 Schedule C art. 19(2) annual bands: 3600+7200+9000+14400+35%x(2000000-168000)=675400; pair with 100000 and 2000000 is not a Category B pair: Schedule C 100000 = 3600+7200+25%x16000 = 14800, total 690200)
#guard nonZeroDues m26 "{\"id\":\"o4c_b2m\",\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2026,\"household\":{\"id\":\"o4c_b2m\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":0,\"selfEmployment\":2000000,\"etCategoryBEligible\":true,\"etCategoryBGrossSales\":2000000}]}}" == [675400]
#guard nonZeroDues m26 "{\"id\":\"o4c_p4\",\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2026,\"household\":{\"id\":\"o4c_p4\",\"year\":2026,\"married\":true,\"adults\":[{\"age\":40,\"wages\":0,\"selfEmployment\":100000,\"etCategoryBEligible\":true,\"etCategoryBGrossSales\":100000},{\"age\":38,\"wages\":0,\"selfEmployment\":2000000,\"etCategoryBEligible\":true,\"etCategoryBGrossSales\":2000000}]}}" == [690200]
-- provenance: statute (art. 50(3) first band flag only up to 100,000: 100000x2%=2000; 100001 falls to Schedule C: 3600+7200+25%x16001=14800.25 -> 14800)
#guard nonZeroDues m26 "{\"id\":\"o4c_f1\",\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2026,\"household\":{\"id\":\"o4c_f1\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":0,\"selfEmployment\":100000,\"etCategoryBFirstBandEligible\":true,\"etCategoryBGrossSales\":100000}]}}" == [2000]
#guard nonZeroDues m26 "{\"id\":\"o4c_f2\",\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2026,\"household\":{\"id\":\"o4c_f2\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":0,\"selfEmployment\":100001,\"etCategoryBFirstBandEligible\":true,\"etCategoryBGrossSales\":100001}]}}" == [14800]
-- provenance: statute (Proc. 1395/2025 art. 2(11), new art. 23(2): minimum tax 2.5 % of annual turnover: 1234567x2.5% = 30864.175 -> 30864)
#guard nonZeroDues m26 "{\"id\":\"o4c_mt\",\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2026,\"household\":{\"id\":\"o4c_mt\",\"year\":2026,\"etMinimumTaxEligible\":true,\"etMinimumTaxTurnover\":1234567,\"adults\":[{\"age\":40,\"wages\":0}]}}" == [30864]
-- provenance: statute (Proc. 1395/2025 new art. 61(3): cost adjusted by 30 % inflation, 15 % rate art. 61(2): 123457x1.3=160494; 765433-160494=604939; x15% = 90740.85 -> 90740)
#guard nonZeroDues m26 "{\"id\":\"o4c_cg\",\"schema\":\"global/2.0\",\"entity\":\"household\",\"year\":2026,\"date\":\"2026-08-07\",\"household\":{\"id\":\"o4c_cg\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":0}],\"capitalGains\":0,\"disposals\":[{\"kind\":\"listedShares\",\"person\":0,\"cost\":123457,\"proceeds\":765433,\"date\":\"2026-08-07\"}]}}" == [90740]

end EtGlobal.MF
