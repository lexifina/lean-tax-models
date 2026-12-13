import TwGlobal.Model
import TwGlobal.CxxConcepts
import TwGlobal.Y2026.Model
import TwGlobal.CxeConcepts
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# TW: statutory corrections to the household and company lines (cover/MF), 2025 and the 2026 key

* Company `dividendsReceived`: Taiwan: dividends a domestic profit-seeking enterprise receives from another domestic company are not counted in its taxable income (所得稅法 第42條 第1項).
* Declared qualifying domestic company disposals: IncomeBasicTaxAct12(1)(3)(1), RecognitionRules2-6 (2021 text through2026-06-08; revised2026-06-09), SecuritiesGain/LossAuditRules2-5. Four supplied qualification flags, matching valid transaction year, and the pre2026-06-09 property/capital condition are required. Recognition validity and registered age are supplied facts; no automatic approval or renewal.
Official sources: https://law.moj.gov.tw/LawClass/LawAll.aspx?pcode=G0340115 ; https://law.moj.gov.tw/LawClass/LawAll.aspx?pcode=G0340161 ; https://law.moj.gov.tw/LawClass/LawOldVer.aspx?pcode=G0340161&lnndate=20210414&lser=001 ; https://law.moj.gov.tw/LawClass/LawAll.aspx?pcode=G0340117 . Dates, original quotations, SHA256 and limitations: owners/TW/LAW_NOTES.md. Owner generator input: owners/TW/amt_inputs/MF/work/cfg/tw.json.

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace TwGlobal.MF
open TaxKernel TaxKernel.Global Lean

def pct (bp x : Int) : Int := divR .down (bp * x) BP

/-- An adult's wages raised by `d` (the year's own PIT then taxes the amount at its scale). -/
def addWages (c : HouseholdLine) (i : Nat) (d : Int) : HouseholdLine :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with wages := a.wages + d } else a),
           raw := let as := TaxKernel.K.«adults».arr c.raw
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«wages».name (toJson (TaxKernel.K.«wages».int a + d)))) else c.raw }

/-- An adult's self-employment income raised by `d` (for models whose PIT taxes it at the scale). -/
def addSE (c : HouseholdLine) (i : Nat) (d : Int) : HouseholdLine :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with selfEmployment := a.selfEmployment + d } else a),
           raw := let as := TaxKernel.K.«adults».arr c.raw
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«selfEmployment».name (toJson (TaxKernel.K.«selfEmployment».int a + d)))) else c.raw }

/-- Income tax (the 1100 charges of the year's PIT line) with `prev ++ adds` added to the adults' wages, less with
`prev` alone: the amounts taxed at the scale on top of the income already there. -/
def stackedFrom (m : GlobalModel) (args : List String) (g : CanonGlobal) (fld : String) (prev adds : List (Nat × Int)) : Int :=
  if adds.all (·.2 == 0) then 0 else
  let add := fun (c : HouseholdLine) (p : Nat × Int) => if fld == "selfEmployment" then addSE c p.1 p.2 else addWages c p.1 p.2
  let c0 := prev.foldl add (m.route g)
  jsonIncomeTax (m.pit args (adds.foldl add c0)) - jsonIncomeTax (m.pit args c0)

/-- A household total split between the adults as the kernel splits investment income (half each for a couple). -/
def split (g : CanonGlobal) (x : Int) : List (Nat × Int) :=
  if 2 ≤ g.household.adults.length then [(0, half1 (pos x)), (1, half2 (pos x))] else [(0, pos x)]

/-- Each adult's self-employment income. -/
def seOf (g : CanonGlobal) : List (Nat × Int) := g.household.adults.zipIdx.map fun (a, i) => (i, pos a.selfEmployment)

/-- Who pays a household aggregate (`incomePayers.<k>.payer`: bank, company, government, fund, individual, other;
"" when not given). -/
def payerOf (g : CanonGlobal) (k : String) : String :=
  match g.raw.getObjVal? TaxKernel.K.«incomePayers».name with
  | .ok o => (match o.getObjVal? k with
      | .ok f => (match f.getObjVal? TaxKernel.K.«payer».name with | .ok (.str s) => s | _ => "")
      | _ => "")
  | _ => ""

/-- The aggregate is paid by someone other than a bank or the government (a company, an individual, a fund). -/
def otherPayer (g : CanonGlobal) (k : String) : Bool :=
  let p := payerOf g k
  p == "company" || p == "individual" || p == "fund" || p == "other"

/-- The year's own family of that name run on a household aggregate as one more `incomes` record of the kind: the
charges of that record (rates, bands and dates as the family applies them), booked under `event`. -/
def viaRecord (m : GlobalModel) (args : List String) (g : CanonGlobal) (name : String) (k : IncomeKind) (x : Int)
    (event : String) : List Charge :=
  if x ≤ 0 then [] else
  match m.families.find? (·.name == name) with
  | none => []
  | some f =>
    let n := g.incomes.length
    let g' : CanonGlobal := { g with incomes := g.incomes ++ [{ kind := k, amount := x }] }
    -- L057 (reviewer D10): the record's charges by the index the making rule tags (`Charge.record`), not by the event text
    ((f.run args g' []).filter (fun c => c.record == some n)).map fun c => { c with event := event, record := none }

set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let h := g.household
  (if (m.year == 2025) then (-- IncomeBasicTaxAct12(1)(3)(1): 「國內高風險新創事業公司」,
  -- 「交易時該公司設立未滿五年者，免予計入」; RecognitionRules2-6.
  -- Before2026-06-09: 「房屋、土地時價合計不得超過其實收資本額百分之五十」.
  -- The2026-06-09 rules remove that property condition; prior recognition must remain valid.
  -- SecuritiesGain/LossAuditRules2 excludes qualifying records from both gains and losses.
  let rawDisposals := TaxKernel.K.«disposals».arr g.raw;
  let gs := isum ((g.disposals.zipIdx.filter (fun (d, i) =>
    let fact := (rawDisposals[i]?).getD Json.null;
    let date := TaxKernel.K.«twTransactionDate».str fact;
    let validDate := match date.splitOn "-" with
      | [ys, ms, ds] =>
        let month := ms.toNat?.getD 0;
        let day := ds.toNat?.getD 0;
        let days : List Nat := [31,28,31,30,31,30,31,31,30,31,30,31];
        ys == (toString m.year) && ms.length == 2 && ds.length == 2 && month >= 1 && month <= 12 &&
          day >= 1 && day <= (days[month-1]?).getD 0
      | _ => false;
    let propertyCondition := dateKey date >= 20260609 ||
      (TaxKernel.K.«twIssuerPaidUpCapital».int fact (-1) >= 0 &&
       TaxKernel.K.«twIssuerDomesticPropertyValue».int fact (-1) >= 0 &&
       2 * TaxKernel.K.«twIssuerDomesticPropertyValue».int fact (-1) <= TaxKernel.K.«twIssuerPaidUpCapital».int fact (-1));
    let qualified := validDate && propertyCondition &&
      TaxKernel.K.«twDomesticIssuer».bool fact false && TaxKernel.K.«twIssuerUnderFiveYears».bool fact false &&
      TaxKernel.K.«twValidPriorStartupRecognition».bool fact false && TaxKernel.K.«twStartupConditionsSatisfied».bool fact false;
    d.kind == .unlistedShares && !qualified)).map (fun (d, _) => d.gain));
  if gs ≤ 0 then [] else
  let det := (match (m.pit args (m.route g)).getObjVal? TaxKernel.K.«detail».name with | .ok d => d | _ => Json.null);
  let t := TaxKernel.K.«taxBeforeCredits».int det;
  let meth := TaxKernel.K.«method».str det;
  if TaxKernel.K.«returns».int det != 1 || !(meth.startsWith "combined") || meth.endsWith "dividend28" then [] else
  let ni := ((List.range 42).foldl (fun (b : Int × Int) _ => let mid := (b.1 + b.2) / 2; if TwTax.taxOn mid < t then (mid, b.2) else (b.1, mid)) ((0 : Int), (1000000000000 : Int))).2;
  let bt := pct 2000 (pos (ni + gs - 7500000));
  if t < bt then [flatCharge .pit "基本稅額超過一般所得稅額之差額 (未上市櫃股票交易所得)" (bt - t) (event := "disposals") (onDisposal := true) (statute := "所得基本稅額條例 第12條第1項第3款 (未上市櫃股票交易所得計入基本所得額), 第13條第1項 ((基本所得額 - 750萬元) x 20 %, 超過一般所得稅額之差額); 114年度扣除金額 750萬元: etax.nat.gov.tw 個人所得基本稅額 (115-04-27)")] else []) else [])
  ++ (if (m.year == 2026) then (-- IncomeBasicTaxAct12(1)(3)(1): 「國內高風險新創事業公司」,
  -- 「交易時該公司設立未滿五年者，免予計入」; RecognitionRules2-6.
  -- Before2026-06-09: 「房屋、土地時價合計不得超過其實收資本額百分之五十」.
  -- The2026-06-09 rules remove that property condition; prior recognition must remain valid.
  -- SecuritiesGain/LossAuditRules2 excludes qualifying records from both gains and losses.
  let rawDisposals := TaxKernel.K.«disposals».arr g.raw;
  let gs := isum ((g.disposals.zipIdx.filter (fun (d, i) =>
    let fact := (rawDisposals[i]?).getD Json.null;
    let date := TaxKernel.K.«twTransactionDate».str fact;
    let validDate := match date.splitOn "-" with
      | [ys, ms, ds] =>
        let month := ms.toNat?.getD 0;
        let day := ds.toNat?.getD 0;
        let days : List Nat := [31,28,31,30,31,30,31,31,30,31,30,31];
        ys == (toString m.year) && ms.length == 2 && ds.length == 2 && month >= 1 && month <= 12 &&
          day >= 1 && day <= (days[month-1]?).getD 0
      | _ => false;
    let propertyCondition := dateKey date >= 20260609 ||
      (TaxKernel.K.«twIssuerPaidUpCapital».int fact (-1) >= 0 &&
       TaxKernel.K.«twIssuerDomesticPropertyValue».int fact (-1) >= 0 &&
       2 * TaxKernel.K.«twIssuerDomesticPropertyValue».int fact (-1) <= TaxKernel.K.«twIssuerPaidUpCapital».int fact (-1));
    let qualified := validDate && propertyCondition &&
      TaxKernel.K.«twDomesticIssuer».bool fact false && TaxKernel.K.«twIssuerUnderFiveYears».bool fact false &&
      TaxKernel.K.«twValidPriorStartupRecognition».bool fact false && TaxKernel.K.«twStartupConditionsSatisfied».bool fact false;
    d.kind == .unlistedShares && !qualified)).map (fun (d, _) => d.gain));
  if gs ≤ 0 then [] else
  let det := (match (m.pit args (m.route g)).getObjVal? TaxKernel.K.«detail».name with | .ok d => d | _ => Json.null);
  let t := TaxKernel.K.«taxBeforeCredits».int det;
  let meth := TaxKernel.K.«method».str det;
  if TaxKernel.K.«returns».int det != 1 || !(meth.startsWith "combined") || meth.endsWith "dividend28" then [] else
  let ni := ((List.range 42).foldl (fun (b : Int × Int) _ => let mid := (b.1 + b.2) / 2; if TwTax26.taxOn mid < t then (mid, b.2) else (b.1, mid)) ((0 : Int), (1000000000000 : Int))).2;
  let bt := pct 2000 (pos (ni + gs - 7500000));
  if t < bt then [flatCharge .pit "基本稅額超過一般所得稅額之差額 (未上市櫃股票交易所得)" (bt - t) (event := "disposals") (onDisposal := true) (statute := "所得基本稅額條例 第12條第1項第3款 (未上市櫃股票交易所得計入基本所得額), 第13條第1項 ((基本所得額 - 750萬元) x 20 %, 超過一般所得稅額之差額); 115年度扣除金額 750萬元: 財政部公告 台財稅字第11404664830號 (114-11-19)")] else []) else [])

/-- Dividends a company receives that the statute leaves out of its taxable profit (participation or intercorporate
dividend rule; see the module doc). `company.foreignDividendsReceived`: the part of `dividendsReceived` paid by
non-resident companies, outside the domestic rule (absent: 0). -/
def exemptDivs (m : GlobalModel) (g : CanonGlobal) : Int :=
  let co := g.company
  let dom := pos (co.dividendsReceived - pos (TaxKernel.K.«foreignDividendsReceived».int (match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Json.null) 0))
  min (pos co.dividendsReceived) ((if true && decide (0 ≤ g.company.participationBp) then pct 10000 dom else 0))

def dropDivs (g : CanonGlobal) (ex : Int) : CanonGlobal :=
  let co := g.company
  let co' : Company := { co with profit := co.profit - ex, dividendsReceived := co.dividendsReceived - ex }
  { g with company := co' }

/-- The corporate income tax families see the company with the exempt dividends taken out of profit. -/
def wrapCit (m : GlobalModel) (f : Family) : Family :=
  if f.covers.any (· == .cit) then
    { f with run := fun a g p =>
        let ex := if g.entity == .company then exemptDivs m g else 0
        if ex ≤ 0 then f.run a g p else f.run a (dropDivs g ex) p }
  else f

set_option linter.unusedVariables false in
def coCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else []

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", covers := [],
     run := fun args g _ => charges m args g ++ coCharges m args g }

/-- MF4: `incomes[]` records of the kinds no family of this model reads (interest, rent) are the household's
aggregates for the income tax (the composer lands such income as aggregates for this model; a line given records directly
was taxed 0 on them). -/
def foldRecords (ks : List IncomeKind) (g : CanonGlobal) (c : HouseholdLine) : HouseholdLine :=
  let s (k : IncomeKind) : Int := if ks.contains k then isum ((g.incomes.filter (·.kind == k)).map (·.amount)) else 0
  let i := s .interest
  let d := s .dividend
  let r := s .rent
  if i == 0 && d == 0 && r == 0 then c else
  { c with interest := c.interest + i, dividends := c.dividends + d, rentalIncome := c.rentalIncome + r,
           raw := ((c.raw.setObjVal! TaxKernel.K.«interest».name (toJson (c.interest + i))).setObjVal! TaxKernel.K.«dividends».name
             (toJson (c.dividends + d))).setObjVal! TaxKernel.K.«rentalIncome».name (toJson (c.rentalIncome + r)) }

def withMF (m : GlobalModel) : GlobalModel := { m with route := fun g => foldRecords [.interest, .rent] g (m.route g), families := m.families.map (wrapCit m) ++ [family m] }

-- base: TwGlobal.dated
def before : DatedModel := TwGlobal.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end TwGlobal.MF
