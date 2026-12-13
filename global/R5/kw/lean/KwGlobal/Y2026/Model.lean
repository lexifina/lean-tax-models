import KwGlobal.Model
import TaxKernel.Keys

/-!
# Kuwait: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/kw.json` (pass 3: every entry unknown) and `y2026/c2025/kw.json` entry 3 (research J: NLST). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `owners/KW/work/kw26_warning_cfg.json`, with formatting restored by `owners/KW/work/kw26_warning_generate.py`.

## Child allowance and PIFSS insured-salary inclusion (2026)
* Law No. 19 of 2000 on Supporting National Manpower and Encouraging Them to Work in Non-Governmental Bodies
  (Official Gazette Al-Kuwait Al-Youm No. 463, 21/05/2000), art. 3 (as amended by Law No. 32 of 2003):
  «تؤدي الحكومة للمواطنين اصحاب المهن والحرف ولمن يعملون في جميع الجهات علاوة اجتماعية وعلاوة اولاد ويصدر مجلس
  الوزراء بناء على اقتراح المجلس القرارات المنظمة لذلك وتحدد هذه القرارات قيمة كل من العلاوتين المذكورتين وشروط
  استحقاقها والمهن والحرف والاعمال والجهات التي تنطبق عليه و المدة التي تستمر الحكومة خلالها في تأديتها ، على ان
  تكون علاوة الاولاد خمسين دينارا عن كل ولد وحتى الولد السابع.»
  Official source: Kuwait Ministry of Finance (`https://www.mof.gov.kw/Desicions/Decree/PDF/LawNo19Of2000NationalLabor.pdf`,
  Last-Modified Sun, 27 Sep 2026 06:27:29 GMT, footer 15/09/2026, SHA-256
  `13a588a04586f1ac6dc516811665f9b2cc8af9c896b52d8345a9bd52a6b5a2f4`).
  Amount: KD 50/month (KD 600/year) per child up to 7 children (max KD 350/month = KD 4,200/year).
* Social Insurance Law (Amiri Order by Law No. 61 of 1976), art. 1(m)(1)-(2) (as amended by Law No. 1 of 2003),
  and Explanatory Memorandum to Law No. 1 of 2003:
  - Art. 1(m)(1): «بالنسبة للمؤمن عليهم العاملين في القطاع الحكومي: هو المرتب الأساسي مضافا إليه العلاوة الاجتماعية
    بما في ذلك العلاوة المقررة عن الأولاد.»
  - Art. 1(m)(2): «وتعتبر في حكم المرتب العلاوة الاجتماعية وعلاوة الأولاد المقررتان استنادا لأحكام القانون رقم (19)
    لسنة 2000 في شأن دعم العمالة الوطنية وتشجيعها للعمل في الجهات غير الحكومية.»
  - Explanatory Memorandum to Law No. 1 of 2003 (pp. 195-196): «ومؤدى ذلك أن يتحمل كل من المؤمن عليه وصاحب العمل
    بالحصة المقررة في الاشتراك عن هاتين العلاوتين كما تتحمل الخزانة العامة بما نسبته 10% عنهما وهو ما يمثل مساهمتها
    المحددة في تمويل النظام.»
  Official source: PIFSS Legislative Guide Book 1 (`https://www.pifss.gov.kw/LegislativeGuide/`, 16 September 2021,
  pp. 18, 195-196, SHA-256 `e7aa4de59fddf7d3c1682f3c233706227d74d626ad9baa8c3411013b6e0da7ba`).
  Carried forward to 2026; later PIFSS ministerial decisions unread (`pifss.gov.kw` returns HTTP 401).

Provision conditions:
1. Kuwaiti citizen (`للمواطنين`): modelled via `nationality == "national"` (default `"national"`).
2. Working in any sector or holding a profession/trade (`اصحاب المهن والحرف ولمن يعملون في جميع الجهات`): modelled
   via `adults.any (fun a => a.wages > 0 || a.selfEmployment > 0)`.
3. Statutory cap of 7 children (`وحتى الولد السابع`): modelled (`min c.children.length 7`).
4. Inclusion in PIFSS insured salary for employee (2100) and employer (2200) contributions subject to statutory
   ceilings (basic KD 18,000/yr, supplementary KD 15,000/yr, combined cap KD 33,000/yr): modelled; the household
   child allowance is added once to the highest-wage employee adult (preserving household symmetry and continuity).
5. Council of Ministers implementing conditions (age/student/marriage limits, parent priority, disabled child
   exceptions) and the separate social allowance (`العلاوة الاجتماعية`, which depends on marital status and
   academic/job grade): not modelled.
6. Pensioner child increase under Law No. 25 of 2001 art. 6 (children born after end of contribution): not modelled.

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).

L057 (reviewer D12 2026-12-12): 1 arm(s) whose every tax-prefix drop was vacuous are `.same` again: each dropped tax is made at one site, in a def the arm's 2025 family does not reach (agentD12/vac3.py R1-R6), so the filter kept every charge and `Family.reuse` cites the evidence exactly as the arm did.
-/

namespace KwGlobal.Y2026
open TaxKernel TaxKernel.Global

/-- Law No. 19 of 2000 art. 3 (as amended by Law No. 32 of 2003): KD 50 per child per month (KD 600/year). -/
def childAllowanceRate : Int := 50 * 12

/-- Law No. 19 of 2000 art. 3 (as amended by Law No. 32 of 2003): capped at 7 children. -/
def childAllowanceCap : Nat := 7

/-- Law No. 19 of 2000 art. 3 cash child allowance (`علاوة الأولاد`) for Kuwaiti working households. -/
def childAllowanceFor (nat : String) (c : HouseholdLine) : Int :=
  if nat != "national" then 0
  else if !(c.adults.any fun a => a.wages > 0 || a.selfEmployment > 0) then 0
  else Int.ofNat (min c.children.length childAllowanceCap) * childAllowanceRate

/-- Index of the highest-wage employee adult (`wages > 0`), if any. Adding the single household child
    allowance to this adult preserves symmetry under spouse ordering and continuity across wage steps. -/
def primaryWageIdx (adults : List Adult) : Option Nat :=
  (adults.zipIdx.foldl (fun best (a, i) =>
    if a.wages ≤ 0 then best
    else match best with
      | none => some (a.wages, i)
      | some (bw, _) => if a.wages > bw then some (a.wages, i) else best) none).map (·.2)

/-- Adult wages with the Law 19/2000 child allowance added to the insured salary of one working employee
    (SIL 61/1976 art. 1(m)(2), as amended by Law 1/2003). -/
def insuredWages (nat : String) (c : HouseholdLine) : List (Int × Nat) :=
  let ca := childAllowanceFor nat c
  let pidx := primaryWageIdx c.adults
  c.adults.zipIdx.map fun (a, i) =>
    let w := if a.wages > 0 && pidx == some i then a.wages + ca else a.wages
    (w, i)

def out26 (c : HouseholdLine) : Out :=
  let nat := KwTax.nationality c
  let ca := childAllowanceFor nat c
  let ws := if nat = "national" then (insuredWages nat c).map (·.1) else []
  let b := sumInts (ws.map KwTax.basic)
  let i := sumInts (ws.map KwTax.increaseFund)
  let r := sumInts (ws.map KwTax.reward)
  let s := sumInts (ws.map KwTax.supplementary)
  let u := sumInts (ws.map KwTax.unemployment)
  let uns :=
    (if nat = "national" ∧ c.adults.any (fun a => a.wages > 0) then
      ["ceilings and rates from the PIFSS consolidation of September 2021: later ministerial decisions not checked"] else [])
    ++ (if nat = "national" ∧ c.children.length > 0 ∧ c.adults.any (fun a => a.wages > 0 || a.selfEmployment > 0) then
      ["Law 19/2000 art. 3 child allowance: Council of Ministers implementing conditions (age, student/marital status, parent priority, disability exceptions) and the separate social allowance are not modelled"] else [])
    ++ (if nat = "gcc" then ["GCC national: contributions follow the home state's law, not modelled"] else [])
    ++ KwTax.selfEmploymentUnsupported c
  Out.make c "KW" "KWD" 0 (employeeSocial := b + i + r + s + u) (benefits := ca)
    (detail := [
      Out.d "basicInsurance" b,
      Out.d "pensionIncreaseFund" i,
      Out.d "endOfContributionReward" r,
      Out.d "supplementaryInsurance" s,
      Out.d "unemploymentInsurance" u,
      Out.d "childAllowance" ca,
      Out.dStr "nationality" nat,
      Out.dStr "note" "no personal income tax on individuals; Kuwaiti workers: Law 19/2000 art. 3 (Law 32/2003) child allowance KD 50/month up to 7 children; SIL 61/1976 art. 1(m)(2) (Law 1/2003) includes child allowance in PIFSS insured salary; rates per SIL art. 11, Law 25/2001, Law 110/2014, DL 128/1992, DL 101/2013"])
    (unsupported := uns)

def country26 : Country :=
  { KwTax.country with year := "2026", compute := out26, computeWith := fun _ c => out26 c }

def pitEvidence26 : String :=
  "No personal income tax; Kuwaiti workers receive Law 19/2000 art. 3 (Law 32/2003) child allowance (KD 50/month, cap 7 children; MoF copy 15/09/2026); SIL 61/1976 art. 1(m)(2) (Law 1/2003) includes child allowance in PIFSS insured salary; employee PIFSS rates (5 + 2.5 + 2.5 % to KD 1,500/mo, 5 + 2.5 % on next KD 1,250/mo, 0.5 % to KD 2,750/mo) carried from PIFSS book 1 (16 Sep 2021)"

def social26 : Family :=
  { name := "2200 PIFSS employer contributions", covers := [.sscEmployer],
    run := fun _ g _ =>
      let nat := KwGlobal.nationalityKw g
      if g.entity == .company || nat != "national" then [] else
      let ca := childAllowanceFor nat g.household
      let pidx := primaryWageIdx g.household.adults
      (g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, i) =>
        let w := if pidx == some i then a.wages + ca else a.wages
        charge .sscEmployer "اشتراكات التأمينات الاجتماعية (صاحب العمل)" w
          (fun base => min (pos base) KwGlobal.kwCap)
          (fun b => divR .down (1150 * b) BP)
          (event := s!"adult {i + 1}") (level := .social) (bearer := .employer)
          (statute := "PIFSS employer contribution 11.5 %: Law 61/1976 art. 11(b) 10 % (KD 1,500); DL 128/1992 art. 4(b) 10 % (next KD 1,250); Law 25/2001 art. 8 table 1 % on basic plus supplementary salary; Law 101/2013 art. 3 0.5 % on those salaries; SIL art. 1(m)(2) (Law 1/2003) and Explanatory Memorandum include Law 19/2000 art. 3 (Law 32/2003) child allowance in insured salary. PIFSS official book 1, 16 September 2021, pp. 18, 23, 119, 195-196, 292, 312; MoF Law 19/2000 copy 15/09/2026; later PIFSS amendment history unread for 2026.") }

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((KwGlobal.model.families.filter fun f => ["1200 ضريبة دعم العمالة الوطنية"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["الزكاة ومساهمة الشركات (القانون 46 لسنة 2006)", "ضريبة الدخل", "Customs import duty (applied tariff, WTO IDB 2025)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def y26StaticRaw (j : Lean.Json) : Lean.Json :=
  match Lean.Json.parse ((j.compress.replace "\"year\":2026" "\"year\":2025").replace "\"date\":\"2026-" "\"date\":\"2025-") with
  | .ok r => r
  | .error _ => j

def y26StaticInput (g : CanonGlobal) : CanonGlobal :=
  { g with year := 2025, raw := y26StaticRaw g.raw, household := { g.household with year := 2025, raw := y26StaticRaw g.household.raw } }

def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 ضريبة دعم العمالة الوطنية" => .same "MoF executive rules of Law 19/2000 served unchanged on 22.11.2026 (sha256 identical to the 25.6.2025 copy), no amending act found; DL 157/2024 DMTT carve-out unchanged (research J, c2025/kw.json entry 3, grade B)"
  | "1200 الزكاة ومساهمة الشركات المساهمة" =>
    .same "PwC Kuwait (Last reviewed 22.7.2026) taxes on corporate income: zakat on all publicly traded and closed Kuwaiti shareholding companies at 1 % of net profits (Law 46/2006). (Reviewer R13; builder B13, B)"
  | "1200 ضريبة الدخل على الهيئات المؤسسة" =>
    .same "Law 2/2008 art. 1 and Executive Regulations art. 2: corporate activity and income in Kuwait, irrespective of legal form, partners or place of establishment. MoF held 2008 scope carried to 2026; later scope amendments and nationality exemptions unread. Existing 15 % rate and DL 157/2024 group exception retained; no current-year rate change is certified by this scope reading."
  | "2200 PIFSS employer contributions" => .replace [social26]
  | "5123 customs import duty (WTO IDB 2025)" => .rework (fun f =>
      { f with run := fun a g p => (f.run a (y26StaticInput g) p).map fun ch =>
          { ch with statute := ch.statute ++ "; carried forward, 2026 unverified; excluded2025 family retained with2025 calendar input" } })
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => (country26.computeWith args c).toJson) pitEvidence26,
    families := familyYear,
    absent := [],
    notes := ["Kuwait 2026: kernel 2.10.0 dated model; family statuses in KwGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    -- DL 157/2024 issuing art. 1: "واعتبارا من هذه الفترات الضريبية، لا يسري عليها" ordinary tax laws.
    -- Retain corporate scope, self-employment, and employer-insurance modelling limits.
    -- PIFSS official guide (2021-09-16), SIL 61/1976 art. 11(b), DL 128/1992 art. 4(b),
    -- Law 25/2001 art. 8, DL 101/2013 art. 3: later amendment history remains unread.
    -- socialUnsupported already includes selfEmploymentUnsupported.
    unsupported := fun args g =>
      KwGlobal.socialUnsupported g ++ KwGlobal.corporateUnsupported g ++ droppedNotes args g }

/-- Real estate registration fee on a sale (2 Dec 2026; the statute read 3 Dec 2026 in the Ministry of Justice's
compilation of legislation, moj.gov.kw). Decree No. 5 of 1959 promulgating the Real Estate Registration Law,
art. 58 as amended by Law No. 30 of 1982, table of fees: sale (البيع): «%٢/١ من قيمة العقار», one half of one per
cent of the value of the property; a sale of bare ownership or of the usufruct alone one quarter of one per cent.
The Ministry's current procedure page states the same («Sales fee 0.5%»). Civil Code (Decree-Law No. 67 of 1980)
art. 507 puts the registration fees of a sale on the buyer unless agreement or custom says otherwise (that article
was read in a copy whose font does not extract cleanly). The base here is the price. Not applied: the quarter
rate for bare ownership or usufruct, the fixed KD 10 of art. 58 bis for government housing plots, the exemptions
of art. 61. The official gazette after 2011 was not reachable; the Ministry's list of laws shows no later change
of the table. -/
def registrationFee26 : Family :=
  { name := "4400 Real estate registration fee", covers := [.transactions],
    run := fun _ g _ =>
      g.purchases.zipIdx.filterMap fun (p, i) =>
        if !p.kind.isRealEstate then none else
        let fee := divR .down (5 * p.price) 1000
        if fee ≤ 0 then none else
        some (flatCharge .transactions "Real estate registration fee (0.5 %)" fee (event := s!"purchase {i + 1}") (base := p.price)
          (statute := "Decree No. 5 of 1959 (Real Estate Registration Law) art. 58 as amended by Law No. 30 of 1982: 0.5 % of the value of the property on a sale; Civil Code art. 507: on the buyer")) }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((registrationFee26.run [] { id := "h", household := { id := "h" }, purchases := [{ kind := .home, price := 200000 }] } []).map (·.due)) == [1000]

-- Child allowance and PIFSS inclusion guards (2026)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (out26 { id := "c0", adults := [{ wages := 12000 }], children := [] }).benefits == 0
#guard (out26 { id := "c0", adults := [{ wages := 12000 }], children := [] }).employeeSocial == 1260
#guard (out26 { id := "c2", adults := [{ wages := 12000 }], children := [{ age := 5 }, { age := 8 }] }).benefits == 1200
#guard (out26 { id := "c2", adults := [{ wages := 12000 }], children := [{ age := 5 }, { age := 8 }] }).employeeSocial == 1386
#guard (out26 { id := "c2", adults := [{ wages := 12000 }], children := [{ age := 5 }, { age := 8 }] }).net 12000 == 11814
#guard ((social26.run [] { id := "c2", household := { id := "c2", adults := [{ wages := 12000 }], children := [{ age := 5 }, { age := 8 }] } } []).map (·.due)) == [1518]
#guard (out26 { id := "c7", adults := [{ wages := 12000 }], children := List.replicate 7 { age := 5 } }).benefits == 4200
#guard (out26 { id := "c8", adults := [{ wages := 12000 }], children := List.replicate 8 { age := 5 } }).benefits == 4200
#guard (out26 { id := "c8", adults := [{ wages := 12000 }], children := List.replicate 8 { age := 5 } }).employeeSocial == 1701
#guard ((social26.run [] { id := "c8", household := { id := "c8", adults := [{ wages := 12000 }], children := List.replicate 8 { age := 5 } } } []).map (·.due)) == [1863]
#guard (out26 { id := "hi", adults := [{ wages := 33000 }], children := [{ age := 5 }, { age := 8 }] }).employeeSocial == 3090
#guard ((social26.run [] { id := "hi", household := { id := "hi", adults := [{ wages := 33000 }], children := [{ age := 5 }, { age := 8 }] } } []).map (·.due)) == [3795]
#guard (out26 { id := "zero", adults := [{ wages := 0 }], children := [{ age := 5 }] }).benefits == 0
#guard (out26 { id := "se", adults := [{ selfEmployment := 12000 }], children := [{ age := 5 }, { age := 8 }] }).benefits == 1200
#guard (out26 { id := "se", adults := [{ selfEmployment := 12000 }], children := [{ age := 5 }, { age := 8 }] }).employeeSocial == 0
#guard (out26 { id := "s1", adults := [{ wages := 12000 }, { wages := 20000 }], children := [{ age := 5 }, { age := 8 }] }).employeeSocial ==
       (out26 { id := "s2", adults := [{ wages := 20000 }, { wages := 12000 }], children := [{ age := 5 }, { age := 8 }] }).employeeSocial
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sumInts ((social26.run [] { id := "s1", household := { id := "s1", adults := [{ wages := 12000 }, { wages := 20000 }], children := [{ age := 5 }, { age := 8 }] } } []).map (·.due)) ==
       sumInts ((social26.run [] { id := "s2", household := { id := "s2", adults := [{ wages := 20000 }, { wages := 12000 }], children := [{ age := 5 }, { age := 8 }] } } []).map (·.due))

def model : GlobalModel :=
  { KwGlobal.model.forYear plan with
    families := (KwGlobal.model.forYear plan).families ++ [registrationFee26] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (KwGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026
#guard (model.computeGlobal [] { id := "g2", household := { id := "g2", adults := [{ wages := 12000 }], children := [{ age := 5 }, { age := 8 }] } }).benefits == 1200
#guard ((model.computeGlobal [] { id := "g2", household := { id := "g2", adults := [{ wages := 12000 }], children := [{ age := 5 }, { age := 8 }] } }).pit.getObjValD TaxKernel.K.«employeeSocial».name) == Lean.toJson (1386 : Int)

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["5123 customs import duty (WTO IDB 2025)"].all fun n => (KwGlobal.model.families.filter (·.name == n)).length == 1
end KwGlobal.Y2026

namespace KwGlobal
open TaxKernel TaxKernel.Global

/-- Kuwait with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem dated_base : dated.base = model := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard modelledYears dated.forYear == [2025, 2026]

end KwGlobal
