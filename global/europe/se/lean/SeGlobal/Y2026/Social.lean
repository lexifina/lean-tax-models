import SeGlobal.Social
import TaxKernel.Keys
import TaxKernel.WellFormed

/-!
# SE 2026: arbetsgivaravgifter (2200) and allmän löneavgift (3000) (builder 2, y2026 S3)

Source: research `y2026/research/se.json` entries 13-14 (sweden-law HEAD and övergångsbestämmelser) and
RESEARCH_ERRATA 2026-11-22: Socialavgiftslagen 2 kap. 26 § 18,80 % (Lag 2025:1362; 2025: 19,80 %) and lag (1994:1920)
om allmän löneavgift 3 § 12,62 % (Lag 2025:1360; 2025: 11,62 %), both from 2026-01-01. The total (31,42 %) is
unchanged; only the split between 2200 and 3000 moves. The young-person reductions stay unmodelled (flagged).
-/

namespace SeGlobal.Y2026.Social
open TaxKernel TaxKernel.Global SeGlobal.Social

def c0_26 : Contribution := { c0 with sched := Schedule.flat 1880 }

-- provenance: property (well-formedness of the parameter record)
theorem c0_26_valid : TaxKernel.Contribution.wf c0_26 = true := by decide
def c1_26 : Contribution := { c1 with sched := Schedule.flat 1262 }

-- provenance: property (well-formedness of the parameter record)
theorem c1_26_valid : TaxKernel.Contribution.wf c1_26 = true := by decide

def contribs26 : List (Contribution × Oecd × String) :=
  [(c0_26, .sscEmployer, "Socialavgiftslagen (2000:980) 2 kap. 26 §: 18,80 procent (Lag 2025:1362, from 2026-01-01)"),
   (c1_26, .payroll, "Lag (1994:1920) om allmän löneavgift 3 §: 12,62 procent (Lag 2025:1360, from 2026-01-01)")]

/-! nc1 statutory profile: SAL2000:980 2kap14/26/27, transition2000:980
point5; LAL1994:1920 1/3ss. Official riksdagen current text fetched26Nov2026,
SAL SHA256905660e655f53a4cc142e418f10f32c7cd158b68b8b2bf65ef55cd2fe9e2963c,
LAL SHA2564c6a2a827d941e1651af031e94e9a7adec81277848f8f78c3d63d1b039209d9e.
https://www.riksdagen.se/sv/dokument-och-lagar/dokument/svensk-forfattningssamling/socialavgiftslag-2000980_sfs-2000-980/
https://www.riksdagen.se/sv/dokument-och-lagar/dokument/svensk-forfattningssamling/lag-19941920-om-allman-loneavgift_sfs-1994-1920/
SAL27: "vid årets ingång har fyllt67år ska bara ålderspensionsavgiften betalas";
SAL26: "ålderspensionsavgift 10,21 %". LAL1: "I underlaget ... ska dock inte ingå
... ersättning till sådana personer som avses i2kap.27§ socialavgiftslagen".
SAL14: "under året understigit1000kronor". Transitionpoint5: "född år1937
eller tidigare ... inga avgifter betalas". National rules, 2026.
The ordinary 18.80% +12.62% split stays unchanged above exemptions. 2025
retains its existing implementation. Attained age2026 gives birth year;
seEmployerBirthYear>0 explicitly states one birth year for all household adults.
Private-payer special cases, mixed employers and other reliefs stay unmodelled.
-/
def applicable26 (w birthYear : Int) : List (Contribution × Oecd × String) :=
  if w < 1000 || birthYear <= 1937 then [] else
  if birthYear <= 1958 then
    [({ c0_26 with sched := Schedule.flat 1021 }, .sscEmployer,
      "SAL2000:980 2kap26/27 and transitionpoint5; LAL1994:1920s1:2026 birth1938..1958 pension10.21%, payroll base excluded")]
  else contribs26

/-! Lag2026:100, issued2026-02-26, sections1/2 and commencement1-4.
Official held Riksdagen text read26Nov2026:
https://www.riksdagen.se/sv/dokument-och-lagar/dokument/svensk-forfattningssamling/lag-2026100-om-sarskild-berakning-av_sfs-2026-100/
HTML SHA256 a24c6fcdc9ddaddb6e5904508f2d044f442cc2fef941939133858bc12259bc16.
Section2: "vid årets ingång har fyllt 18 men inte 23 år";
"hela ålderspensionsavgiften men bara hälften av de övriga
arbetsgivaravgifterna och den allmänna löneavgiften";
"med två decimaler så att övriga decimaler faller bort";
"högst 25 000 kronor per kalendermånad". Commencement1/2:
"den 1 april 2026", "Lagen tillämpas inte på ersättning som har getts ut före ikraftträdandet".
SAL2kap26, each2026 component: "sjukförsäkringsavgift 3,55 %",
"föräldraförsäkringsavgift 2,00 %", "ålderspensionsavgift 10,21 %",
"efterlevandepensionsavgift 0,30 %", "arbetsmarknadsavgift 2,64 %",
"arbetsskadeavgift 0,10 %" (official SAL hash above).
Half/truncate each non-pension percentage gives1.77+1.00+0.15+1.32+0.05;
with pension10.21 the reduced2200 total is14.50%. LAL3 "12,62 procent"
halves to6.31% for3000. No reduction beforeApril or above25000/month.

seEmployerMonthlyWages is one12-integer array per household adult, January
throughDecember: actual ordinary taxable remuneration from the same payer,
including the statutory base qualifications, and must sum to annual wages.
Alternatively seEmployerUniformMonthlyWages=true declares equal pay in
all12months; annual wages must be divisible by12. Without monthly facts
an eligible young adult remains gradeC rather than an ordinary-rate estimate.
Company profile requires sePayrollBirthYear plus the corresponding uniform
monthly-pay declaration; mixed workforce/relief interactions remain unread.
Age at year-start and payment dates are modelled; monthly cap is modelled;
ordinary Swedish-insured base and one payer are declared input qualifications;
other reliefs/exempt remuneration are not modelled. National2026 rule only;
2025 source and behaviour unchanged. Annual whole-SEK output uses the existing
kernel integer truncation convention, not a new statutory rounding claim.
-/
def youthBirth26 (birthYear : Int) : Bool :=
  2003 ≤ birthYear && birthYear ≤ 2007

def householdBirth26 (g : CanonGlobal) (age : Nat) : Int :=
  -- Socialavgiftslagen (2000:980) 2 kap. 27 §: use the declared birth year when present.
  let householdYear := (g.household.int? "seEmployerBirthYear").getD 0
  let globalYear := (g.raw.getObjValAs? Int "seEmployerBirthYear").toOption.getD 0
  if householdYear > 0 then householdYear else if globalYear > 0 then globalYear else 2026 - (age : Int)

def uniformMonths (w : Int) (declared : Bool) : Option (List Int) :=
  if declared && 0 ≤ w && w % 12 == 0 then some (List.replicate 12 (w / 12)) else none

def householdMonths26 (g : CanonGlobal) (i : Nat) (w : Int) : Option (List Int) :=
  let explicit := (g.household.raw.getObjValAs? (Array (Array Int)) "seEmployerMonthlyWages").toOption
  match (explicit >>= fun rows => rows[i]?) with
  | some months =>
    let ms := months.toList
    if ms.length == 12 && ms.all (fun m => 0 ≤ m) && ms.sum == w then some ms else none
  | none => uniformMonths w ((g.household.bool? "seEmployerUniformMonthlyWages").getD false)

def youthAmount26 (ordinary reduced : Int) (months : List Int) : Int :=
  (months.zipIdx.map fun (m, i) =>
    if i < 3 then m * ordinary else
      min m 25000 * reduced + max 0 (m - 25000) * ordinary).sum / 10000

def youthContribs26 : List (Contribution × Oecd × Int × String) :=
  [(c0_26, .sscEmployer, 1450,
     "Lag2026:100s2 and commencement1/2; SAL2kap26: Jan-Mar18.80%; Apr-Dec14.50% on first25000SEK/month and18.80% above"),
   (c1_26, .payroll, 631,
     "Lag2026:100s2 and commencement1/2; LAL3: Jan-Mar12.62%; Apr-Dec6.31% on first25000SEK/month and12.62% above")]

/-- Lag (2025:1334) om återbetalning av vissa avgifter till växa-företag (in force 1 January 2026). 1 §: refund of
arbetsgivaravgifter and allmän löneavgift on pay «till den första och andra personen som anställs i ett växa-företag»;
8 §: «Rätt till återbetalning gäller för arbetsgivaravgifter, med undantag för ålderspensionsavgiften, och för
löneavgift ...»; «endast avgifter som avser ersättning till den anställda upp till högst 35 000 kronor per
kalendermånad»; «de 24 första månaderna av anställningen». The household key vaxaStod (true) states that the
adult's employer is entitled to the refund for the whole year (the conditions of 3 to 9 §§ are the caller's);
the pay is taken as even over twelve months (35 000 x 12). The charges are shown net of the refund. -/
def vaxa26 (g : CanonGlobal) : Bool :=
  (g.household.bool? "vaxaStod").getD false || (g.raw.getObjValAs? Bool "vaxaStod").toOption == some true

/-- IL 11 kap. 22-23 §§, SAL (2000:980) 2 kap. 12 § 1, LAL (1994:1920) 1 § (2026):
25 % tax-free remuneration under Forskarskattenämnden expert-tax approval is also fee-exempt. -/
def expertApproved26 (g : CanonGlobal) (i : Nat) : Bool :=
  match g.household.raw.getObjVal? TaxKernel.K.«adults».name with
  | .ok (.arr arr) => match arr[i]? with
    | some j => (j.getObjValAs? Bool "seExpertTaxApproved").toOption == some true
    | none => false
  | _ => false

def householdCharges26 (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  g.household.adults.zipIdx.flatMap fun (a, i) =>
    let w0 := householdSscWage g i a.wages
    let w := if expertApproved26 g i then w0 * 75 / 100 else w0
    if w ≤ 0 then [] else
    -- Socialavgiftslagen (2000:980) 2 kap. 4 § 2: include declared eligible foreign remuneration.
    let birthYear := householdBirth26 g a.age
    if youthBirth26 birthYear && 1000 ≤ w then
      match householdMonths26 g i w with
      | none => []
      | some months => youthContribs26.map fun (c, o, reduced, st) =>
          charge o c.name w id
            (fun _ => youthAmount26 (if o == .sscEmployer then 1880 else 1262) reduced months)
            (event := s!"adult {i + 1}") (level := .social) (bearer := .employer) (statute := st)
    else if vaxa26 g && (applicable26 w birthYear).length == 2 then
      let part := min w 420000
      [charge .sscEmployer c0_26.name w id (fun x => c0_26.amount x - part * (1880 - 1021) / 10000)
         (event := s!"adult {i + 1}") (level := .social) (bearer := .employer)
         (statute := "Socialavgiftslagen 2 kap. 26 § (18,80 %); Lag (2025:1334) 7-8 §§: refund of the contributions other than the ålderspensionsavgift (10,21 %) on pay up to 35 000 kronor a month"),
       charge .payroll c1_26.name w id (fun x => c1_26.amount x - part * 1262 / 10000)
         (event := s!"adult {i + 1}") (level := .social) (bearer := .employer)
         (statute := "Lag (1994:1920) om allmän löneavgift 3 § (12,62 %); Lag (2025:1334) 7-8 §§: refund on pay up to 35 000 kronor a month")]
    else (applicable26 w birthYear).map fun (c, o, st) =>
      charge o c.name w id (fun x => c.amount x) (event := s!"adult {i + 1}") (level := .social)
        (bearer := .employer) (statute := st)

def companyCharges26 (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let n : Int := max 1 (g.company.employees : Int)
  let avg := g.company.payroll / n
  let declaredYear := (g.raw.getObjValAs? Int "sePayrollBirthYear").toOption.getD 0
  let birthYear := if declaredYear > 0 then declaredYear else 1986
  if youthBirth26 birthYear && 1000 ≤ avg then
    let declared := (g.raw.getObjValAs? Bool "sePayrollUniformMonthlyWages").toOption.getD false
    if g.company.payroll % n != 0 then [] else
    match uniformMonths avg declared with
    | none => []
    | some months => youthContribs26.map fun (c, o, reduced, st) =>
        charge o c.name g.company.payroll id
          (fun _ => n * youthAmount26 (if o == .sscEmployer then 1880 else 1262) reduced months)
          (event := "payroll") (level := .social) (statute := st)
  else (applicable26 avg birthYear).map fun (c, o, st) =>
    charge o c.name g.company.payroll id (fun _ => n * c.amount avg) (event := "payroll") (level := .social)
      (statute := st)

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "2200/3000 employer contributions", covers := [.payroll, .sscEmployer],
     run := fun args g prev => householdCharges26 g ++ companyCharges26 g }]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard c0_26.amount 50000 == 9400
#guard c0.amount 50000 == 9900
#guard c1_26.amount 50000 == 6310
#guard c1.amount 50000 == 5810
#guard c0_26.amount 200000 + c1_26.amount 200000 == c0.amount 200000 + c1.amount 200000

set_option linter.unusedVariables false in
def unsupportedCore (args : List String) (g : CanonGlobal) : List String :=
  let missing := if g.entity == .company then
      let n : Int := max 1 (g.company.employees : Int)
      let avg := g.company.payroll / n
      let year := (g.raw.getObjValAs? Int "sePayrollBirthYear").toOption.getD 1986
      youthBirth26 year && 1000 ≤ avg &&
        (g.company.payroll % n != 0 ||
         (uniformMonths avg ((g.raw.getObjValAs? Bool "sePayrollUniformMonthlyWages").toOption.getD false)).isNone)
    else g.household.adults.zipIdx.any fun (a, i) =>
      let w := householdSscWage g i a.wages
      youthBirth26 (householdBirth26 g a.age) && 1000 ≤ w && (householdMonths26 g i w).isNone
  let relevant := if g.entity == .company then
      let n : Int := max 1 (g.company.employees : Int)
      let year := (g.raw.getObjValAs? Int "sePayrollBirthYear").toOption.getD 1986
      youthBirth26 year && 1000 ≤ g.company.payroll / n
    else g.household.adults.zipIdx.any fun (a, i) =>
      youthBirth26 (householdBirth26 g a.age) && 1000 ≤ householdSscWage g i a.wages
  if !relevant then ["2026 employer profile: attained age during2026, optional seEmployerBirthYear for allhouseholdadults; sePayrollBirthYear(default1986) for allcompanyworkers with equalannualpay. SAL14 annual1000 threshold is perrecipient from onepayer. Private-payer exceptions, young-person relief, other specialpayments, socialinsuranceagreements and mixedworkforces are not modelled."] else
  (if missing then
    ["2200 employer contributions: eligible2026 age profile without valid monthly remuneration facts (grade C)",
     "3000 general payroll levy: eligible2026 age profile without valid monthly remuneration facts (grade C)"] else []) ++
  ["2026 youth employer profile: Lag2026:100 uses declared actual monthly ordinary taxable remuneration from one payer; January-March ordinary charge, April-December reduced charge on first25000SEK/month, ordinary charge above. Private-payer exceptions, other reliefs/specialpayments, socialinsuranceagreements and mixedworkforces are not modelled."]

def unsupported (args : List String) (g : CanonGlobal) : List String :=
  housingSscNotes g ++ foreignSscNotes g ++ unsupportedCore args g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (applicable26 999 1986).length == 0
#guard (applicable26 1000 1986).length == 2
#guard (applicable26 50000 1958).length == 1
#guard (applicable26 50000 1959).length == 2
#guard (applicable26 50000 1937).length == 0

end SeGlobal.Y2026.Social


-- B3 social statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/alf_1994-1920_riksdagen_20261211.txt: "cket gäller inte den som bara ska betala ålderspensionsavgift enligt 3 kap. 15 eller 16 § socialavgiftslagen. Lag (2024:543) . 3 § Allmän löneavgift tas ut med 12,62 procent av underlaget och tillfall", quoted; allmän löneavgift 12,62 %): earnings 10,000 and 50,000, below any ceiling, bear 1,262 and 6,310
#guard SeGlobal.Y2026.Social.c1_26.amount 10000 == 1262
#guard SeGlobal.Y2026.Social.c1_26.amount 50000 == 6310
-- B3 social statute tests: end
