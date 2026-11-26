import SeGlobal.Social

/-!
# SE 2026: arbetsgivaravgifter (2200) and allmän löneavgift (3000) (y2026 S3)

Source: research entries 13-14 (sweden-law HEAD and övergångsbestämmelser) and
RESEARCH_ERRATA 2026-11-22: Socialavgiftslagen 2 kap. 26 § 18,80 % (Lag 2025:1362; 2025: 19,80 %) and lag (1994:1920)
om allmän löneavgift 3 § 12,62 % (Lag 2025:1360; 2025: 11,62 %), both from 2026-01-01. The total (31,42 %) is
unchanged; only the split between 2200 and 3000 moves. The young-person reductions stay unmodelled (flagged).
-/

namespace SeGlobal.Y2026.Social
open TaxKernel TaxKernel.Global SeGlobal.Social

def c0_26 : Contribution := { c0 with sched := Schedule.flat 1880 }
def c1_26 : Contribution := { c1 with sched := Schedule.flat 1262 }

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
SAL26: "ålderspensionsavgift10,21%". LAL1: "I underlaget ... ska dock inte ingå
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

def householdCharges26 (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).flatMap fun (a, i) =>
    let declaredYear := (g.household.int? "seEmployerBirthYear").getD
      ((g.raw.getObjValAs? Int "seEmployerBirthYear").toOption.getD 0)
    let birthYear := if declaredYear > 0 then declaredYear else 2026 - (a.age : Int)
    (applicable26 a.wages birthYear).map fun (c, o, st) =>
      charge o c.name a.wages id (fun x => c.amount x) (event := s!"adult {i + 1}") (level := .social)
        (bearer := .employer) (statute := st)

def companyCharges26 (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let n : Int := max 1 (g.company.employees : Int)
  let avg := g.company.payroll / n
  let declaredYear := (g.raw.getObjValAs? Int "sePayrollBirthYear").toOption.getD 0
  let birthYear := if declaredYear > 0 then declaredYear else 1986
  (applicable26 avg birthYear).map fun (c, o, st) =>
    charge o c.name g.company.payroll id (fun _ => n * c.amount avg) (event := "payroll") (level := .social)
      (statute := st)

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "2200/3000 employer contributions", covers := [.payroll, .sscEmployer],
     run := fun args g prev => householdCharges26 g ++ companyCharges26 g }]

#guard c0_26.amount 50000 == 9400
#guard c0.amount 50000 == 9900
#guard c1_26.amount 50000 == 6310
#guard c1.amount 50000 == 5810
#guard c0_26.amount 200000 + c1_26.amount 200000 == c0.amount 200000 + c1.amount 200000

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  ["2026 employer profile: attained age during2026, optional seEmployerBirthYear for allhouseholdadults; sePayrollBirthYear(default1986) for allcompanyworkers with equalannualpay. SAL14 annual1000 threshold is perrecipient from onepayer. Private-payer exceptions, young-person relief, other specialpayments, socialinsuranceagreements and mixedworkforces are not modelled."]

#guard (applicable26 999 1986).length == 0
#guard (applicable26 1000 1986).length == 2
#guard (applicable26 50000 1958).length == 1
#guard (applicable26 50000 1959).length == 2
#guard (applicable26 50000 1937).length == 0

end SeGlobal.Y2026.Social
