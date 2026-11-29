import TaxKernel.Global
import R5Common

/-!
# United Arab Emirates 2025 and 2026: GPSSA employer contributions (2200)

this family is shared by the 2025 model and the 2026 familyYear .same path.

Primary official sources and read 2026-11-26:
* GPSSA, Federal Decree-Law No. 57 of 2023, Arabic text, SHA-256
  995f38b883765bd01e39c01209eb84682b1f90762588865b01fa0de1edb5fba3, Official Gazette 762, effective
  31 October 2023. Article 2 takes effect «اعتباراً من تاريخ العمل به». The official English consolidated text
  indexed 13 November 2026 is also, SHA-256
  724272eed888182fb839e853d1290eb2bf347a212058cfe3b302e08a79da1958.
* Ministry of Finance, Ministerial Resolution No. 1 of 2024 issuing the executive regulation of FDL 57/2023,
  official Arabic scan, indexed 12 January 2026, SHA-256
  bcc86f284327fe682e9520a9649d671e274f906560db6cd3d3144ce591c4c71c.

For both rule years 2025 and 2026, FDL 57/2023 applies to insured UAE citizens joining an employer from its
implementation date; it entered into force on 31 October 2023. Article 2 excludes people already covered by Federal
Law 7/1999, recipients of a pension under that law or an earlier law, and recipients of its end-of-service gratuity.
Article 3 requires age at least 18 and not above legal retirement age, plus medical fitness at appointment; its
operative Arabic words are «ألا يقل عمر المؤمن عليه عن (18) ثمانية عشر عاماً ولا يزيد على سن الإحالة على التقاعد،
وأن يكون لائقاً صحياً للعمل عند التعيين». These eligibility facts are not derived here: gpssaScheme == "57" is a
supplied classification. isNational models citizenship. The family assumes a private-sector employer; its ordinary
household path reports that assumption.

For the private-sector contribution salary, FDL 57/2023 art. 5(2) says: «الأجر الذي يحدده عقد العمل على ألا يقل
راتب حساب الاشتراك عن (3,000) ثلاثة آلاف درهم وألا يزيد على (70,000) سبعين ألف درهم كحد أقصى». The 2026-indexed
consolidation contains the same limits as the law in force in 2025. The executive regulation art. 9(1)(c) repeats:
«يكون الحد الأدنى لراتب حساب الاشتراك بواقع (3,000) درهم والحد الأقصى بواقع (70,000) درهم ولا يعتد إلا بهذين الحدين
لغاية تأدية الاشتراكات». Its art. 9(1)(d) links the floor to a Cabinet-set private-sector Emirati minimum wage:
«يكون الحد الأدنى لراتب حساب الاشتراك مساوياً للحد الأدنى لأجر المواطن في القطاع الخاص والذي يحدد بقرار من مجلس
الوزراء». No applicable 2025/2026 Cabinet amount was verified, so that possible higher floor remains unmodelled.

The decree art. 4(1)(b) sets the employer share at 15% and government support at 2.5% below AED 20,000. Its
Arabic text states «حصة صاحب العمل في الاشتراكات الشهرية بواقع (%15) من راتب حساب الاشتراك» and «نسبة (%2.5%)
من حصته ... ممن تقل رواتب حسابات اشتراكهم عن (20,000) عشرين ألف درهم». The executive regulation art. 11
specifies the private-sector employer net share: at or above AED 20,000, «راتب حساب اشتراكه (20,000) درهم فصاعداً:
(15%)»; below AED 20,000, «يقل راتب حساب اشتراكه عن (20,000) درهم: (12.5%)», with government share «(2.5%)»
below that threshold. Article 12(2) uses January salary as the private-sector annual contribution basis; a later
joiner uses the joining-month salary until the next January. The company profile is an input for a private uniform
full-year workforce; ordinary annual wages are a twelve-month proxy. Partial months, actual salary changes,
payment rounding, government employers (15%), missions, Abu Dhabi's separate fund, and GCC coordination are not
represented in this family.

Federal Law 7/1999 remains the separate path for people insured before 31 October 2023. This change does not alter
that path. Government/Cabinet or Ministerial amendments to the new-law limits/support must be read before changing
any year-specific amount. -/

namespace AeGlobal
open TaxKernel TaxKernel.Global R5Common

def isNational (g : CanonGlobal) : Bool :=
  match g.raw.getObjValAs? String "nationality" with
  | .ok s => s == "national"
  | .error _ => match (g.household.raw.getObjValAs? String "nationality") with
    | .ok s => s == "national"
    | .error _ => true

/-- "7" (insured under Federal Law 7/1999) or "57" (first employed from 31/10/2023: FDL 57/2023). One insured is under
one law only: FDL 57/2023 art. 2(2)(a) «The provisions of this legal decree do not apply to the following categories:
a. The insured covered by the provisions of the aforementioned Federal Law No (7) of 1999» and art. 20(5) «The provisions
of Law No (7). of 1999, as referred to previously, do not apply to individuals covered by the provisions of this legal
decree» (GPSSA English text). Without `gpssaScheme`, the employer share follows
the classification the employee share uses (`aePensionLaw`, AeTax.out: "1999" = FL 7/1999, otherwise FDL 57/2023, its
default), so the two shares never come from different laws (OWN5, 29 Nov 2026; both keys, the 2026 key is .same). -/
def gpssaScheme (g : CanonGlobal) : String :=
  match g.str? "gpssaScheme" <|> g.household.str? "gpssaScheme" with
  | some s => s
  | none => if (g.str? "aePensionLaw" <|> g.household.str? "aePensionLaw") == some "1999" then "7" else "57"

/-- FL 7/1999 art. 1, GPSSA Arabic scan (2022), p. 8: private contract salary, «(1000) ألف درهم شهرياً»
and «(50,000) خمسين ألف درهم شهرياً». Later ministerial instruments are not verified. -/
def gpssaMax : Int := 50000 * 12
def gpssaMin : Int := 1000 * 12

/-- 2025 and 2026 private-sector employer share, annualized for 12 months.
MR 1/2024 art. 11: «راتب حساب اشتراكه (20,000) درهم فصاعدا: (15%)» and below AED 20,000
«(12.5%)»; the government bears «(2.5%)» below that limit. -/
def gpssaRate (scheme : String) (wages : Int) : Int :=
  if scheme == "57" && wages ≥ 240000 then 1500 else 1250

/-- FDL 57/2023 art. 5(2) and MR 1/2024 art. 9(1)(c): the private-sector account salary is AED 3,000–70,000
monthly in both 2025 and 2026. Arabic original, art. 9(1)(c): «الحد األدنى لراتب حساب االشتراك بواقع (3,000) درهم
والحد األقصى بواقع (70,000) درهم». The supplied annual salary represents 12 months; Article 9(1)(d)'s Cabinet
minimum-wage adjustment is separately flagged as unresolved. -/
def gpssa57Base (w : Int) : Int := max 36000 (min (pos w) 840000)

def gpssa57Statute : String :=
  "FDL 57/2023 art.5(2); Ministerial Resolution 1/2024 arts.9(1)(c),11,12. Arabic: «(3,000) ... (70,000)»; " ++
  "«(20,000) درهم فصاعدا: (15%)»; below AED 20,000 «(12.5%)» and government «(2.5%)». Private January salary, 12-month profile."

def gpssa57Due (w : Int) : Int :=
  let b := gpssa57Base w
  divR .down (gpssaRate "57" b * b) BP

def gpssa57Company (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) && g.entity == .company && gpssaScheme g == "57" &&
    isNational g && (g.raw.getObjValAs? Bool "aeGpssa57UniformFullYear").toOption.getD false

def legacySocial : Family :=
  { name := "2200 GPSSA employer contribution", covers := [.sscEmployer],
    run := fun _ g _ =>
      if !isNational g then [] else
      let sch := gpssaScheme g
      (g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, i) =>
        charge .sscEmployer "GPSSA pension contribution (employer)" a.wages (fun w => if (g.year == 2025 || g.year == 2026) && sch == "57" then gpssa57Base w else max gpssaMin (min (pos w) gpssaMax))
          (fun b => divR .down (gpssaRate sch a.wages * b) BP)
          (event := s!"adult {i + 1}") (level := .social) (bearer := .employer)
          (statute := if sch == "57" && g.year == 2026 then gpssa57Statute
            else if sch == "57" then "FDL57/2023 arts4(1)(b),5(2),10(2): private Januarysalary annualised; monthlyAED3000-70000; employer15%,government2.5points belowAED20000"
            else "Federal Law 7/1999 arts. 1, 2: private contract salary and employer contribution; 2022 GPSSA text, later instruments unverified") }

def social : Family :=
  { legacySocial with run := fun args g ts =>
      if gpssa57Company g && g.company.employees > 0 && g.company.payroll > 0 then
        let n := Int.ofNat g.company.employees
        let q := g.company.payroll / n
        let r := g.company.payroll % n
        [charge .sscEmployer "GPSSA pension contribution (employer)" g.company.payroll id
          (fun _ => (n-r) * gpssa57Due q + r * gpssa57Due (q+1))
          (event := "company workforce") (level := .social) (bearer := .entity)
          (statute := if g.year == 2026 then gpssa57Statute
            else "FDL57/2023 arts2-5,10(2): declareduniformfull-yearprivateworkforce; Januarysalary; monthlyAED3000-70000; employer15%,government2.5points belowAED20000")]
      else legacySocial.run args g ts }

def gpssa57FloorUnresolved : List String :=
  ["FDL57 art5(2) permits adjusted account-salary limits and MR1/2024 art9(1)(d) ties the lower limit to a Cabinet-set Emirati private-sector minimum wage. No applicable 2025/2026 decision was verified; this path currently uses the published AED 3,000 floor and may understate a higher adjusted floor."]

def gpssa57Unresolved : List String :=
  ["gpssaScheme = 57 is a supplied coverage classification: FDL57 arts2/3 start-date, prior-law exclusions, age and medical-fitness conditions are not independently checked."]
  ++ gpssa57FloorUnresolved

def socialUnsupported (g : CanonGlobal) : List String :=
  if gpssa57Company g then
    ["GPSSA57 company profile: all workers supplied as eligible UAE nationals under FDL57 arts2/3, private sector, twelve insured months and equal January contribution salary. Government/AbuDhabi/GCCcoordination, partialyears and payment rounding unresolved."] ++ gpssa57FloorUnresolved
  else if isNational g && g.household.adults.any (·.wages > 0) then
    ["GPSSA: private-sector employer assumed (government employers 15 %); Abu Dhabi pension fund not modelled"]
    ++ (if gpssaScheme g == "57" then gpssa57Unresolved else [])
    ++ (if (g.str? "gpssaScheme").isNone && (g.household.str? "gpssaScheme").isNone && (g.str? "aePensionLaw").isNone && (g.household.str? "aePensionLaw").isNone then
      ["GPSSA: insured taken under FDL 57/2023 (first employed from 31/10/2023), employee and employer shares alike (FDL 57/2023 arts. 2(2)(a), 20(5)); an Emirati insured under Federal Law 7/1999 needs gpssaScheme \"7\" or aePensionLaw \"1999\""] else [])
  else []

#guard gpssaRate "57" 300000 == 1500
#guard gpssaRate "7" 300000 == 1250
#guard gpssaRate "57" 200000 == 1250
#guard gpssaRate "57" 239999 == 1250
#guard gpssaRate "57" 240000 == 1500
#guard gpssa57Base 30000 == 36000
#guard gpssa57Base 900000 == 840000

end AeGlobal
