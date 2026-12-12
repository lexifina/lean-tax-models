import BeGlobal.Pit
import TaxKernel.Keys

/-!
# BE 2025: employer social contributions (2200) and payroll taxes (3000)

Source: ONSS (Office national de sécurité sociale), instructions administratives DmfA 2025/1, "Les cotisations ordinaires" (official administrative instructions, socialsecurity.be, `be/law/onss_ordinarycontributions_2025-1.html`).
* "Le pourcentage de cotisation applicable est diminué pour ces travailleurs de 22,65 % à 19,88 % à partir du 1 er trimestre 2018." (catégories 1 et 3 de la réduction structurelle)
* "La cotisation de modération salariale ... s'élève à 5,67 % de la rémunération du travailleur, augmentée de 5,67 % des cotisations patronales dues."; "Le pourcentage de modération salariale applicable pour ces travailleurs est diminué de 5,67 % à 4,27 % à partir du 1 er trimestre 2018."
-/

namespace BeGlobal.Social
open TaxKernel TaxKernel.Global

/-- ONSS, private sector, structural-reduction category 1 (employés, 100 % pay): basic employer contribution 19,88 %
of the gross pay; wage moderation "5,67 % de la rémunération du travailleur, augmentée de 5,67 % des cotisations
patronales dues", lowered to 4,27 % for categories 1 and 3 from 2018: 4,27 % × (pay + 19,88 % of pay). -/
def onssBase (w : Int) : Int := w * 1988 / 10000
def onssModeration (w : Int) : Int := w * 11988 * 427 / 100000000

def contribs : List (String × (Int → Int) × Oecd × String) :=
  [("Cotisation patronale de base (secteur privé, catégorie 1)", onssBase, .sscEmployer, "ONSS instructions 2025/1: cotisation patronale de base 19,88 % (catégories 1 et 3 de la réduction structurelle, from 2018: loi 26.12.2015, loi 16.5.2016)"),
   ("Cotisation de modération salariale", onssModeration, .sscEmployer, "ONSS instructions 2025/1: 4,27 % de la rémunération augmentée de 4,27 % des cotisations patronales dues (catégorie 1)")]

/-- Loi-programme(I)24December2002 arts326,329-332; RD16May2003 arts2/3,
as amended by RD2July2025 art1, effective2025Q2/Q3; ONSS2025/3 indexedS0.
https://www.ejustice.just.fgov.be/eli/loi/2002/12/24/2002021488/justel
https://www.ejustice.just.fgov.be/eli/arrete/2003/05/16/2003012302/justel
https://www.socialsecurity.be/employer/instructions/dmfa/fr/2025-3/instructions/deductions/structuralreduction_targetgroupreductions/structuralreduction.html
Annualised2025Q3 full-quarter category1 profile: S=W=annualordinarypay/4,
mu=beta=1; alpha0.14,S0=11233.89,gamma0.15,S2=9360; each complement rounds
to cents before summing. The reduction cannot exceed base+moderation dues.
beStructuralEligibleFullTime declares full-quarter category1 entitlement
(defaulttrue); false declares no structural entitlement. Partial-quarter and
part-time calculations need additional facts and are outside this profile. -/
def structuralReductionCents2025 (w : Int) : Int :=
  let qCents := pos w * 25
  4 * (divR .halfUp (14 * pos (1123389 - qCents)) 100 +
       divR .halfUp (15 * pos (936000 - qCents)) 100)

/-- L29June1981 art.38 §3/§3bis; ONSS2025/3 and2026/3 ordinary category1:
«19,88 %» base and «modération salariale maximale de 5,12 %».
Quarterly gross pay is one fourth of the confirmed equal-pay annual input.
Held official hashes7cd0bd7f398d131a4057cace83a6074f2fd7c74768b63607dbd5b10f879dd848
and218844e6fbe62c2fe84e1c1ca4288c312d5758af68dc57dd44263824dc5573cd. -/
def ordinaryQuarterCoreCents (w : Int) : Int :=
  let qPay := pos w * 25
  divR .halfUp (1988 * qPay) 10000 + divR .halfUp (512 * qPay) 10000

/-- A confirmed four-full-quarter 2025 calendar profile with equal quarterly wages.
ONSS 2025/1 Q1 «0,1400 x (11.013,62 – S) + 0,4000 x (6.943,32 - S)»:
https://www.socialsecurity.be/employer/instructions/dmfa/fr/2025-1/instructions/deductions/structuralreduction_targetgroupreductions/structuralreduction.html
SHA256 a0e7197550a4b4d20e77efb48b61d0022f2da9d545d87c244646bd9589809dba.
ONSS 2025/2 Q2 «0,1400 x (11.233,89 – S) + 0,2100 x (8.400,00 - S)»:
https://www.socialsecurity.be/employer/instructions/dmfa/fr/2025-2/instructions/deductions/structuralreduction_targetgroupreductions/structuralreduction.html
SHA256 dafd38338d60b51b4301ab37d76db7e99ac79727179713063f593176bb80f621.
ONSS 2025/3 and 2025/4 Q3/Q4 «0,1400 x (11.233,89 – S) + 0,1500 x (9.360,00 - S)»:
https://www.socialsecurity.be/employer/instructions/dmfa/fr/2025-3/instructions/deductions/structuralreduction_targetgroupreductions/structuralreduction.html
SHA256 eeac11c127f520940f67efd37c93f0167548122f537afc890c122d6ff70a2ce0;
2025/4 https://www.socialsecurity.be/employer/instructions/dmfa/fr/2025-4/instructions/deductions/structuralreduction_targetgroupreductions/structuralreduction.html
SHA256 d7109d9f5090f76a86e6e2c5020a5c840e508ebb0419dd10d632421a2b4f33ec.
The beStructuralDated2025FullQuartersConfirmed input certifies each full quarter,
equal pay by quarter, ordinary category 1 and all service factors; partial service
and unequal quarters are outside this profile. -/
def structuralReductionCents2025Dated (w : Int) : Int :=
  let qCents := pos w * 25
  let q1 := divR .halfUp (14 * pos (1101362 - qCents)) 100 +
    divR .halfUp (40 * pos (694332 - qCents)) 100
  let q2 := divR .halfUp (14 * pos (1123389 - qCents)) 100 +
    divR .halfUp (21 * pos (840000 - qCents)) 100
  let q3q4 := divR .halfUp (14 * pos (1123389 - qCents)) 100 +
    divR .halfUp (15 * pos (936000 - qCents)) 100
  -- L-programme24Dec2002 arts326/329: «ne peut en aucun cas dépasser
  -- le montant des cotisations dues»; entitlement is «trimestriellement».
  -- Unused relief from one quarter does not reduce another quarter's dues.
  let cap := ordinaryQuarterCoreCents w
  min cap q1 + min cap q2 + 2 * min cap q3q4

/-- Certified 2025 Q3 ordinary category-1 occupation at half the weekly
reference hours for every service week, with annual input equal to four times
Q3 pay. RD16May2003 arts2(2)(g,i),3(2°)(c): «S = W x (13 x U/H)»,
«beta est égal à 1,18» where mu(glob) < 0.55; ONSS2025/3:
«Ps = R x µ x ßs» and category1 Q3 «0,1400 x (11.233,89 – S) +
0,1500 x (9.360,00 - S)». Each R component and Ps round to cents.
Official decree https://www.ejustice.just.fgov.be/eli/arrete/2003/05/16/2003012302/justel
SHA256 0e38294c70466a4d35311064a0365e76d0f0c61f85830ddf70fbe4f9daa1d3e5;
ONSS https://www.socialsecurity.be/employer/instructions/dmfa/fr/2025-3/instructions/deductions/structuralreduction_targetgroupreductions/structuralreduction.html
SHA256 eeac11c127f520940f67efd37c93f0167548122f537afc890c122d6ff70a2ce0.
The input flag certifies hours, full quarter, one ordinary nonmanual occupation,
category1 entitlement and absence of targeted/additional relief. -/
def structuralReductionCents2025Q3HalfTime (w : Int) : Int :=
  let qPay := pos w * 25
  let s := 2 * qPay
  let r := divR .halfUp (14 * pos (1123389 - s)) 100 +
    divR .halfUp (15 * pos (936000 - s)) 100
  4 * divR .halfUp (59 * r) 100

/-- RD 16 May 2003 arts. 2(2)(g,i), 3(2°c): «S = W x (13 x U/H)»;
ONSS 2025/1-4 category 1 publishes respectively
«0,1400 x (11.013,62 – S) + 0,4000 x (6.943,32 - S)»,
«0,1400 x (11.233,89 – S) + 0,2100 x (8.400,00 - S)», and
Q3/Q4 «0,1400 x (11.233,89 – S) + 0,1500 x (9.360,00 - S)».
At half time «Ps = R x µ x ßs», µ=0.50 and β=1.18, so Ps=0.59R.
Held official ONSS Q1/Q2/Q3/Q4 copies SHA256 a0e7197550a4b4d20e77efb48b61d0022f2da9d545d87c244646bd9589809dba,
dafd38338d60b51b4301ab37d76db7e99ac79727179713063f593176bb80f621,
eeac11c127f520940f67efd37c93f0167548122f537afc890c122d6ff70a2ce0,
d7109d9f5090f76a86e6e2c5020a5c840e508ebb0419dd10d632421a2b4f33ec.
The nested two-worker input certifies half-time service and equal Q1-Q4 pay. -/
def structuralReductionCents2025DatedHalfTime (w : Int) : Int :=
  let qPay := pos w * 25
  let s := 2 * qPay
  let q1 := divR .halfUp (14 * pos (1101362 - s)) 100 +
    divR .halfUp (40 * pos (694332 - s)) 100
  let q2 := divR .halfUp (14 * pos (1123389 - s)) 100 +
    divR .halfUp (21 * pos (840000 - s)) 100
  let q3q4 := divR .halfUp (14 * pos (1123389 - s)) 100 +
    divR .halfUp (15 * pos (936000 - s)) 100
  divR .halfUp (59 * q1) 100 + divR .halfUp (59 * q2) 100 +
    2 * divR .halfUp (59 * q3q4) 100

/-- L29.06.1981 art.38 §1 (L18.07.2025 art.81): «Les cotisations visées à
l'article 38, § 3, 1° ou 2° ou 3°, et § 3bis, ne sont pas dues sur la partie du
salaire de base qui dépasse un montant limite trimestriel.» RD06.10.2025
arts1,2,4: «prestations exécutées pendant le trimestre» and «85.000 euros»,
effective 01.07.2025. Official Moniteur text:
https://www.ejustice.just.fgov.be/cgi_loi/article.pl?language=fr&lg_txt=f&cn_search=2025071806
SHA256 1f43e2e9d975eec507c161d83f02c442c1e735e5d006bf46cfb1638a80fa8656.
https://www.ejustice.just.fgov.be/cgi_loi/article.pl?language=fr&sum_date=&pd_search=2025-10-10&numac_search=2025202934&page=&lg_txt=F&caller=article&2025202934=13
SHA256 47e858a21ac2b5e0a43734b8f787dc4dc340984ba46776e0d3f218f808435bdd.
ONSS 2026/3 «88.434,00 EUR /trimestre à partir du 1 er juillet 2026»:
https://www.socialsecurity.be/employer/instructions/dmfa/fr/2026-3/instructions/deductions/otheremployersreductions/partial_exemption_very_high_salaries.html
SHA256 1d27e1cb1c2a4a6c8decf9d88ceb055a4170a8dbd28c30bbfbde810a39ff7f4c.
The explicit flag certifies one ordinary nonmanual category-1 full-Q3 occupation,
all pay in CR1/CR61 linked to Q3 services, no other pay codes or targeted
reductions, no athlete/cyclist exception, and no judicial withdrawal. This
model's wage input is four times that certified quarter base. Other employer
charges retain their full base; partial services and mixed occupations are not
represented by this profile. -/
def highBaseCeilingQ3 (g : CanonGlobal) : Bool :=
  g.entity != .company && g.household.adults.length == 1 &&
  (g.raw.getObjValAs? Bool "beHighWageCoreCeilingQ3Confirmed").toOption.getD false &&
  (g.raw.getObjValAs? Bool "beStructuralEligibleFullTime").toOption.getD false

/-- L1981 art.38 §1/§3bis and L-programme2002 art.330; ONSS2025/3,
2026/3 ordinary category1: «19,88 %», «modération salariale maximale de
5,12 %». Round each component to cents for the certified Q3 occupation,
then express four identical Q3 quarters. Official ordinary-source hashes:
2025/3 7cd0bd7f398d131a4057cace83a6074f2fd7c74768b63607dbd5b10f879dd848;
2026/3 218844e6fbe62c2fe84e1c1ca4288c312d5758af68dc57dd44263824dc5573cd.
The cap sources and qualification conditions are immediately above. -/
def q3CappedCoreCents (g : CanonGlobal) (w : Int) : Int × Int :=
  -- RD6Oct2025 art.2: «85.000 euros», effective2025Q3;
  -- ONSS2026/3: «88.434,00 EUR /trimestre à partir du 1 er juillet 2026».
  let q := min (pos w * 25) (if g.year == 2026 then 8843400 else 8500000)
  (4 * divR .halfUp (1988 * q) 10000, -- ONSS ordinary: «19,88 %».
   4 * divR .halfUp (512 * q) 10000)  -- ONSS ordinary: «5,12 %».

/-- L29June1981art38§1 al2-4, LP18July2025art81, RD6October2025arts1/2/4.
Separate calendar profile: one ordinary nonmanual category1 worker/employer,
four complete equal-pay quarters, all wages CR1/CR61 for those services,
no other pay codes/occupations, targeted reductions, athlete exception or
judicial withdrawal. Facts are certified, not inferred from wage magnitude. -/
def highBaseCeilingCalendar (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) && g.entity != .company &&
  g.household.adults.length == 1 &&
  (g.raw.getObjValAs? Bool "beHighWageCoreCeilingCalendarConfirmed").toOption.getD false &&
  (g.raw.getObjValAs? Bool "beStructuralEligibleFullTime").toOption.getD false &&
  !((g.raw.getObjValAs? Bool "beHighWageCoreCeilingQ3Confirmed").toOption.getD false)

/-- ONSS2026/3 official dated publication: «à partir du 3ème trimestre2025»;
«85.000,00 EUR jusqu'en décembre2025 inclus», «86.700,00 EUR du1erjanvier2026
au30juin2026 inclus», «88.434,00 EUR/trimestre à partir du1erjuillet2026».
https://www.socialsecurity.be/employer/instructions/dmfa/fr/2026-3/instructions/deductions/otheremployersreductions/partial_exemption_very_high_salaries.html
SHA2561d27e1cb1c2a4a6c8decf9d88ceb055a4170a8dbd28c30bbfbde810a39ff7f4c.
Ordinary ONSS2025/3,2026/3 rates: «19,88 %», «maximale de5,12 %»;
round base and moderation to cents per quarter. Other charges retain fullpay.
Q42026 applies the published ceiling effective1July, absent a later index. -/
def calendarCappedCoreCents (g : CanonGlobal) (w : Int) : Int × Int :=
  let q := pos w * 25
  let first := if g.year == 2026 then min q 8670000 else q
  let last := min q (if g.year == 2026 then 8843400 else 8500000)
  (2 * (divR .halfUp (1988 * first) 10000 + divR .halfUp (1988 * last) 10000),
   2 * (divR .halfUp (512 * first) 10000 + divR .halfUp (512 * last) 10000))

/-- L29.06.1981 art.38 §§1,3bis: the quarterly limit applies to both
ordinary base and moderation. ONSS2025/3 and2026/3 publish «19,88%» and
«modération salariale maximale de5,12%» (official sources and hashes above).
Preserve those separate quarterly cents. In the whole-EUR charge fields,
assign the rounding remainder so each gross component covers its capped
component; the difference is then a nonnegative ceiling credit. -/
def qualifiedCoreBaseGross (g : CanonGlobal) (w : Int) : Int :=
  let q := pos w * 25
  let grossBase := 4 * divR .halfUp (1988 * q) 10000
  let grossModeration := 4 * divR .halfUp (512 * q) 10000
  let (cappedBase, cappedModeration) := if highBaseCeilingCalendar g then
      calendarCappedCoreCents g w else q3CappedCoreCents g w
  let grossWhole := divR .down (grossBase + grossModeration) 100
  let cappedWhole := divR .down (cappedBase + cappedModeration) 100
  min (divR .down grossBase 100)
    (divR .down cappedBase 100 + pos (grossWhole - cappedWhole))

/-- ONSS 2025/1-4 category1 S0 is at most EUR11,233.89 per quarter,
so a separately certified full-time monthly reference above EUR3,744.63 has
no structural low-wage complement. ONSS 2025/4 work-bonus instruction says
«> 3.271,48 0,00» for both ordinary employee bonus tranches; the same or
lower ceiling applies in the earlier 2025 monthly tables. Official ONSS Q4
https://www.socialsecurity.be/employer/instructions/dmfa/fr/2025-4/instructions/deductions/workers_reductions/workbonus.html
held SHA256 1ae6364a49da920e5306163a0225d3f149c38ceed50a5872ede098d6c82b8814.
The input certifies full-year equal monthly pay at ordinary reference hourly
rates, one or two ordinary category1 nonmanual occupations and no targeted relief. -/
def declaredHighReference2025 (g : CanonGlobal) : Bool := Id.run do
  let h := match g.raw.getObjVal? TaxKernel.K.«household».name with
    | .ok j => j
    | .error _ => Lean.Json.null
  let reference : Nat := (h.getObjValAs? Nat
    "bePayroll2025FullTimeReferenceMonthlyEuros").toOption.getD 0
  let monthly : Int := 100 * reference
  return g.year == 2025 && g.entity != .company &&
    ((g.household.adults.length == 2 &&
      (h.getObjValAs? Bool "bePayroll2025PartTimeReferenceConfirmed").toOption.getD false) ||
     (g.household.adults.length == 1 &&
      (h.getObjValAs? Bool "bePayroll2025SingleWorkerReferenceHoursConfirmed").toOption.getD false)) &&
    !((h.getObjValAs? Bool "beStructuralQ32025HalfTimeAllWorkersConfirmed").toOption.getD false) &&
    !((h.getObjValAs? Bool "bePayrollQ32025OneThirdAllWorkersConfirmed").toOption.getD false) &&
    !((g.raw.getObjValAs? Bool "beAdditionalEmploymentEligible").toOption.getD false) &&
    !(highBaseCeilingQ3 g) && monthly > 327148 && 3 * monthly > 1123389 &&
    g.household.adults.all (fun a => a.wages > 0 && a.pension == 0 &&
      a.wages < 12 * (reference : Int))

/-- RD 16.05.2003 arts. 2(2°)(g,i), 3(2°c): «S = W x (13 x U/H)»;
«Lorsque mu(glob) est supérieur ou égal à 0,80, alors beta est égal à
1/mu(glob)»; for 0.55<=mu<0.80, «beta est égal à 1,18 +
((mu(glob) - 0,55)* 0,28)»; below 0.55 «beta est égal à 1,18».
At service 3/5, 9/20 or 5/6, mu*beta is respectively 0.7164, 0.5310 or 1.
At 19/50 (38%) and 1/2 (50%), both below 0.55, the cited art. 3
«beta est égal à 1,18» gives mu*beta 0.4484 and 0.5900 respectively.
Official https://www.ejustice.just.fgov.be/eli/arrete/2003/05/16/2003012302/justel
held SHA256 0e38294c70466a4d35311064a0365e76d0f0c61f85830ddf70fbe4f9daa1d3e5.
The sole selected household flag certifies ordinary category1 equal-pay work
in all four quarters, exact hours, and absence of targeted/additional relief. -/
def declaredFractionService (g : CanonGlobal) (i : Nat) : Int × Int × Int := Id.run do
  let h := match g.raw.getObjVal? TaxKernel.K.«household».name with
    | .ok j => j
    | .error _ => Lean.Json.null
  let one := (h.getObjValAs? Bool "bePayrollServiceSingleThreeFifthsConfirmed").toOption.getD false
  let pair := (h.getObjValAs? Bool "bePayrollServicePairNineTwentiethsThreeFifthsConfirmed").toOption.getD false
  let fiveSixths := (h.getObjValAs? Bool "bePayrollServicePairFiveSixthsConfirmed").toOption.getD false
  let pairThirtyEightFifty := (h.getObjValAs? Bool
    "bePayrollServicePairNineteenFiftiethsHalfConfirmed").toOption.getD false
  -- RD 16 May 2003 arts. 2(2°)(g,i), 3(2°)(c): S = W/mu;
  -- below mu 0.55, «beta est égal à 1,18». The separately confirmed
  -- full-time monthly pay and same hourly rate establish each worker's
  -- actual fraction for twelve equal-pay months and four complete quarters.
  -- Official decree SHA256 0e38294c70466a4d35311064a0365e76d0f0c61f85830ddf70fbe4f9daa1d3e5.
  let reference26 : Nat := (h.getObjValAs? Nat
    "bePayroll2026FullTimeReferenceMonthlyEuros").toOption.getD 0
  let referenceDen26 : Int := 12 * (reference26 : Int)
  let referenceHours26 := g.year == 2026 && g.entity != .company &&
    -- RD 16.05.2003 art. 2: the confirmed full-time monthly reference and
    -- actual pay establish U/H for one or two ordinary nonmanual workers.
    -- ONSS2026/3 «R catégorie 1 = 0,1400 x (11.687,74 – S) +
    -- 0,1600 x (9.738,14 - S)»; S=3 times the monthly reference.
    ((g.household.adults.length == 2 &&
      (h.getObjValAs? Bool "bePayroll2026TwoWorkersReferenceHoursConfirmed").toOption.getD false) ||
     (g.household.adults.length == 1 &&
      (h.getObjValAs? Bool "bePayroll2026SingleWorkerReferenceHoursConfirmed").toOption.getD false)) &&
    referenceDen26 > 0 &&
    g.household.adults.all (fun a => a.wages > 0 && a.selfEmployment == 0 &&
      a.pension == 0 && a.wages < referenceDen26 &&
      20 * a.wages < 11 * referenceDen26)
  if referenceHours26 then
    let wage := (g.household.adults.map (·.wages)).getD i 0
    return (wage, referenceDen26, divR .halfUp (11800 * wage) referenceDen26)
  -- RD 16 May 2003 arts. 2(2°)(g,i), 3(2°)(c): at one-third
  -- service, S=W/mu and below mu=0.55 «beta est égal à 1,18».
  -- The certified profile has one ordinary category-1 nonmanual employee,
  -- twelve equal-pay months/four complete quarters and no targeted relief.
  -- Official decree SHA256 0e38294c70466a4d35311064a0365e76d0f0c61f85830ddf70fbe4f9daa1d3e5.
  let oneThirdService := g.entity != .company &&
    (g.year == 2025 || g.year == 2026) &&
    (h.getObjValAs? Bool "bePayrollServiceOneThirdConfirmed").toOption.getD false &&
    g.household.adults.length > 0 && g.household.adults.length <= 2 &&
    (g.household.adults.filter (fun a => a.wages > 0)).length == 1 &&
    g.household.adults.all (fun a => a.selfEmployment == 0 && a.pension == 0) &&
    !((g.raw.getObjValAs? Bool "beAdditionalEmploymentEligible").toOption.getD false)
  if oneThirdService then
    let wage : Int := (g.household.adults.map (·.wages)).getD i 0
    return if wage > (0 : Int) then (1, 3, 3933) else (0, 1, 0)
  let valid := g.entity != .company && (g.year == 2025 || g.year == 2026) &&
    !(highBaseCeilingQ3 g) &&
    !((g.raw.getObjValAs? Bool "beAdditionalEmploymentEligible").toOption.getD false) &&
    -- Loi 29 June 1981 art. 23: «Les cotisations de sécurité sociale sont
    -- calculées sur base de la rémunération du travailleur.» A separately
    -- certified 38%/50% wage-service pair remains such despite side business.
    -- Official held SHA256 5267a2cdf8e69b42c4db76207ca75aaa0ef972ba42698c5184e6c7a0e1a5eabb.
    g.household.adults.all (fun a => a.wages > 0 && a.pension == 0 &&
      -- L29June1981 art.23: a certified single60% occupation retains
      -- its wage/hour basis when a separate business has profit or loss.
      (pairThirtyEightFifty || (one && g.household.adults.length == 1) ||
       a.selfEmployment == 0))
  if !valid then return (0, 1, 0)
  if one && !pair && !fiveSixths && !pairThirtyEightFifty &&
      g.household.adults.length == 1 then
    return (3, 5, 7164)
  if pair && !one && !fiveSixths && !pairThirtyEightFifty &&
      g.household.adults.length == 2 then
    return if i == 0 then (9, 20, 5310) else (3, 5, 7164)
  if fiveSixths && !one && !pair && !pairThirtyEightFifty &&
      g.household.adults.length == 2 then
    return (5, 6, 10000)
  -- RD 16 May 2003 arts. 2-3: certified 38% and 50% worker hours,
  -- reference pay S=W/mu, with beta=1.18 below mu=0.55.
  if pairThirtyEightFifty && !one && !pair && !fiveSixths &&
      g.household.adults.length == 2 then
    return if i == 0 then (19, 50, 4484) else (1, 2, 5900)
  return (0, 1, 0)

/-- 2025 dated category1 quarter schedules, each complement rounded to cents.
ONSS2025/1 «11.013,62», «6.943,32»; 2025/2 «11.233,89», «8.400,00»;
2025/3-4 «11.233,89», «9.360,00». Held official quarter hashes above. -/
def structuralReductionCents2025DatedService (w num den factor : Int) : Int :=
  let qPay := pos w * 25
  -- RD16May2003 art.2(2°i): «Le résultat du calcul (13 x U/H) est
  -- arrondi au second chiffre après la virgule, 0,005 étant arrondi à 0,01»;
  -- then «S est arrondi au cent le plus proche». Round the hours multiplier first.
  let hoursRatio := divR .halfUp (100 * den) num
  let s := divR .halfUp (qPay * hoursRatio) 100
  let q1 := divR .halfUp (14 * pos (1101362 - s)) 100 +
    divR .halfUp (40 * pos (694332 - s)) 100
  let q2 := divR .halfUp (14 * pos (1123389 - s)) 100 +
    divR .halfUp (21 * pos (840000 - s)) 100
  let q3q4 := divR .halfUp (14 * pos (1123389 - s)) 100 +
    divR .halfUp (15 * pos (936000 - s)) 100
  divR .halfUp (factor * q1) 10000 +
    divR .halfUp (factor * q2) 10000 +
    2 * divR .halfUp (factor * q3q4) 10000

def contributionAmounts2025 (g : CanonGlobal) (w : Int) (i : Nat := 0) : List (String × Int × String) :=
  -- Income 2025 Q3: ONSS 2025/3 «85.000,00 EUR/trimestre» for CR1/CR61.
  -- https://www.socialsecurity.be/employer/instructions/dmfa/fr/2025-3/instructions/deductions/otheremployersreductions/partial_exemption_very_high_salaries.html
  -- SHA256 1723e3b09f03eb6af159c2a51a24acabe13d9dd1789437483f5f35cdf196bb74.
  let highReference := declaredHighReference2025 g
  let (serviceNum, serviceDen, serviceFactor) := declaredFractionService g i
  let fractionalService := serviceNum > 0
  let coreWage := if highBaseCeilingQ3 g then min w 340000 else w
  let coreGross := onssBase coreWage + onssModeration coreWage
  let eligible := (g.raw.getObjValAs? Bool "beStructuralEligibleFullTime").toOption.getD true
  let dated := (g.raw.getObjValAs? Bool "beStructuralDated2025FullQuartersConfirmed").toOption.getD false ||
    highBaseCeilingCalendar g
  -- RD 16.05.2003 art. 2 and ONSS 2025/3: «S = W» for a certified
  -- full-time Q3 occupation; a time-based notice period is separate.
  -- Q3 category-1 thresholds «11.233,89» and «9.360,00» apply once.
  -- https://www.socialsecurity.be/employer/instructions/dmfa/fr/2025-3/instructions/deductions/structuralreduction_targetgroupreductions/structuralreduction.html
  -- Held official copy SHA256 eeac11c127f520940f67efd37c93f0167548122f537afc890c122d6ff70a2ce0.
  let q3Only := g.entity != .company && g.household.adults.length == 1 &&
    (match g.raw.getObjVal? TaxKernel.K.«household».name with
     | .ok h => ((h.getObjValAs? Bool "bePayroll2025Q3OnlyFullTimeConfirmed").toOption.getD false ||
       (h.getObjValAs? Bool "bePayroll2025Q3OnlyFullTimeNoticeConfirmed").toOption.getD false)
     | .error _ => false) &&
    !(highBaseCeilingQ3 g) &&
    !((g.raw.getObjValAs? Bool "beAdditionalEmploymentEligible").toOption.getD false)
  let halfTimeSingle := g.entity != .company && g.household.adults.length == 1 &&
    (g.raw.getObjValAs? Bool "beStructuralQ32025HalfTimeConfirmed").toOption.getD false
  -- RD 16.05.2003 arts. 2-3: «S = W x (13 x U/H)». This separate flag
  -- certifies one category-1 worker at half time in four equal 2025 quarters.
  let halfTimeSingleDated := g.entity != .company && g.household.adults.length == 1 &&
    (g.raw.getObjValAs? Bool "beStructural2025DatedHalfTimeSingleConfirmed").toOption.getD false
  let nestedHalfTimeAll := match g.raw.getObjVal? TaxKernel.K.«household».name with
    | .ok j => (j.getObjValAs? Bool
        "beStructuralQ32025HalfTimeAllWorkersConfirmed").toOption.getD false
    | .error _ => false
  -- RD16May2003 arts.2(2)(g,i),3(2c): the same certified half-time
  -- service determines S and mu for one or two ordinary wage workers.
  -- The existing nested confirmation covers each declared occupation;
  -- use its dated 2025 quarter tables also for a single worker.
  let halfTime := (halfTimeSingle || halfTimeSingleDated ||
    (g.entity != .company && g.household.adults.length > 0 &&
      g.household.adults.length <= 2 && nestedHalfTimeAll)) &&
    !(highBaseCeilingQ3 g) &&
    !((g.raw.getObjValAs? Bool "beAdditionalEmploymentEligible").toOption.getD false)
  -- RD16May2003 art3(2°c): «S = W x (13 x U/H)»; a declared one-third
  -- Q3 reference wage 3W above S0=EUR11233.89 has no category1 credit.
  -- ONSS2025/3 official structural source/hash cited above. The nested input
  -- certifies every worker's full-quarter one-third hours and equal pay.
  let nestedOneThird := match g.raw.getObjVal? TaxKernel.K.«household».name with
    | .ok j => (j.getObjValAs? Bool
        "bePayrollQ32025OneThirdAllWorkersConfirmed").toOption.getD false
    | .error _ => false
  let qPay := pos w * 25
  let oneThird := g.entity != .company && g.household.adults.length > 0 &&
    g.household.adults.length <= 2 && nestedOneThird &&
    qPay > 327148 && 3 * qPay >= 1123389 &&
    !(highBaseCeilingQ3 g) &&
    !((g.raw.getObjValAs? Bool "beAdditionalEmploymentEligible").toOption.getD false)
  -- ONSS2025/3 ordinary category1 «19,88 %» and «modération salariale
  -- maximale de 5,12 %», each applied to Q3 pay and rounded to cents.
  -- https://www.socialsecurity.be/employer/instructions/dmfa/fr/2025-3/instructions/socialsecuritycontributions/contributions/ordinarycontributions.html
  -- SHA256 7cd0bd7f398d131a4057cace83a6074f2fd7c74768b63607dbd5b10f879dd848.
  let (calendarBase, calendarModeration) := calendarCappedCoreCents g w
  let (q3Base, q3Moderation) := q3CappedCoreCents g w
  let grossCents := if highBaseCeilingCalendar g then calendarBase + calendarModeration
    else if highBaseCeilingQ3 g then q3Base + q3Moderation
    else if q3Only then
      divR .halfUp (1988 * pos w * 100) 10000 +
      divR .halfUp (512 * pos w * 100) 10000
    else if fractionalService || halfTime || oneThird || highReference ||
        (dated && !(highBaseCeilingQ3 g)) then
      4 * (divR .halfUp (1988 * qPay) 10000 +
           divR .halfUp (512 * qPay) 10000)
    else 100 * coreGross
  -- RD16May2003 arts.2-3: the certified Q3 profile uses the Q3 table.
  let reduction := if highBaseCeilingQ3 g then structuralReductionCents2025 w
    else if q3Only then
      divR .halfUp (14 * pos (1123389 - pos w * 100)) 100 +
      divR .halfUp (15 * pos (936000 - pos w * 100)) 100
    else if fractionalService then
      structuralReductionCents2025DatedService w serviceNum serviceDen serviceFactor
    else if oneThird || highReference then 0
    else if halfTime then
      (if nestedHalfTimeAll || halfTimeSingleDated then structuralReductionCents2025DatedHalfTime w
       else structuralReductionCents2025Q3HalfTime w)
    else if eligible then
      (if dated then structuralReductionCents2025Dated w else structuralReductionCents2025 w)
    else 0
  let source := if highBaseCeilingCalendar g then
      "L1981art38§1/§3bis;LP18July2025art81;RD6October2025arts1/2/4;ONSS2026/3datedlimits:2025Q1Q2ordinary,Q3Q4EUR85000;2026Q1Q2EUR86700,Q3Q4EUR88434;CR1/61equalfullquarters;coreonly"
    else if q3Only then
      "RD16May2003art2;ONSS2025/3:certifiedfullQ3only,category1S=W,S011233.89/S29360,ordinary19.88%+5.12%,quartercentrounding"
    else if fractionalService then
      "RD16May2003arts2(2)(g,i),3(2c);ONSS2025/1-4:certifiedequalquarterfractionalservice,referenceS=W/mu,beta-by-mu,datedS0/S2,ordinary19.88%+5.12%,quartercentrounding"
    else if oneThird then
      "RD16May2003art3(2c);ONSS2025/3:certifiedone-thirdQ3,referenceS=3W>S011233.89,no structural credit;ordinary19.88%+5.12%,quartercentrounding"
    else if highReference then
      "RD16May2003art3(2c);ONSS2025/1-4:certifiedfulltimemonthlyreferenceabove3800,quarterSaboveS0allquarters,no structural credit;ordinary19.88%+5.12%,quartercentrounding"
    else if halfTime then
      (if nestedHalfTimeAll || halfTimeSingleDated then
        "RD16May2003arts2(2)(g,i),3(2c);ONSS2025/1-4:certifiedhalf-timeequalquarters,datedS0/S2,referenceS=2W,mu0.50,beta1.18;ordinary19.88%+5.12%,quartercentrounding"
       else "RD16May2003arts2(2)(g,i),3(2c);ONSS2025/3:certifiedhalf-timeQ3,referenceS=2W,mu0.50,beta1.18,category1S011233.89/S29360;ordinary19.88%+5.12%,quartercentrounding")
    else if highBaseCeilingQ3 g then
      "L29June1981art38§1;RD6October2025arts1/2/4;ONSS2025/3:Q3CR1/CR61coreceilingEUR85000,certifiedprofile;otherchargesfullbase"
    else if dated then
      "Loi-programme24December2002arts326/329-332;RD16May2003arts2/3;ONSS2025/1-/4:datedQ1Q2Q3Q4category1fullquarters;reductioncappedbycoredues"
    else "Loi-programme24December2002arts326/329-332;RD16May2003arts2/3,as amendedRD2July2025art1;ONSS2025/3:S011233.89,S29360,alpha0.14,gamma0.15;annualisedQ3fulltimecategory1;reductioncappedbycoredues"
  let core := [("Cotisation patronale de base et moderation apres reduction structurelle",
    divR .down (pos (grossCents - reduction)) 100, source)]
  -- Loi29June1981art38(3)(9),(3bis): additional1.60%, plus5.67% on that
  -- contribution. The4.27% category1 reduction does not apply to this addition.
  -- Eligibility includes the statutory prior-reference-period average>=10 and
  -- absence of the enumerated worker exemptions; currentheadcount alone is not used.
  let additional := (g.raw.getObjValAs? Bool "beAdditionalEmploymentEligible").toOption.getD false
  if additional then core ++ [("Cotisation supplementaire emploi et moderation",
    divR .down (pos w * 160 * 10567) 100000000,
    "Loi29June1981art38(3)(9),(3bis):1.60%additionalemployment plus5.67%moderationonthaticontribution;finalstatutoryeligibilitydeclared;notreducedbystructuralcredit")]
  else core

/-- Federal Belgium, declared category1 ordinary nonmanual full-quarter Q3 profile.
L2002arts326/329-332;RD2003arts2/3: «La multiplication alpha x (S0 - S) est arrondie au cent, 0,005 EUR étant arrondi à 0,01 EUR», likewise gamma.
Source originals/conditions: owners/BE/EMPLOYER_2026_SOURCE_PARAMETERS.json.
https://www.socialsecurity.be/employer/instructions/dmfa/fr/2026-3/instructions/deductions/structuralreduction_targetgroupreductions/structuralreduction.html;ONSS2026/3;SHA256 052965a4ad0baad48d63280d5c0273d2d60d678ce09f55e68ea6c4b7efe33a60
«R catégorie 1 = 0,1400 x ( 11.687,74 – S ) + 0,1600 x ( 9.738,14 - S )»
RD16May2003art2(3)(ebis): «A partir du deuxième trimestre 2026 [gamma] s'élève à 0,16». Current7July2026copySHA2560e38294c70466a4d35311064a0365e76d0f0c61f85830ddf70fbe4f9daa1d3e5.
Calendar quarters and partial service are not inferred. -/
def structuralReductionCents2026Q3 (w : Int) : Int :=
  let qCents := pos w * 25
  4 * (divR .halfUp (1400 * pos (1168774 - qCents)) 10000 +
       divR .halfUp (1600 * pos (973814 - qCents)) 10000)

/-- ONSS 2026 category1 dated structural schedules with four equal-pay
quarters. Q1 «0,1400 x (11.458,57 – S) + 0,1500 x (9.547,20 - S)»:
https://www.socialsecurity.be/employer/instructions/dmfa/fr/2026-1/instructions/deductions/structuralreduction_targetgroupreductions/structuralreduction.html
held SHA256 c19d072ce6914d8cb95ef160ff4452b447d760dcdcbd93fe1102f1926bf5ff94.
Q2 «0,1400 x (11.458,57 – S) + 0,1600 x (9.547,20 - S)»:
https://www.socialsecurity.be/employer/instructions/dmfa/fr/2026-2/instructions/deductions/structuralreduction_targetgroupreductions/structuralreduction.html
held SHA256 be02bbd5ac76cf482af26923b838e73590c958b857de50e77bd20c09bbd418fa.
Q3 «A partir du 3 ème trimestre 2026» and «0,1400 x (11.687,74 – S)
+ 0,1600 x (9.738,14 - S)»; the standing Q3 rule also applies in Q4:
https://www.socialsecurity.be/employer/instructions/dmfa/fr/2026-3/instructions/deductions/structuralreduction_targetgroupreductions/structuralreduction.html
held SHA256 052965a4ad0baad48d63280d5c0273d2d60d678ce09f55e68ea6c4b7efe33a60.
The /2026-4/ URL returned an Error 404 page on 27 Nov 2026; no later
published change was assumed. Quarter components and service factor round to
cents, with RD16May2003 arts2-3 beta conditions quoted above. -/
def structuralReductionCents2026DatedService (w num den factor : Int) : Int :=
  let qPay := pos w * 25
  -- RD16May2003 art.2(2°i): «Le résultat du calcul (13 x U/H) est
  -- arrondi au second chiffre après la virgule, 0,005 étant arrondi à 0,01»;
  -- then «S est arrondi au cent le plus proche». Round the hours multiplier first.
  let hoursRatio := divR .halfUp (100 * den) num
  let s := divR .halfUp (qPay * hoursRatio) 100
  let q1 := divR .halfUp (14 * pos (1145857 - s)) 100 +
    divR .halfUp (15 * pos (954720 - s)) 100
  let q2 := divR .halfUp (14 * pos (1145857 - s)) 100 +
    divR .halfUp (16 * pos (954720 - s)) 100
  let q3q4 := divR .halfUp (14 * pos (1168774 - s)) 100 +
    divR .halfUp (16 * pos (973814 - s)) 100
  -- L-programme24Dec2002 arts326/329: cap each complete calendar quarter
  -- at its ordinary dues. Existing fractional-service profiles are separate.
  let cap := ordinaryQuarterCoreCents w
  if num == den && num > 0 && factor == 10000 then
    min cap q1 + min cap q2 + 2 * min cap q3q4
  else
    divR .halfUp (factor * q1) 10000 +
      divR .halfUp (factor * q2) 10000 +
      2 * divR .halfUp (factor * q3q4) 10000

/-- Explicit qualification only; the existing2025default is retained separately. -/
def declaredEmployerProfile26 (g : CanonGlobal) : Bool :=
  let (num0, _, _) := declaredFractionService g 0
  let (num1, _, _) := declaredFractionService g 1
  (g.raw.getObjValAs? Bool "beStructuralEligibleFullTime").toOption.getD false ||
  (g.raw.getObjValAs? Bool "beAdditionalEmploymentEligible").toOption.getD false ||
  num0 > 0 || num1 > 0

def contributionAmounts2026 (g : CanonGlobal) (w : Int) (i : Nat := 0) : List (String × Int × String) :=
  -- Income 2026 Q3: ONSS 2026/3 publishes the indexed quarterly limit EUR88,434.
  let coreWage := if highBaseCeilingQ3 g then min w 353736 else w
  let gross := onssBase coreWage + onssModeration coreWage
  let (serviceNum, serviceDen, serviceFactor) := declaredFractionService g i
  let fractionalService := serviceNum > 0
  let structural := (g.raw.getObjValAs? Bool "beStructuralEligibleFullTime").toOption.getD false
  let calendarFull := structural && g.entity != .company && !(highBaseCeilingQ3 g)
  -- ONSS2026/3 art38 ordinary rates; retain cents through the quarterly cap.
  let (calendarBase, calendarModeration) := calendarCappedCoreCents g w
  let (q3Base, q3Moderation) := q3CappedCoreCents g w
  let grossCents := if highBaseCeilingCalendar g then calendarBase + calendarModeration
    else if highBaseCeilingQ3 g then q3Base + q3Moderation
    else if fractionalService || calendarFull then
      4 * ordinaryQuarterCoreCents w
    else 100 * gross
  -- RD16May2003 arts.2-3; ONSS2026/3 «R catégorie 1»:
  -- use that quarter for the explicitly annualised Q3 profile.
  let reduction := if highBaseCeilingQ3 g then structuralReductionCents2026Q3 w
    else if fractionalService then
      structuralReductionCents2026DatedService w serviceNum serviceDen serviceFactor
    else if structural && g.entity != .company then
      structuralReductionCents2026DatedService w 1 1 10000
    else if structural then structuralReductionCents2026Q3 w else 0
  let core := [("Cotisation patronale de base et moderation apres reduction structurelle",
    divR .down (pos (grossCents - reduction)) 100,
    (if highBaseCeilingCalendar g then
      "L1981art38§1/§3bis;ONSS2026/3datedlimits:Q1Q2EUR86700,Q3Q4EUR88434;CR1/61equalfullquarters;coreonly;publishedceilingeffective1July"
     else if highBaseCeilingQ3 g then
      "L29June1981art38§1;ONSS2026/3:Q3CR1/CR61indexedcoreceilingEUR88434,certifiedprofile;otherchargesfullbase"
     else
      (if fractionalService || (structural && g.entity != .company) then
        "L2002arts326/329-332;RD2003arts2/3;ONSS2026/1-3:certifiedequalquarters,datedQ1Q2Q3andstandingQ4category1S0/S2,servicebeta;quartercentrounding"
       else "L2002arts326/329-332;RD2003arts2/3;ONSS2026/3 datedQ3 ordinarycategory1 full-quarter profile,expliciteligibility;separatecomplementcentrounding;corecap")))]
  let additional := (g.raw.getObjValAs? Bool "beAdditionalEmploymentEligible").toOption.getD false
  -- L1981art38§3(9): «1,60 p.c. du montant de la rémunération du travailleur».
  -- §3bis: «5,67 %»; «La diminution du taux ... n'est pas d'application à ces cotisations».
  -- Current1June2026copySHA2565267a2cdf8e69b42c4db76207ca75aaa0ef972ba42698c5184e6c7a0e1a5eabb;
  -- https://www.ejustice.just.fgov.be/eli/loi/1981/06/29/1981001048/justel
  if additional then core ++ [("Cotisation supplementaire emploi et moderation",
    divR .down (pos w * 160 * 10567) 100000000,
    "L1981art38§3(9),§3bis:1.60%plus5.67%onthaticontribution;statutoryhistoricaverage/workerexemptionsdeclared;structuralcreditnotappliedtothisaddition")]
  else core

/-- On the household's wages: each adult, each contribution (borne by the employer). -/
def householdCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).flatMap fun (a, i) =>
    if g.year == 2025 then
      let amounts := contributionAmounts2025 g a.wages i
      let coreDue := match amounts with
        | (_, due, _) :: _ => due
        | [] => 0
      -- ONSS 2025/3: «diminué ... à 19,88 %» for category 1 base; wage
      -- moderation «diminué de 5,67 % à 4,27 %» on pay plus base.
      -- https://www.socialsecurity.be/employer/instructions/dmfa/fr/2025-3/instructions/socialsecuritycontributions/contributions/ordinarycontributions.html
      -- Official quarter 2025/3 copy SHA256 7cd0bd7f398d131a4057cace83a6074f2fd7c74768b63607dbd5b10f879dd848.
      -- Global Charge amounts are whole euros; the existing model truncates each
      -- statutory gross separately. The structural credit is allocated to base
      -- then moderation only when eligible; total due remains the amount from
      -- contributionAmounts2025. A false eligibility flag leaves both credits zero.
      let baseGross := if highBaseCeilingCalendar g || highBaseCeilingQ3 g then
          qualifiedCoreBaseGross g a.wages
        else onssBase a.wages
      -- Certified Q3 fractional-service profiles calculate base and moderation
      -- separately to cents each quarter. Assign their whole-euro aggregation
      -- remainder to moderation so the two Global charges sum to coreDue.
      let q3SingleHalf := g.household.adults.length == 1 &&
        ((g.raw.getObjValAs? Bool "beStructuralQ32025HalfTimeConfirmed").toOption.getD false ||
         (g.raw.getObjValAs? Bool "beStructural2025DatedHalfTimeSingleConfirmed").toOption.getD false)
      let q3NestedHalf := match g.raw.getObjVal? TaxKernel.K.«household».name with
        | .ok j => (j.getObjValAs? Bool
            "beStructuralQ32025HalfTimeAllWorkersConfirmed").toOption.getD false
        | .error _ => false
      let q3NestedThird := match g.raw.getObjVal? TaxKernel.K.«household».name with
        | .ok j => (j.getObjValAs? Bool
            "bePayrollQ32025OneThirdAllWorkersConfirmed").toOption.getD false
        | .error _ => false
      let q3Only := g.household.adults.length == 1 &&
        (match g.raw.getObjVal? TaxKernel.K.«household».name with
         | .ok h => ((h.getObjValAs? Bool "bePayroll2025Q3OnlyFullTimeConfirmed").toOption.getD false ||
       (h.getObjValAs? Bool "bePayroll2025Q3OnlyFullTimeNoticeConfirmed").toOption.getD false)
         | .error _ => false) &&
        !(highBaseCeilingQ3 g) &&
        !((g.raw.getObjValAs? Bool "beAdditionalEmploymentEligible").toOption.getD false)
      let q3Pay := if q3Only then pos a.wages * 100 else pos a.wages * 25
      let (serviceNum, _, _) := declaredFractionService g i
      let q3Special := highBaseCeilingCalendar g || highBaseCeilingQ3 g || q3Only || serviceNum > 0 || declaredHighReference2025 g ||
        -- ONSS2025/1-4: confirmed calendar quarters use quarterly gross cents.
        ((g.raw.getObjValAs? Bool "beStructuralDated2025FullQuartersConfirmed").toOption.getD false &&
         !(highBaseCeilingQ3 g)) ||
        (!(highBaseCeilingQ3 g) &&
         !((g.raw.getObjValAs? Bool "beAdditionalEmploymentEligible").toOption.getD false) &&
         -- ONSS2025/3 ordinary category1 19.88% + 5.12%, rounded
         -- each quarter: apply the same one/two-worker half-time profile
         -- here as in RD16May2003 arts.2-3 structural relief above.
         (q3SingleHalf ||
          ((g.household.adults.length == 1 || g.household.adults.length == 2) && q3NestedHalf) ||
          ((g.household.adults.length == 1 || g.household.adults.length == 2) &&
           q3NestedThird && q3Pay > 327148 && 3 * q3Pay >= 1123389)))
      let q3GrossCents := (if q3Only then 1 else 4) *
        (divR .halfUp (1988 * q3Pay) 10000 +
         divR .halfUp (512 * q3Pay) 10000)
      let moderationGross := if q3Special then
          divR .down q3GrossCents 100 - baseGross
        else onssModeration a.wages
      -- L29.06.1981 art.38 §1 exempts both §3 base and §3bis moderation
      -- on Q3 CR1/CR61 pay above the certified quarterly limit. Keep each
      -- ceiling credit on its own charge, then allocate structural relief.
      let cappedWage := if highBaseCeilingQ3 g then min a.wages 340000 else a.wages
      let (calendarBase, calendarModeration) := calendarCappedCoreCents g a.wages
      let (q3Base, q3Moderation) := q3CappedCoreCents g a.wages
      let cappedBase := if highBaseCeilingCalendar g then divR .down calendarBase 100
        else if highBaseCeilingQ3 g then divR .down q3Base 100
        else onssBase cappedWage
      let cappedModeration := if highBaseCeilingCalendar g then
          divR .down (calendarBase + calendarModeration) 100 - cappedBase
        else if highBaseCeilingQ3 g then
          divR .down (q3Base + q3Moderation) 100 - cappedBase
        else if q3Special then moderationGross else onssModeration cappedWage
      let structuralCredit := cappedBase + cappedModeration - coreDue
      let baseStructuralCredit := min cappedBase structuralCredit
      let baseCredit := baseGross - cappedBase + baseStructuralCredit
      let moderationCredit := moderationGross - cappedModeration + structuralCredit - baseStructuralCredit
      let core :=
        [charge .sscEmployer "Cotisation patronale de base (secteur privé, catégorie 1)"
          a.wages id (fun _ => baseGross) (credit := baseCredit)
          (event := s!"adult {i + 1}") (level := .social) (bearer := .employer)
          (statute := "Loi-programme(I)24.12.2002 art.330; ONSS 2025/3 19,88%; gross before structural reduction"),
         charge .sscEmployer "Cotisation de modération salariale"
          a.wages id (fun _ => moderationGross) (credit := moderationCredit)
          (event := s!"adult {i + 1}") (level := .social) (bearer := .employer)
          (statute := "Loi29.06.1981 art.38 §3bis; ONSS 2025/3 4,27% on wage plus base; gross before structural reduction")]
      core ++ (amounts.drop 1).map (fun (nm, due, st) =>
        charge .sscEmployer nm a.wages id (fun _ => due) (event := s!"adult {i + 1}")
          (level := .social) (bearer := .employer) (statute := st))
    else if g.year == 2026 && declaredEmployerProfile26 g then
      let amounts := contributionAmounts2026 g a.wages i
      let coreDue := match amounts with
        | (_, due, _) :: _ => due
        | [] => 0
      -- Loi-programme(I) 24.12.2002 art. 330 and ONSS 2026/3:
      -- «19,88 %» base and «4,27 %» moderation on wage plus base.
      -- RD 16.05.2003 arts. 2-3 and ONSS 2026/3 «R catégorie 1 =
      -- 0,1400 x (11.687,74 – S) + 0,1600 x (9.738,14 - S)»;
      -- allocate the dated structural reduction as credit on gross charges.
      -- https://www.socialsecurity.be/employer/instructions/dmfa/fr/2026-3/instructions/deductions/structuralreduction_targetgroupreductions/structuralreduction.html
      -- Held official SHA256 052965a4ad0baad48d63280d5c0273d2d60d678ce09f55e68ea6c4b7efe33a60.
      let baseGross := if highBaseCeilingCalendar g || highBaseCeilingQ3 g then
          qualifiedCoreBaseGross g a.wages
        else onssBase a.wages
      let (serviceNum, _, _) := declaredFractionService g i
      let qPay := pos a.wages * 25
      let yearGrossCents := 4 * (divR .halfUp (1988 * qPay) 10000 +
        divR .halfUp (512 * qPay) 10000)
      -- L-programme2002 arts326/329 and ONSS2026 ordinary rates:
      -- keep the same quarterly gross total used by the calendar calculation.
      let quarterGross := highBaseCeilingQ3 g || serviceNum > 0 ||
        ((g.raw.getObjValAs? Bool "beStructuralEligibleFullTime").toOption.getD false &&
         !(highBaseCeilingQ3 g))
      let moderationGross := if quarterGross then
          divR .down yearGrossCents 100 - baseGross
        else onssModeration a.wages
      let cappedWage := if highBaseCeilingQ3 g then min a.wages 353736 else a.wages
      let (calendarBase, calendarModeration) := calendarCappedCoreCents g a.wages
      let (q3Base, q3Moderation) := q3CappedCoreCents g a.wages
      let cappedBase := if highBaseCeilingCalendar g then divR .down calendarBase 100
        else if highBaseCeilingQ3 g then divR .down q3Base 100
        else onssBase cappedWage
      let cappedModeration := if highBaseCeilingCalendar g then
          divR .down (calendarBase + calendarModeration) 100 - cappedBase
        else if highBaseCeilingQ3 g then
          divR .down (q3Base + q3Moderation) 100 - cappedBase
        else if quarterGross then moderationGross else onssModeration cappedWage
      let structuralCredit := pos (cappedBase + cappedModeration - coreDue)
      let baseStructuralCredit := min cappedBase structuralCredit
      let baseCredit := baseGross - cappedBase + baseStructuralCredit
      let moderationCredit := moderationGross - cappedModeration +
        structuralCredit - baseStructuralCredit
      let core :=
        [charge .sscEmployer "Cotisation patronale de base (secteur privé, catégorie 1)"
          a.wages id (fun _ => baseGross) (credit := baseCredit)
          (event := s!"adult {i + 1}") (level := .social) (bearer := .employer)
          (statute := "Loi-programme(I)24.12.2002 art.330; ONSS 2026/3 19,88%; gross before dated structural reduction"),
         charge .sscEmployer "Cotisation de modération salariale"
          a.wages id (fun _ => moderationGross) (credit := moderationCredit)
          (event := s!"adult {i + 1}") (level := .social) (bearer := .employer)
          (statute := "Loi29.06.1981 art.38 §3bis; ONSS 2026/3 4,27% on wage plus base; gross before dated structural reduction")]
      core ++ (amounts.drop 1).map (fun (nm, due, st) =>
        charge .sscEmployer nm a.wages id (fun _ => due)
          (event := s!"adult {i + 1}") (level := .social)
          (bearer := .employer) (statute := st))
    else
      contribs.map fun (nm, f, o, st) =>
        charge o nm a.wages id (fun x => f x) (event := s!"adult {i + 1}") (level := .social)
          (bearer := .employer) (statute := st)

/-- On a company's payroll, spread evenly over its employees. -/
def companyCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let n : Int := max 1 (g.company.employees : Int)
  let avg := g.company.payroll / n
  let q3Confirmed := (g.raw.getObjValAs? Bool "bePayrollQ3FullQuarterCategory1Confirmed").toOption.getD false
  -- Income 2025, Q3 only: a declared full-quarter category-1 equal-pay payroll.
  -- Loi 29.06.1981 art. 38 § 2: «7,5 p.c.», «1,15 p.c.», «0,87 p.c.»,
  -- «3,55 p.c.» employee contributions (13.07% together). Official Justel copy:
  -- https://www.ejustice.just.fgov.be/eli/loi/1981/06/29/1981001048/justel
  -- SHA256 5267a2cdf8e69b42c4db76207ca75aaa0ef972ba42698c5184e6c7a0e1a5eabb.
  -- ONSS 2025/3 work bonus: «> 3.271,48 0,00» for employee monthly reference pay.
  -- https://www.socialsecurity.be/employer/instructions/dmfa/fr/2025-3/instructions/deductions/workers_reductions/workbonus.html
  -- SHA256 df862a492baa35477498f5015927e4feaa04c5be680f3f3af371fc8f8f2c2ea6.
  -- ONSS 2025/3 structural category 1: «0,1400 x (11.233,89 – S) +
  -- 0,1500 x (9.360,00 - S)»; both complements vanish above S0.
  -- https://www.socialsecurity.be/employer/instructions/dmfa/fr/2025-3/instructions/deductions/structuralreduction_targetgroupreductions/structuralreduction.html
  -- SHA256 eeac11c127f520940f67efd37c93f0167548122f537afc890c122d6ff70a2ce0.
  -- Annual company payroll remains the default; this branch requires a declared
  -- Q3 amount, full service, equal employee pay and wages above both bonus limits.
  let q3High := g.company.payroll % n == 0 && avg * 100 > 1123389 &&
    avg * 100 > 3 * 327148
  if g.year == 2025 && q3Confirmed then
    if !q3High then [] else
      [charge .sscEmployee "Cotisations personnelles ordinaires, trimestre 3"
         g.company.payroll id (fun _ => n * (avg * 1307 / 10000))
         (event := "payroll Q3") (level := .social) (bearer := .withheld)
         (statute := "Loi29.06.1981 art.38 §2; ONSS 2025/3 work bonus zero above monthly EUR3271.48"),
       charge .sscEmployer "Cotisation patronale de base, trimestre 3"
         g.company.payroll id (fun _ => n * onssBase avg)
         (event := "payroll Q3") (level := .social)
         (statute := "Loi-programme24.12.2002 art.330; ONSS 2025/3 19.88%, structural reduction zero above S0"),
       charge .sscEmployer "Cotisation de moderation salariale, trimestre 3"
         g.company.payroll id (fun _ => n * onssModeration avg)
         (event := "payroll Q3") (level := .social)
         (statute := "Loi29.06.1981 art.38 §3bis; ONSS 2025/3 4.27% on wage plus employer base")]
  else if g.year == 2025 then
    (contributionAmounts2025 g avg).map fun (nm, due, st) =>
      charge .sscEmployer nm g.company.payroll id (fun _ => n * due) (event := "payroll")
        (level := .social) (statute := st)
  else if g.year == 2026 && declaredEmployerProfile26 g then
    (contributionAmounts2026 g avg).map fun (nm, due, st) =>
      charge .sscEmployer nm g.company.payroll id (fun _ => n * due) (event := "payroll")
        (level := .social) (statute := st)
  else
    contribs.map fun (nm, f, o, st) =>
      charge o nm g.company.payroll id (fun _ => n * f avg) (event := "payroll") (level := .social)
        (statute := st)

/-- AR n°38 du 27.07.1967 art.12 §1: «Les cotisations ainsi établies sont dues,
même s'il n'a pas été réalisé de bénéfices ... pour l'année de cotisation».
Official Justel consolidation captured 26.11.2026:
https://www.ejustice.just.fgov.be/cgi_loi/article.pl?language=fr&numac_search=1967072702
SHA256 e635aa0cbe948cd38b3c94d0490b399b74c3031439396d51b28e3ffb9e2d7009.
INASTI, Cotisations 2026 pp.2–3, continuing «Indépendant en activité
principale», definitive 2026: «20,50 % ... sur un revenu minimum de 17.374,08
EUR» and «cotisation trimestrielle minimum 890,42». Four full quarters give
EUR3,561.68, rounded to EUR3,562 in Global Charge whole-euro fields. Above
the floor the same 2026 table says «20,50 % ... n'excédant pas 75.024,54 EUR»,
«14,16 % ... sans excéder 110.562,42 EUR» and «cotisation trimestrielle maximum
5.103,05». Those bands continue the ordinary liability above the minimum.
https://www.rsvz-inasti.fgov.be/sites/rsvz/files/2024-01/folder_cotisations_sociales.pdf
SHA256 49848ac79ba1deb7c69e4bb07b71c79b684ce47cd7cad01199af92d840e97148.
The explicit input flag certifies continuing principal activity during all
four 2026 quarters, no starter, secondary, student or pension status, and no
reduced payment decision. The covered profile has one adult, or two adults
with exactly one independent income; the selected worker has no wages or pension.
The other adult's income does not determine this worker's status. This is definitive
liability before fund fees; PIT deductibility requires separate confirmation
of the profit base and is not inferred from this charge alone. -/
def principalIndependentAnnual2026 (income : Int) : Int :=
  let p := pos income * 100
  -- ARno38 art.15 §1: «Les cotisations sont dues par quart»;
  -- AR19.12.1967 art.53: «arrondi à l'unité supérieure lorsque la première
  -- décimale est de cinq au moins». INASTI2026 p3 gives quarterly minimum
  -- «890,42», maximum «5.103,05», rates «20,50 %» then «14,16 %».
  let quarterCents := max 89042 (min 510305
    (divR .halfUp (2050 * min p 7502454 +
      1416 * pos (min p 11056242 - 7502454)) 40000))
  divR .halfUp (4 * quarterCents) 100

/-- AR n°38 du 27.07.1967 art. 12 §2; INASTI Cotisations 2026 p. 5,
«Indépendant en activité complémentaire», definitive annual net base:
«inférieur à 1.922,16 EUR 0»; from that amount «20,50 % sur la partie du
revenu professionnel ... n'excédant pas 75.024,54 EUR», then «14,16 %» to
EUR110562.42, quarterly minimum «98,51» and maximum «5.103,05».
https://www.rsvz-inasti.fgov.be/sites/rsvz/files/2024-01/folder_cotisations_sociales.pdf
Held 2026 official PDF SHA256 49848ac79ba1deb7c69e4bb07b71c79b684ce47cd7cad01199af92d840e97148.
The caller certifies continuing supplementary status for all four quarters,
that the amount is the definitive net contribution base, no exemption or
reduced-payment decision, and excludes fund-management charges. -/
def secondaryIndependentAnnual2026 (income : Int) : Int :=
  let p := pos income * 100
  -- ARno38 art. 15 §1: «Les cotisations sont dues par quart dans le
  -- courant de chaque trimestre civil». AR19.12.1967 art. 53:
  -- «arrondi à l'unité supérieure lorsque la première décimale est de cinq au moins».
  -- Round each quarterly obligation before summing four complete quarters.
  -- https://www.ejustice.just.fgov.be/eli/arrete/1967/12/19/1967121910/justel
  -- Held official copy fetched 27-11-2026; applies in income 2025/2026:
  -- SHA256 d56f19769cfc1fe1fdcf2ee6cb43e5919bbe9afe4025c263b4ec146b9dab6d6f.
  let quarterCents := if p < 192216 then 0 else
    max 9851 (min 510305
      (divR .halfUp (2050 * min p 7502454 +
        1416 * pos (min p 11056242 - 7502454)) 40000))
  divR .halfUp (4 * quarterCents) 100

/-- AR no38 du 27.07.1967 art.12 §1: «20,50 p.c.» to «15.831,12 EUR»,
then «14,16 p.c.» to «23.330,06 EUR», with minimum «3.666,15 EUR»;
art.14 §1 indexes those statutory bases. Held Justel consolidation:
global/owners/BE/plci_social_status_ar38.html
https://www.ejustice.just.fgov.be/cgi_loi/article.pl?language=fr&numac_search=1967072702
SHA256 e635aa0cbe948cd38b3c94d0490b399b74c3031439396d51b28e3ffb9e2d7009.
For 2025, AR29.11.2024 art.1(2°): «la fraction visée à l'article 14,
§ 1er ... est fixée à 662,28/142,75»; art.2: «le 1er janvier 2025».
Published Moniteur belge10.12.2024, NUMAC2024205904:
https://www.ejustice.just.fgov.be/eli/arrete/2024/11/29/2024205904/moniteur
Held jobs/ownbeb/ar20241129-index2025.html
SHA256 98114956ec0309c9b70a92a30305e47cb5e18a1f9186b09f1043d3dc3e4322c9.
Compute each indexed base from that year's published fraction; do not carry
2026 amounts into 2025. The indexed minimum independently matches INASTI:
«Année de revenus ... 2025 17.008,88 euros» at
https://www.inasti.be/fr/chiffres-montants-et-limites
SHA256 2894e0c87f90b8dfc25939763d3baa52dc6eea6726173d2d022ad2ea3662e7b2.
AR19.12.1967 art.53: «arrondi à l'unité supérieure lorsque la première
décimale est de cinq au moins»; quarterly amounts use cents, then four
quarters are reported in the Global Charge whole-euro unit. Full-year
continuing principal status and definitive net base are certified by caller;
no starter, student, pension, supplementary or reduced-payment status. -/
def principalIndependentAnnual2025 (income : Int) : Int :=
  -- AR29.11.2024 art.1(2°), in force2025: «662,28/142,75».
  let indexed := fun (cents : Int) => divR .halfUp (cents * 66228) 14275
  let floor := indexed 366615 -- ARno38 art.12 §1: «3.666,15 EUR».
  let band := indexed 1583112 -- ARno38 art.12 §1(1°): «15.831,12 EUR».
  let ceiling := indexed 2333006 -- ARno38 art.12 §1(2°): «23.330,06 EUR».
  let p := max floor (pos income * 100)
  -- ARno38 art.12 §1: «20,50 p.c.» and «14,16 p.c.»; four full quarters.
  let quarterCents := divR .halfUp
    (2050 * min p band + 1416 * pos (min p ceiling - band)) 40000
  divR .halfUp (4 * quarterCents) 100

def principalIndependentCharges (g : CanonGlobal) : List Charge :=
  -- The global input may declare status at the root (existing profile) or
  -- within household, where the 2026 PIT art. 52(7°) profile reads it.
  let key := "bePrincipalIndependentContinuingFourQuartersConfirmed"
  let atRoot := (g.raw.getObjValAs? Bool key).toOption.getD false
  let atHousehold := match g.raw.getObjVal? TaxKernel.K.«household».name with
    | .ok j => (j.getObjValAs? Bool key).toOption.getD false
    | .error _ => false
  let confirmed := atRoot || atHousehold
  -- AR no38 art.12 §1 and AR29.11.2024 art.1(2°): definitive 2025 liability.
  if (g.year != 2025 && g.year != 2026) || g.entity == .company || !confirmed then [] else
  let annual := if g.year == 2025 then principalIndependentAnnual2025
    else principalIndependentAnnual2026
  let statute := if g.year == 2025 then
      "ARno38of27July1967art12§1,14§1;AR29Nov2024art1(2°),2:2025index662.28/142.75;ordinary20.50%then14.16%;certifiedcontinuingprincipalstatusanddefinitivenetbase;fundfeesexcluded"
    else
      "ARno38of27July1967art12§1;INASTI Cotisations2026 pp2-3:minimum EUR890.42 per quarter on floor EUR17374.08, then 20.50% to EUR75024.54 and 14.16% to EUR110562.42, maximum EUR5103.05 per quarter; certified continuing status; fund fees excluded"
  match g.household.adults with
  | [a] =>
    if a.wages == 0 && a.pension == 0 then
      [charge .sscSelf s!"Cotisation sociale definitive de l'independant principal, {g.year}"
        a.selfEmployment id (fun _ => annual a.selfEmployment)
        (event := s!"four complete {g.year} quarters") (level := .social)
        (statute := statute)]
    else []
  | [a, b] =>
    if a.selfEmployment > 0 && a.wages == 0 && a.pension == 0 &&
      -- ARno38 art.12 §§1-2: «L'assujetti ... exerce ... une autre activité»;
      -- status concerns this worker, not the other adult's wages or pension.
      b.selfEmployment == 0 then
      [charge .sscSelf s!"Cotisation sociale definitive de l'independant principal, {g.year}"
        a.selfEmployment id (fun _ => annual a.selfEmployment)
        (event := s!"four complete {g.year} quarters") (level := .social)
        (statute := statute)]
    else if b.selfEmployment > 0 && b.wages == 0 && b.pension == 0 &&
      -- ARno38 art.12 §§1-2: the other adult's income does not set status.
      a.selfEmployment == 0 then
      [charge .sscSelf s!"Cotisation sociale definitive de l'independant principal, {g.year}"
        b.selfEmployment id (fun _ => annual b.selfEmployment)
        (event := s!"four complete {g.year} quarters") (level := .social)
        (statute := statute)]
    else []
  | _ => []

/-- Supplementary self-employment, separately certified from wage service.
AR n°38 of 27 July 1967 art. 12 §2: «L'assujetti qui, en dehors de
l'activité donnant lieu à l'assujettissement au présent arrêté, exerce
habituellement et en ordre principal une autre activité professionnelle»;
above the indexed exemption, the first income band owes «20,50 p.c.».
Official consolidated text, updated 01 June 2026; rate effective 01 January 2018:
https://www.ejustice.just.fgov.be/cgi_loi/change_lg.pl?language=fr&la=F&cn=1967072701&table_name=loi
SHA256 54a03b6787dbe0c9ff194a76d3e160348b523e726dbcf0b290cbe2b41e654f51.
For income year 2025 the indexed exemption and both contribution bands
are computed from AR29.11.2024 art.1(2°), «662,28/142,75», in force under
art.2 «le 1er janvier 2025». AR n°38 art.12 §2 says «n'est redevable
d'aucune cotisation si ... n'atteignent pas 405,60 euros», then «20,50 p.c.»
through «15.831,12 EUR» and «14,16 p.c.» through «23.330,06 EUR».
Official Moniteur https://www.ejustice.just.fgov.be/eli/arrete/2024/11/29/2024205904/moniteur
held SHA256 98114956ec0309c9b70a92a30305e47cb5e18a1f9186b09f1043d3dc3e4322c9.
The input confirms supplementary status for all four quarters and the
definitive annual net base; fund fees and reduced-payment decisions are excluded. -/
def secondaryIndependentAnnual2025 (income : Int) : Int :=
  let indexed := fun (cents : Int) => divR .halfUp (cents * 66228) 14275
  let exempt := indexed 40560
  let band := indexed 1583112
  let ceiling := indexed 2333006
  let p := pos income * 100
  if p < exempt then 0 else
    let quarterCents := divR .halfUp
      (2050 * min p band + 1416 * pos (min p ceiling - band)) 40000
    divR .halfUp (4 * quarterCents) 100

def secondaryIndependentCharges (g : CanonGlobal) : List Charge :=
  let key := "beSecondaryIndependentNetBaseFourQuartersConfirmed"
  let confirmed := (g.raw.getObjValAs? Bool key).toOption.getD false ||
    (match g.raw.getObjVal? TaxKernel.K.«household».name with
     | .ok j => (j.getObjValAs? Bool key).toOption.getD false
     | .error _ => false)
  if (g.year != 2025 && g.year != 2026) || g.entity == .company || !confirmed then [] else
  -- ARno38 art. 12 §2 (income 2025/2026): «l'assujetti est redevable
  -- des cotisations annuelles suivantes» on «ses revenus professionnels».
  -- Each certified supplementary worker has a separate contribution base;
  -- a second household adult does not remove the first worker's charge.
  -- Held official Justel consolidation, rate effective 01-01-2018:
  -- https://www.ejustice.just.fgov.be/cgi_loi/article.pl?language=fr&numac_search=1967072702
  -- SHA256 e635aa0cbe948cd38b3c94d0490b399b74c3031439396d51b28e3ffb9e2d7009.
  -- The existing household confirmation certifies each covered worker's
  -- status and definitive net base; support is limited to one/two adults.
  if g.household.adults.length > 2 then [] else
  g.household.adults.flatMap fun a =>
    if a.wages > 0 && a.selfEmployment > 0 && a.pension == 0 then
      if g.year == 2025 then
        [charge .sscSelf "Cotisation sociale definitive de l'independant complementaire, 2025"
          a.selfEmployment id (fun _ => secondaryIndependentAnnual2025 a.selfEmployment)
          (event := "four complete 2025 quarters") (level := .social)
          (statute := "ARno38of27July1967art12§2;AR29Nov2024art1(2°),2:2025index662.28/142.75,exemption405.60,bands20.50%to15831.12and14.16%to23330.06;certifiedsupplementarystatusanddefinitivenetbase;fundfeesexcluded")]
      else
        [charge .sscSelf "Cotisation sociale definitive de l'independant complementaire, 2026"
          a.selfEmployment id (fun _ => secondaryIndependentAnnual2026 a.selfEmployment)
          (event := "four complete 2026 quarters") (level := .social)
          (statute := "ARno38of27July1967art12§2;INASTI Cotisations2026 p5:netbasebelowEUR1922.16zero,then20.50%toEUR75024.54,14.16%toEUR110562.42,quarterlyminimumEUR98.51/maximumEUR5103.05;certifiedsupplementarystatusandnetbase;fundfeesexcluded")]
    else []

-- Loi coordonnée du 14 juillet 1994 art. 191, al. 1er, 7°:
-- «une retenue de 3,55 % effectuée sur les pensions légales,
-- réglementaires ou statutaires de vieillesse, de retraite, d'ancienneté,
-- de survie». Official Justel consolidation fetched 27 November 2026 UTC:
-- https://www.ejustice.just.fgov.be/eli/loi/1994/07/14/1994071451/justel
-- Held SHA256 8b1c428d72952b6e6d5a962f630f6253edffe84f92c687e0d8e0341199e2fe62.
-- Applies in income years 2025 and 2026. The explicit household input
-- certifies one Belgian statutory old-age pensioner, twelve gross payments,
-- full domestic health coverage and full-rate withholding above any floor.
-- Other pension types, threshold transitions and partial years need their
-- own facts; the separate PIT treatment of this withheld amount is not
-- established by this social charge.
def pensionHealthCharges (g : CanonGlobal) : List Charge :=
  let key := "bePensionHealthFullRateStatutoryOldAgeConfirmed"
  let confirmed := (g.raw.getObjValAs? Bool key).toOption.getD false ||
    (match g.raw.getObjVal? TaxKernel.K.«household».name with
     | .ok h => (h.getObjValAs? Bool key).toOption.getD false
     | .error _ => false)
  if (g.year != 2025 && g.year != 2026) || g.entity == .company || !confirmed then [] else
  match g.household.adults with
  | [a] =>
    if a.pension > 0 && a.wages == 0 && a.selfEmployment == 0 then
      [charge .sscEmployee "Retenue assurance soins de santé sur pension légale"
        a.pension id (fun p => divR .halfUp (355 * p) 10000)
        (event := s!"twelve gross pension payments, {g.year}")
        (level := .social) (bearer := .withheld)
        (statute := "L14July1994art191al1(7):3.55percentoncoveredstatutoryoldagepension;certifiedfullrate12months,domesticcoverage,noexemption;income2025and2026")]
    else []
  | _ => []

/-- Solidarity contribution on pensions (2 Dec 2026). Loi du 30 mars 1994 portant des dispositions sociales
art. 68 § 2: «une retenue dont le montant est fixé conformément au tableau ..., compte tenu, d'une part, du montant
total mensuel brut de l'ensemble des pensions légales et des pensions complémentaires ... et, d'autre part, de la
qualité du bénéficiaire». Table at pivot index 114,89 (bénéficiaire isolé): 0 to 1.711,72; (P - 1.711,72) x 50 % to
1.764,65; P x 0,015 to 1.895,87; 28,44 + (P - 1.895,87) x 50 % to 1.915,62; P x 0,02 from 1.915,63; with family
charge 1.978,96 / 2.040,15 / 2.168,84 (32,53) / 2.191,43; «Les montants repris dans le tableau sont liés à
l'indice-pivot 114,89 et sont adaptés de la même manière que les pensions». Amounts in cents below are the indexed
table of the Service fédéral des Pensions «à partir du 01.09.2026 à l'indice 186,83» (isolated 3.356,17 / 3.459,95 /
3.717,23 (55,76) / 3.755,96; family charge 3.880,15 / 4.000,12 / 4.252,44 (63,79) / 4.296,74), used for the twelve
payments of 2026: the months before September had bands one index step (2 %) lower, which changes nothing for a
monthly pension above the last band. -/
def pensionSolidarityMonthlyCents (familyCharge : Bool) (p : Int) : Int :=
  let (a, b, c, d, k) : Int × Int × Int × Int × Int :=
    if familyCharge then (388015, 400012, 425244, 429674, 6379) else (335617, 345995, 371723, 375596, 5576)
  if p ≤ a then 0
  else if p ≤ b then divR .halfUp (p - a) 2
  else if p ≤ c then divR .halfUp (15 * p) 1000
  else if p ≤ d then divR .halfUp (p - c) 2 + k
  else divR .halfUp (2 * p) 100

/-- One charge per pensioner. A married pensioner whose spouse has no pension, wage or self-employment income is
taken as a beneficiary with family charge (art. 68 § 1 e); every other pensioner as isolated. The household pension
amount is read as the gross legal and supplementary pensions paid monthly. -/
def pensionSolidarityCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 || g.entity == .company then [] else
  let adults := g.household.adults
  adults.zipIdx.filterMap fun (a, i) =>
    if a.pension ≤ 0 then none else
    let others := (adults.zipIdx.filter (fun (p : Adult × Nat) => p.2 != i)).map (·.1)
    let familyCharge := g.household.married && others.length == 1 &&
      others.all (fun o => o.pension == 0 && o.wages == 0 && o.selfEmployment == 0)
    let monthly := divR .halfUp (100 * a.pension) 12
    let due := divR .halfUp (12 * pensionSolidarityMonthlyCents familyCharge monthly) 100
    if due == 0 then none else
    some (charge .sscEmployee "Cotisation de solidarité sur pension" a.pension id (fun _ => due)
      (event := s!"adult {i + 1}: twelve gross pension payments, {g.year}")
      (level := .social) (bearer := .withheld)
      (statute := "Loi du 30 mars 1994 portant des dispositions sociales art. 68 § 2: 0 to 2 % of the total gross monthly pensions by band, bands at the index of 1 September 2026 (186,83)"))

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard pensionSolidarityMonthlyCents false 500000 == 10000
#guard pensionSolidarityMonthlyCents false 335617 == 0
#guard pensionSolidarityMonthlyCents false 371723 == 5576
#guard pensionSolidarityMonthlyCents true 425244 == 6379

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "2200/3000 employer contributions", covers := [.sscEmployer],
     run := fun args g prev =>
       householdCharges g ++ companyCharges g },
   { name := "2300 principal independent contributions", covers := [.sscSelf],
     run := fun args g prev => principalIndependentCharges g ++ secondaryIndependentCharges g },
   { name := "2100 statutory pension health withholding", covers := [.sscEmployee],
     run := fun args g prev => pensionHealthCharges g ++ pensionSolidarityCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["BE 2200/3000: ONSS instructions, quarter 2025/1"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  if g.year == 2025 && g.entity == .company &&
      (g.raw.getObjValAs? Bool "bePayrollQ3FullQuarterCategory1Confirmed").toOption.getD false then
    let n : Int := max 1 (g.company.employees : Int)
    let avg := g.company.payroll / n
    if g.company.payroll % n == 0 && avg * 100 > 1123389 &&
        avg * 100 > 3 * 327148 then []
    else ["2025 Q3 category1 payroll outside the certified equal-pay high-wage profile: worker-level bonus and structural reductions not modelled"]
  else if g.year == 2025 &&
      (g.raw.getObjValAs? Bool "beStructuralDated2025FullQuartersConfirmed").toOption.getD false then
    ["2025 confirmed category1 equal-pay full-quarter profile: Q1 uses ONSS2025/1, Q2 ONSS2025/2, Q3 and Q4 ONSS2025/3-/4 structural parameters; partial service and unequal-quarter wages are not modelled"]
  else if g.year == 2025 then
    ["2025 profile annualises Q3 ordinarycategory1 full-quarter wages at100%; beStructuralEligibleFullTime(defaulttrue) declares full-time full-quarter entitlement, beAdditionalEmploymentEligible(defaultfalse) declares allart38(3)(9)conditions includinghistoricalaverage>=10 andworkerexemptions. Companyworkers have equalpay andstatus. Calendarquarterchanges, part-time/partialquarterwork, categories2/3, manualworker108%base, FFE/asbestos/accidentextras, andtheJuly2025high-basic-salaryexemption without beHighWageCoreCeilingQ3Confirmed remainunrepresented. ExistinggrosscorewholeEURrounding retained; statutoryreduction rounds eachcomplement to cents. NoPITdeductionchange."]
  else if g.year == 2026 && declaredEmployerProfile26 g then
    ["2026explicit ordinarynonmanual category1 Q3 annualisedfull-quarter profile: beStructuralEligibleFullTime(defaultfalse),beAdditionalEmploymentEligible(defaultfalse)declare finalstatutoryentitlement. Historicreferenceaverage/workerexemptions must be supplied,not inferred from currentheadcount. Actualquartertimeline/partialservice/othercategories/FFE/asbestos/accidentextras/holidayinteractions/high-basic-salaryceiling without beHighWageCoreCeilingQ3Confirmed and centprecisionofgrosscoredues remain unrepresented; companies use equalpay/status. Source originals and conditions owners/BE/EMPLOYER_2026_SOURCE_PARAMETERS.json."]
  else
  (if g.household.adults.any (fun a => 0 < a.wages) then ["employés (pay at 100 %) taken: manual workers' 108 % base and holiday-pay contributions (5,57 % + 10,27 %), the réduction structurelle on low pay, the fonds amiante (0,01 %), accidents du travail (0,02 %), Fonds de fermeture and the 1,60 % sector contributions not modelled"] else [])
  ++ (if g.entity == .company && g.company.payroll > 0 then ["company payroll spread evenly over its employees"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard onssBase 50000 == 9940
#guard onssBase 200000 == 39760
#guard onssModeration 50000 == 2559
#guard onssModeration 200000 == 10237

end BeGlobal.Social
