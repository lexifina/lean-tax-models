import MaTax.Legacy
import MaGlobal.Corporate
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-! # Morocco 2026: IR on salaries and pensions; impôt sur les sociétés (1200)

* CGI art. 74-I as amended by LF 2026 art. 7-IV-10 (DGI Note circulaire 737, research ma.json pit, B): family
  reduction 600 MAD per dependant, at most 3,600 (500 / 3,000 before), for income from 1 January 2026. The barème
  (art. 73, LF 2025) is not reported changed.
* Basic-scheme pensions: LF 60-24 pour 2025 art. 8-III-8° (read for the 2025 model, `MaTax.pensionReduction`): the
  art. 57-27° exemption applies to pensions acquired from 1 January 2026, so a basic-scheme pension leaves the taxable
  income in 2026 (the 2025 transitional 50 % reduction ends); complementary pensions keep the art. 60-I abatement.
* CNSS / AMO employee rates not re-read for 2026 (kept, noted).
* IS: CGI arts. 19-I and 247-XXXVII-A set the 2026 ordinary rates at 20 % and 35 % from net profit of MAD 100 million.
  LF 50-25 art. 7-I amends CGI art. 19-I-C from 1 January 2026: “جيم - 40% ... مؤسسات الائتمان ... ومقاولات التأمين وإعادة التأمين”
  (credit institutions and assimilated bodies, Bank Al-Maghrib, CDG, insurers and reinsurers). It excepts qualifying
  microfinance joint-stock companies for five consecutive fiscal years from their first operating year, where they
  receive the assets and liabilities of microfinance associations under the governing law. The `financial` flag asserts
  one of the listed institutions; `microfinance40Exception` asserts all exception conditions. Minimum tax remains.
  CGI 2025 arts. 6-I-B-6°, 19-I-B-1) and 247-XXXVII-A-2° state 20 % from 1 January 2026 for
  Casablanca Finance City service companies after the five-fiscal-year/60-month exemption, excluding
  financial institutions and insurers. The official LF 50-25 art. 7 does not amend this transitional clause.
  `casablancaFinanceCityPostExemption` asserts all status, category and elapsed-period conditions; the
  exemption period itself is not computed. Financial classification takes priority if flags conflict.
  CGI arts. 6-I-B-6° and 144-I-A/C/D also continue in 2026: the status-company initial exemption
  covers five consecutive fiscal years and ends at 60 months after incorporation; the separate startup
  minimum-contribution exemption covers 36 months from operations and ends at 60 months after incorporation.
  Art. 144-I-D states “trois mille (3 000) dirhams” as the corporate minimum. LF 50-25 art. 7 did not
  amend those provisions. `casablancaFinanceCityInitialExemption` and
  `minimumContributionInitialExemption` independently assert their complete legal conditions.
  Art. 19-IV-B retains 10 % withholding on the nonresident products named in art. 15 (LF 50-25 art. 7-I).
Builder 3. -/

namespace MaGlobal.Y2026
open TaxKernel TaxKernel.Global R5Common MaTax

def familyReduction26 (n : Nat) : Int := min 3600 (600 * n)

def out26 (c : HouseholdLine) : Out :=
  let a1 := c.adult1
  let kids := c.childrenUnder 28
  let basic := !((c.bool? "maPensionComplementary").getD false)
  let w5 := (c.bool? "w5Contrib").getD true
  let cn (g : Int) : Int := if w5 then cnssEmp g else 0
  let np (p : Int) : Int := if basic then 0 else netPension p
  let ni1g := pos (netSalary a1.wages - cn a1.wages) + a1.selfEmployment + np a1.pension
  /- CGI art. 28-III-A: retirement-insurance premiums (contracts of 8 years or more, benefits from age 45) are
     deducted "dans la limite de 10% du revenu global imposable"; a taxpayer with salary income may deduct them
     "dans la limite de 50% de son salaire net imposable" instead (the higher limit is taken). Art. 28-I: "Le montant
     des dons en argent ou en nature octroyés aux organismes visés à l'article 10-I-B-2°" is deducted from the
     global taxable income. `pensionContributions` and `charitable` are the first adult's. -/
  let sal1 := pos (netSalary a1.wages - cn a1.wages)
  let penDed := min (pos c.pensionContributions) (max (divR .down (5000 * sal1) BP) (divR .down (1000 * ni1g) BP))
  let ni1 := pos (ni1g - penDed - pos c.charitable)
  let (ni2, spouseDep) := match c.adult2? with
    | some a2 => (pos (netSalary a2.wages - cn a2.wages) + a2.selfEmployment + np a2.pension, (if c.married then 1 else 0))
    | none => (0, 0)
  /- CGI art. 74-II (CGI 2025; amounts 600 / 3,600 MAD in 2026 per LF 50-25 art. 7-I & 7-IV-10, BO 7465 bis pp. 9675, 9685):
     "II.- Sont à la charge du contribuable : A.- son épouse ; B.- ses propres enfants ... La femme contribuable bénéficie
     des réductions pour charge de famille au titre de son époux et de ses enfants lorsqu'ils sont légalement à sa charge
     et dans les conditions prévues ci-dessus." When adult 1 has zero taxable income and adult 2 is the sole earner
     (`claim2`), adult 2 receives the family reduction for both the dependent spouse and children. -/
  let claim2 := ni1 == 0 && ni2 > 0
  let red := familyReduction26 (kids + spouseDep)
  let t1 := taxOn ni1
  let t2 := taxOn ni2
  let (t1', t2') := if claim2 then (t1, pos (t2 - red)) else (pos (t1 - red), t2)
  let es := sumInts (c.adults.map fun a => cn a.wages)
  Out.make c "MA" "MAD" (t1' + t2') (employeeSocial := es)
    (detail := [Out.d "taxableIncome" (ni1 + ni2), Out.d "taxBeforeCredits" (t1 + t2), Out.d "familyReduction" red,
      Out.d "pensionAbatement" (if basic then 0 else pensionAbatement a1.pension + (match c.adult2? with | some a => pensionAbatement a.pension | none => 0)),
      Out.d "fraisProfessionnels" (fraisPro a1.wages + (match c.adult2? with | some a => fraisPro a.wages | none => 0))])
    (unsupported := [if w5 then "CNSS 0,52 % + 3,96 % (6 000 a month cap) and AMO 2,26 % from the CNSS rate page (official secondary; not re-read for 2026), deducted (art. 59-II-A, III)" else "CNSS / AMO / pension contributions not modelled and not deducted (art. 59-II, III)",
      "pensions 2026: basic-scheme pensions exempt (art. 57-27°, LF 60-24 art. 8-III-8°); complementary pensions (maPensionComplementary) with the art. 60-I abatement; the pensioner's contributions not deducted",
      "rental income (art. 64, 73-II), interest and dividends (art. 73-II withholding) not modelled",
      "self-employment taken as net professional income (art. 30 ff. not read)"])

def k26 : Country :=
  { MaTax.country with
    year := "2026"
    compute := out26
    computeWith := fun _ c => out26 c }

def evidence : String :=
  "CGI art. 74-I family reduction 600 / 3,600 (LF 2026 art. 7-IV-10, DGI NC 737: B); basic-scheme pensions exempt from 2026 (art. 57-27°, LF 60-24 art. 8-III-8°); barème art. 73 not reported changed; CNSS / AMO not re-read; Y2026/Pit.lean (builder 3)"

def isRate26 (taxable : Int) : Int := if taxable ≥ 100000000 then 3500 else 2000

/-- CGI art. 19-I-C as amended by LF 50-25 art. 7-I: 40 % for named financial institutions from 2026.
The exception flag represents the provision's complete five-year microfinance eligibility conditions. -/
def isRate26For (co : Company) (taxable : Int) : Int :=
  if co.flags.contains "financial" then
    if co.flags.contains "microfinance40Exception" then isRate26 taxable else 4000
  else if co.flags.contains "casablancaFinanceCityPostExemption" then 2000
  else isRate26 taxable

/-- CGI247-XXXVII-C, LF60-24 art8: dated2026 dividend collection. -/
def ras26 : Wht :=
  { MaGlobal.ras with rules := MaGlobal.ras.rules.map fun r =>
      if r.kind == .dividend then { r with rateBp := 1125, statute := "CGI art. 247-XXXVII-C, Loi de finances 60-24 art. 8: 11.25 % on distributions from 1 January 2026" } else r }

-- provenance: property (well-formedness of the parameter record)
theorem ras26_valid : TaxKernel.Global.Wht.wf ras26 = true := by decide

def isDue26 (co : Company) (grossDividends : Int := -1) : Int :=
  let t := MaGlobal.isRegime.taxableProfit co
  let regular := if MaGlobal.isCfcInitialExempt co then 0 else divR .down (isRate26For co t * t) BP
  max regular (MaGlobal.isMinimumDue co grossDividends)

/-- CGI art. 267-269: "une contribution sociale de solidarité sur les bénéfices et les revenus mise à la charge des
sociétés" (those exempt for good under art. 6-I-A excepted), "calculée sur la base du même montant du bénéfice net servant
pour le calcul de l'impôt sur les sociétés et qui est égal ou supérieur à un million (1.000.000) de dirhams", at the
proportional rates of art. 269: "D'un million à moins de 5 millions 1,5% ; de 5 millions à moins de 10 millions 2,5% ; de
10 millions à moins de 40 millions 3,5% ; de 40 millions et plus 5%". Art. 273 as replaced by the loi de finances n° 50-25
pour 2026 (Bulletin officiel n° 7465 bis, 16-12-2025): it "s'applique au titre des années 2022 à 2028". The rate is on
the whole profit (not marginal bands). Booked on its own line, beside the impôt sur les sociétés. -/
def cssRate26 (t : Int) : Int :=
  if t ≥ 40000000 then 500 else if t ≥ 10000000 then 350 else if t ≥ 5000000 then 250 else if t ≥ 1000000 then 150 else 0
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cssRate26 999999 = 0 ∧ cssRate26 1000000 = 150 ∧ cssRate26 5000000 = 250 ∧ cssRate26 39999999 = 350 ∧ cssRate26 40000000 = 500

def corporate26 : Family :=
  { MaGlobal.corporate with
    run := fun _ g _ =>
      if g.entity != .company then [] else
      let co := g.company
      let t := MaGlobal.isRegime.taxableProfit co
      /- Use the gross receipt from the original line after MF adjusts taxable profit. -/
      let grossDividends := TaxKernel.K.«dividendsReceived».int (g.raw.getObjValD TaxKernel.K.«company».name) co.dividendsReceived
      [charge .cit "Impôt sur les sociétés" (MaGlobal.isRegime.beforeLosses co)
        (fun _ => if MaGlobal.isCfcInitialExempt co then 0 else t) (fun _ => isDue26 co grossDividends)
        (statute := if MaGlobal.isCfcInitialExempt co then
          "CGI art. 6-I-B-6°: initial company-tax exemption; art. 144-I-B/C/D minimum contribution separately"
         else if co.flags.contains "casablancaFinanceCityPostExemption" && !(co.flags.contains "financial") then
          "CGI arts. 6-I-B-6°, 19-I-B-1), 247-XXXVII-A-2°: 20% in 2026 after exemption; art. 144-I-B/C/D minimum"
         else s!"CGI arts. 19-I-C, 247-XXXVII-A; LF 50-25 art. 7-I: {isRate26For co t} bp in 2026 (40 % for named financial institutions except qualifying microfinance companies; otherwise 20 % / 35 %), art. 144-I-B/C/D minimum")]
      ++ (if cssRate26 t == 0 then [] else
        [charge .cit "Contribution sociale de solidarité sur les bénéfices" t id (fun x => divR .down (cssRate26 x * x) BP)
          (statute := "CGI arts. 267-269 (1,5 % / 2,5 % / 3,5 % / 5 % of the whole net profit from 1 000 000 dirhams); art. 273 as replaced by LF 50-25 pour 2026: années 2022 à 2028")])
      ++ ras26.charges co }

def corporateFamilies26 : List Family := [corporate26]

def corporateUnsupported26 (_ : CanonGlobal) : List String := []

/- Guards. Family reduction: 3 dependants 1,800 (1,500 in 2025); 7 dependants capped 3,600 (3,000). -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard familyReduction26 3 = 1800 ∧ familyReduction 3 = 1500 ∧ familyReduction26 7 = 3600 ∧ familyReduction 7 = 3000
/- A basic-scheme pension of 240,000: 5,040 in 2025 (half of 10,080), 0 in 2026. -/
def hP : HouseholdLine := { id := "p", adults := [{ age := 65, pension := 240000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] hP).incomeTax = 0 ∧ (MaTax.country.computeWith [] hP).incomeTax = 5040
/- IS: 200,000 of profit at 20 % = 40,000 in 2026; the 2025 code gives 17,50 % = 35,000 on the same company. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard isRate26 200000 = 2000 ∧ isRate26 100000000 = 3500 ∧ MaGlobal.isDue { profit := 200000, turnover := 1000000 } == 35000
#guard isRate26For { profit := 1000000, flags := ["financial"] } 1000000 = 4000
#guard isRate26For { profit := 1000000, flags := ["financial", "microfinance40Exception"] } 1000000 = 2000
#guard isRate26For { profit := 100000000, flags := ["financial", "microfinance40Exception"] } 100000000 = 3500
#guard isRate26For { profit := 1000000, flags := ["casablancaFinanceCityPostExemption"] } 1000000 = 2000
#guard isRate26For { profit := 100000000, flags := ["casablancaFinanceCityPostExemption"] } 100000000 = 2000
#guard isRate26For { profit := 100000000, flags := ["financial", "casablancaFinanceCityPostExemption"] } 100000000 = 4000
#guard isDue26 { profit := 0, turnover := 0 } == 3000
#guard isDue26 { profit := 0, turnover := 0, dividendsReceived := 2000000 } == 5000
#guard isDue26 { profit := 0, turnover := 0, dividendsReceived := 2000000, flags := ["minimumContributionInitialExemption"] } == 0
#guard isDue26 { profit := 0, turnover := 0, flags := ["minimumContributionInitialExemption"] } == 0
#guard isDue26 { profit := 1000000, turnover := 2000000, flags := ["casablancaFinanceCityInitialExemption"] } == 5000
#guard isDue26 { profit := 1000000, turnover := 2000000, flags := ["casablancaFinanceCityInitialExemption", "minimumContributionInitialExemption"] } == 0
#guard isDue26 { profit := 1000000, turnover := 2000000, flags := ["financial", "casablancaFinanceCityInitialExemption"] } == 400000

/- CGI art. 74-I/II (2026): sole earner receives spouse and child family reductions regardless of adult order;
   ordinary dual-earner couples and 2025 computations remain unchanged. -/
def hL172a : HouseholdLine := { id := "qa1", married := true, adults := [{ age := 45, wages := 100000 }, { age := 45, wages := 0 }] }
def hL172b : HouseholdLine := { id := "qa2", married := true, adults := [{ age := 45, wages := 0 }, { age := 45, wages := 100000 }] }
def hOrd : HouseholdLine := { id := "ord", married := true, adults := [{ age := 40, wages := 100000 }, { age := 40, wages := 67000 }], children := [{ age := 8 }, { age := 5 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (out26 hL172a).incomeTax = 3303 ∧ (out26 hL172b).incomeTax = 3303
#guard (out26 hOrd).incomeTax = 2103
#guard (MaTax.out hL172a).incomeTax = 3403 ∧ (MaTax.out hL172b).incomeTax = 3903 ∧ (MaTax.out hOrd).incomeTax = 2403

-- provenance: independent (secondary: PwC, Worldwide Tax Summaries: Morocco, 2026)
-- PwC Morocco, Corporate - Taxes on corporate income (last reviewed 30 April 2026): "The CIT rates applicable for FY 2026":
-- "0 Lower than 100 million 20.00; 100 million or more 35.00"; "credit institutions ... the 40% rate applies in 2026".
#guard isRate26 99999999 = 2000 ∧ isRate26 100000000 = 3500 ∧ isRate26For { profit := 1000000, flags := ["financial"] } 1000000 = 4000
-- PwC Morocco, Corporate - Withholding taxes (30 April 2026): "The WHT rate applicable to income from shares, units, and
-- similar income is set at 11.25% for FY 2026."
#guard ras26.rules.any (fun r => r.kind == .dividend && r.rateBp == 1125)
end MaGlobal.Y2026
