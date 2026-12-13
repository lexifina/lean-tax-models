import TaxKernel.World
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Algeria: impôt sur le revenu global (IRG), Code des impôts directs et taxes assimilées (CIDTA) art. 104, 2025

Statute (Journal officiel, French translation, `joradp.dz/FTP/JO-FRANCAIS/<year>/F<year><no>.pdf`):
* **Loi n° 21-16 du 30 décembre 2021 portant loi de finances pour 2022, art. 31** (JO n° 100 of 2021, F2021100.pdf,
  sha256 in FINDINGS) rewrites CIDTA art. 104:
  I: "N'excédant pas 240.000 DA 0% / de 240.001 DA à 480.000 DA 23% / de 480.001 DA à 960.000 DA 27% / de 960.001 DA
  à 1.920.000 DA 30% / de 1.920.001 DA à 3.840.000 DA 33% / Supérieure à 3.840.000 DA 35%";
  II.3.a (salaries, pensions): withholding "calculée par mensualisation des revenus, sur la base du barème ci-dessus";
  "abattement proportionnel sur l'impôt global égal à 40%", "ne peut être inférieur à 12.000 DA /an ou supérieur à
  18.000 DA /an (soit entre 1.000 et 1.500 DA /mois)"; "exonération totale de l'IRG, les revenus qui n'excèdent pas
  30.000 dinars"; between 30,000 and 35,000: "IRG = IRG (selon le premier abattement) x (137/51) – (27 925/8)";
  retired workers of the general scheme (and disabled workers) between 30,000 and 42,500:
  "IRG = IRG (selon le premier abattement) x (93/61) – (81 213/41)".
  II.2: rents: final 7 % (housing) up to a threshold that **Loi n° 22-24 (LF 2023) art. 5** (JO n° 89 of 2022) raised
  from 600,000 to "1.800.000 DA"; that article leaves I and II.3 "(sans changement)".
* **Loi n° 24-08 du 24 novembre 2024 portant loi de finances pour 2025, art. 8** (JO n° 84 of 26 December 2024,
  F2024084.pdf, sha256 d0da2a51d537…) re-enacts art. 104 with I and II 1)-4) "(sans changement)": the 2022 wording
  governs 2025 unless the finance laws for 2023/2024 changed it (checked: FINDINGS / PROGRESS).
W5 pattern A (2026-11-20): employee social security (CNAS) 9 % of the contribution base, reported. **Décret exécutif
n° 06-339 du 25 septembre 2006 modifiant le décret exécutif n° 94-187 du 6 juillet 1994 fixant la répartition du taux
de la cotisation de sécurité sociale** (JO n° 60 of 27 September 2006, F2006060.pdf, p. 16; `dz/law/w5/`), art. 1:
"Article 1er.— Le taux de la cotisation de sécurité sociale ... est réparti à partir du 1er octobre 2006 comme suit :
— 25% ... à la charge de l'employeur, — 9% de l'assiette de cotisation de sécurité sociale à la charge du travailleur,
— 0,5% ... au titre de la quote-part du Fonds des œuvres sociales"; art. 2 table (34,5 %): worker 1,50 % assurances
sociales + 6,75 % retraite + 0,50 % assurance-chômage + 0,25 % retraite anticipée = 9 %, unchanged in **Décret exécutif
n° 15-236 du 3 septembre 2015** art. 1 (JO n° 49 of 16 September 2015, p. 7, F2015049.pdf). Base: **Ordonnance n° 95-01
du 21 janvier 1995** art. 1 (JO n° 5 of 1 February 1995, p. 5, `owners/DZ/law/F1995005.pdf`; no ceiling; post-2015
regulatory amendments to décret 94-187 not searched). Under **CIDTA art. 73** (`law/dgi_cidta_2023_fr.pdf` p. 28:
"Le montant du revenu imposable est déterminé en déduisant du montant brut des sommes payées et des avantages en nature
accordés : 1) les retenues faites par l’employeur en vue de la constitution de pensions ou de retraites ; 2) la
cotisation ouvrière aux assurances sociales"; 2025 official Arabic DGI edition `law/dgi_cidta_2025_ar.pdf` p. 22;
unchanged by LF 2025 Loi 24-08 and LF 2026 Loi 25-17), the 9 % worker CNAS contribution is deducted from gross salary
before applying the monthly IRG scale. `"w5Contrib": false` restores the pre-W5 gross-salary model. Not modelled
(flagged): interest and dividends in this household calculation (handled in the global layers).
Unit: individual; monthly wage withholding on 12 equal months.
-/

namespace DzTax
open TaxKernel

/-- Art. 104 I (annual, bp). -/
def sched : Schedule :=
  Schedule.ofList [(0, 0), (240000, 2300), (480000, 2700), (960000, 3000), (1920000, 3300), (3840000, 3500)]

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide

/-- The same barème "par mensualisation" (thresholds / 12, all exact). -/
def monthly : Schedule :=
  Schedule.ofList [(0, 0), (20000, 2300), (40000, 2700), (80000, 3000), (160000, 3300), (320000, 3500)]

-- provenance: property (well-formedness of the parameter record)
theorem monthly_valid : TaxKernel.Schedule.wf monthly = true := by decide

/-- IRG after the 40 % abatement, bounded to 1,000–1,500 DA a month. -/
def afterFirst (r : Int) : Int :=
  let t := monthly.tax Rule.unitDown (pos r)
  pos (t - clamp 1000 1500 (t * 40 / 100))

/-- CIDTA art. 104 II.3.a: « calculée par mensualisation des revenus »; apply both
    abatements to equal monthly pay before reporting the monthly amount in whole DA. -/
private def supplementaryWageMonth (annual : Int) : Int :=
  let annualTicks := sched.ticks annual
  let scale := 12 * BP * 100
  let first := annualTicks * 100 - clamp (1000 * scale) (1500 * scale) (annualTicks * 40)
  pos ((first * 137 * 8 - 27925 * 51 * scale) / (51 * 8 * scale))

/-- Art. 104 II.3.a: monthly IRG on salaries (`retired` = retired worker of the general scheme). -/
def monthlyIRG (retired : Bool) (r : Int) : Int :=
  let t1 := afterFirst r
  if r ≤ 30000 then 0
  else if !retired && r < 35000 then supplementaryWageMonth (12 * r)
  else if retired && r < 42500 then pos ((t1 * 93 * 41 - 81213 * 61) / (61 * 41))
  else t1

def wageIRG (annual : Int) : Int :=
  if 12 * 30000 < annual && annual < 12 * 35000 then 12 * supplementaryWageMonth annual
  else perPeriod 12 (monthlyIRG false) (pos annual)

/-- W5 pattern A: Décret exécutif 06-339 art. 1-2, worker 9 % (1,5 + 6,75 + 0,5 + 0,25). -/
def cnasWorkerBp : Int := 900
def cnasWorker (w : Int) : Int := divR .down (pos w * cnasWorkerBp) 10000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard 150 + 675 + 50 + 25 = cnasWorkerBp ∧ 2500 + cnasWorkerBp + 50 = 3450 ∧ cnasWorker 600000 = 54000
def pensionIRG (annual : Int) : Int := perPeriod 12 (monthlyIRG true) (pos annual)

/-- Art. 104 II.1 (profits, annual barème) and II.2 (housing rents ≤ 1,800,000: final 7 %). Above 1,800,000 the rent
goes to the global barème with CIDTA art. 85's abatement (Loi n° 21-16, LF 2022, art. 28, law/jo/lf2022.txt; not changed
by LF 2023-2025): "Bénéficient d'un abattement de 25%, les revenus fonciers issus de la location à usage d'habitation à
retenir dans l'assiette de l'impôt sur le revenu global" (fixed by round L1-S, 2026-11-21: the base was the whole rent). -/
def profitsIRG (p : Int) : Int := sched.tax Rule.unitDown (pos p)
def rentIRG (r : Int) : Int :=
  if r ≤ 1800000 then pos r * 7 / 100 else sched.tax Rule.unitDown (pos r - pos r * 25 / 100)

/-- CIDTA arts. 77 bis, 79 bis and 104 II.5(b), LF 2025 art. 8, unchanged by LF 2026 art. 11:
« imposition au taux de 15%, libératoire »; « Un taux réduit fixé à 5% est applicable si le contribuable prend
l’engagement de réinvestir ». The qualified flag asserts the full prescribed undertaking attached to the return. -/
def shareGainIRG (qualified : Bool) (gain : Int) : Int :=
  pos gain * (if qualified then 500 else 1500) / 10000

private def residentAggregateShareGain (c : HouseholdLine) : Bool :=
  c.bool? "resident" != some false && !(TaxKernel.K.«adults».arr c.raw).any (fun adult => !TaxKernel.K.«taxResident».bool adult true)

structure StandardIFU where
  turnover : Int
  due : Int

private def activityString (facts : Lean.Json) (key : String) : String :=
  match facts.getObjVal? key with
  | .ok (.str value) => value
  | _ => ""

/-- CIDTA arts. 282 ter, 282 sexies, 365 bis, 2025/2026: « n’excède pas huit millions de dinars »;
« 5%, pour les activités de production et de vente de biens »; « 12%, pour les autres activités »;
« quel que soit le chiffre d’affaires imposable, à 30.000 DA ». The stated activity is the taxpayer's entire
ordinary eligible, non-exempt business. Mixed activities, special bases and concessions need separate facts. -/
def standardIFU (household : HouseholdLine) (person : Nat) : Option StandardIFU := do
  let adult ← (TaxKernel.K.«adults».arr household.raw)[person]?
  let activity ← (adult.getObjVal? TaxKernel.K.«businessActivity».name).toOption
  let turnover := TaxKernel.K.«turnover».int activity (-1)
  if household.bool? "resident" == some false || !TaxKernel.K.«taxResident».bool adult true ||
      activityString activity "regime" != "standardIFU" || !TaxKernel.K.«active».bool activity || !TaxKernel.K.«eligible».bool activity ||
      ["actualBasisElection", "simplifiedElection", "autoEntrepreneur", "exempt", "regulatedMargin",
        "finalWithholding", "multipleActivities"].any (boolField activity · false) || turnover < 0 || turnover > 8000000 then none else
    let rate ← match activityString activity "kind" with
      | "goods" => some (500 : Int)
      | "services" => some 1200
      | _ => none
    return { turnover, due := max 30000 (turnover * rate / 10000) }

def out (c : HouseholdLine) : Out :=
  let w5 := (c.bool? "w5Contrib").getD true
  let taxableWages (a : Adult) : Int := if w5 then pos a.wages - cnasWorker a.wages else pos a.wages
  let ordinaryProfit := fun (adult : Adult) (person : Nat) => if (standardIFU c person).isSome then 0 else adult.selfEmployment
  let w := sumInts (c.adults.zipIdx.map fun (adult, person) => wageIRG (taxableWages adult) + pensionIRG adult.pension + profitsIRG (ordinaryProfit adult person))
  let businessTax := sumInts (c.adults.zipIdx.filterMap fun (_, person) => (standardIFU c person).map (·.due))
  let rent := match c.adult2? with
    | some _ => rentIRG (half1 c.rentalIncome) + rentIRG (half2 c.rentalIncome)
    | none => rentIRG c.rentalIncome
  let es := if w5 then sumInts (c.adults.map fun a => cnasWorker a.wages) else 0
  let qualified := (c.bool? "capitalGainsQualifiedReinvestmentCommitment").getD false
  let shareTax := if residentAggregateShareGain c then shareGainIRG qualified c.capitalGains else 0
  Out.make c "DZ" "DZD" (w + rent + shareTax) (employeeSocial := es)
    (detail := [Out.d "rentIRG" rent, Out.d "shareGainIRG" shareTax, Out.d "standardIFU" businessTax,
      Out.d "irgAndStandardIFU" (w + rent + shareTax + businessTax),
      Out.d "taxableIncome" (sumInts (c.adults.zipIdx.map fun (adult, person) => taxableWages adult + adult.pension + ordinaryProfit adult person))])
    (unsupported := [if w5 then "CNAS worker 9 % (décret exécutif 06-339 art. 1, décret exécutif 15-236 art. 1) reported and deducted from gross salary for IRG (CIDTA art. 73); excluded allowances of ordonnance 95-01 art. 1 and CIDTA art. 68 not itemised; post-2015 regulatory amendments to décret 94-187 not searched" else "CNAS employee social security not modelled and not deducted from the IRG base",
      "rents above 1,800,000 DA: provisional 7 % credited against the global barème; modelled as the barème on 75 % of the rent (art. 85 abatement), alone",
      "interest and dividends not assessed in the legacy household calculation",
      "disabled workers' second abatement (30,000–42,500) not modelled (no disability field)"] ++
      (if c.capitalGains > 0 && !residentAggregateShareGain c then
        ["IRG: the resident share-sale rule cannot attribute the aggregate gain to a resident holder; provide individual disposals"] else []) ++
      (if c.capitalGains > 0 && qualified then
        ["CIDTA art. 104 II.5(b): subsequent verification of the reinvestment commitment and recapture are not modelled"] else []) ++
      (if businessTax > 0 then ["CIDTA art. 282 bis: standard IFU is a separate composite business tax; legacy incomeTax and netIncome exclude it. See detail.standardIFU or the global tax lines."] else []) ++
      (if (TaxKernel.K.«adults».arr c.raw).toList.zipIdx.any (fun (adult, person) =>
        activityString ((adult.getObjVal? TaxKernel.K.«businessActivity».name).toOption.getD Lean.Json.null) "regime" == "standardIFU" &&
          (standardIFU c person).isNone) then
        ["Standard IFU not computed for out-of-scope or incomplete activity, eligibility, regime or turnover facts; no IFU minimum was inferred"] else []))

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard shareGainIRG false 799875 == 119981 && shareGainIRG false 1620000 == 243000 &&
  shareGainIRG true 1620000 == 81000 && shareGainIRG false (-1000) == 0

def country : Country :=
  { code := "DZ", name := "Algeria (CIDTA art. 104, IRG)", currency := "DZD", year := "2025", compute := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide

/- L1-S: art. 104 II.2 + art. 85: 7 % of 1,800,000 = 126,000; one dinar more: the barème on 1,350,000 (75 %) = 301,800. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard rentIRG 1800000 = 126000 ∧ rentIRG 1800001 = 301800 ∧ rentIRG 2400000 = sched.tax Rule.unitDown 1800000

/- The monthly barème is the annual one / 12 at every threshold. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [240000, 480000, 960000, 1920000, 3840000, 4800000].all fun x => sched.tax Rule.unitDown x = 12 * monthly.tax Rule.unitDown (x / 12)
/- The two "second abatement" formulas join the ordinary rule at their ends (within 2 DA): 35,000 and 42,500. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard monthlyIRG false 34999 = 2069 ∧ monthlyIRG false 35000 = 2070
#guard monthlyIRG false 30000 = 0 ∧ monthlyIRG false 30010 = 7
#guard wageIRG (401400 - cnasWorker 401400) = 3276
/- CIDTA art. 73 + art. 104 II.3.a: gross 395,604 DA less 9 % CNAS (35,604) = 360,000 DA (30,000/month, exempt);
   gross 395,605 DA less 9 % CNAS (35,604) = 360,001 DA (taxable); gross 1,392,000 DA -> taxable 1,266,720 DA -> IRG 258,816 DA. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard wageIRG (395604 - cnasWorker 395604) = 0 ∧ wageIRG (395605 - cnasWorker 395605) > 0
#guard wageIRG (1392000 - cnasWorker 1392000) = 258816

end DzTax
