import TaxKernel.World
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Mauritania: impôt sur les traitements et salaires (ITS), Code général des impôts, 2025

Statute: the DGI's consolidated **CGI 2023** (French, Word export of 17 February 2023), archived official copy
`http://impots.gov.mr/DGI/files/CGI-Fr-2023.pdf` (sha256 2972be620009…), checked
against the DGI's CGI of 10 March 2020 (`impots.gov.mr/DGI/files/Mauritanie-CGI-2020-francais.pdf`, sha256
53ebf34e4d5a…), same wording of arts. 110 and 114 (1)-(5) (art. 114 tagged "(LFI2022)", which added (6)).
* Art. 110 1) c): "un montant de six mille (6.000) Ouguiya par mois de la rémunération" not taxable;
  b) other allowances up to 1,000 a month (not in the household).
* Art. 113 2) a): "les retenues obligatoires opérées pour la constitution de pensions ou de retraites et les cotisations
  de sécurité sociale" deducted.
* W5 pattern A (2026-11-20): CNSS worker 1 % of pay up to the ceiling, deducted (art. 113 2) a)). Source: the CNSS page
  "Recouvrement des cotisations" (cnss.mr, Internet Archive capture 2021-08-12; same text on its 2016 "cotisation" page;
  official secondary: loi 67-039 and its rate décrets were not reached; `mr/law/w5/`): "Les cotisations dues à la CNSS
  sont assises sur l'ensemble des rémunérations ... dans la limite d'un plafond actuellement à 70.000 UM par mois et par
  travailleur Taux de cotisation 14 % pour la sécurité sociale dont 1% est supporté par le travailleur et 13 % sont à la
  charge de l'employeur". The 1 % allocation is retained. Décret 2021-186 art. 1 supersedes the old limit:
  « quinze mille (15.000) MRU par mois »; art. 3 « à compter du 1er janvier 2021 » (both rule years).
  `"w5Contrib": false` disables the employee contributions and retains the pre-W5 ITS calculation.
* Décret 2012-261 art. 4 (2025 and 2026): « Employés des sociétés privées », « Assuré », « 4% », on
  « l’ensemble des rémunérations brutes perçues par les employés y compris les indemnités et primes ».
  Décret 2015-089 amends art. 5 (payment), not art. 4. Wages include all remuneration for a covered employment;
  `mrCnamPrivateWages` identifies the art. 2 case (default: covered private employment). Other groups, pensions,
  and parental coverage are not modelled.
* Art. 114 1)-2): monthly taxable pay ≤ 9,000: 15 %; 9,000–21,000: 25 % ("I = (R.I. x 0.25) - 900"); above 21,000:
  40 % ("I = (R.I. x 0.40) - 4.050"); 3) "la base d'imposition est arrondie à la dizaine d'Ouguiya inférieure".
* Art. 109 2): pensions taxed under the same tariff (the 6,000 exemption of art. 110 1) is for pay only).
2025 check: the finance law for 2025 (`finances.gov.mr/sites/default/files/2025-01/قانون المالية لسنة 2025.pdf`) amends
CGI arts. 159, 160, 168, 175, 297, 309-405 and the amending finance law 2025 arts. 227-266, 370, 407-411: none of
arts. 109-114. The held official 2024 finance laws were checked on 28 November 2026:
* Initial law 2024-001, art. 3.1: "تعدل بعض مواد القانون رقم 2019-018". PDF pp. 5-11
  (printed pp. 7-13) amend CGI arts. 52, 66, 67, 120, 125, 138, 139 and LPF provisions;
  no amendment of arts. 109-114. The scanned pages were read visually.
  http://www.finances.gov.mr/sites/default/files/2024-01/قانون المالية لسنة 2024.pdf
  (official January 2024 version, PDF modified 17 January 2024), held as
  world/B06-mena/mr/law/lf/f3.pdf;
  SHA-256 39d768c604a3b019c06ff3c9c07df6146edab3a5fd53584500496f0aedcbfcb9.
* Amending finance law 2024, art. 3: "يتم تعديل النظام الضريبي وفق الشروط المحددة";
  art. 3.2 modifies vehicle customs minima (PDF pp. 6-7), then art. 4 starts on p. 8.
  It does not amend arts. 109-114.
  http://www.finances.gov.mr/sites/default/files/2024-10/قانون المالية المعدل لسنة 2024.pdf
  (official October 2024 version, PDF modified 29 October 2024), held as
  world/B06-mena/mr/law/lf/f4.pdf;
  SHA-256 f77741d38de540c62df5305de2ae1fe76a59ec9f0ef00382dc95e5f64d3ec166.
This source check applies to the shared ITS calculation inherited by the 2025 and 2026 keys.
Unit: individual, monthly withholding (12 equal months).
-/

namespace MrTax
open TaxKernel

/-- Art. 114 1): monthly bands (bp). -/
def sched : Schedule := Schedule.ofList [(0, 1500), (9000, 2500), (21000, 4000)]

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide

def exemptMonthly : Int := 6000   -- art. 110 1) c)

/-- CGI art. 114(2): "I = R.I. x 0,15"; (3): "la base d'imposition est arrondie
    a la dizaine d'Ouguiya inferieure". Keep the monthly liability in basis-point units. -/
def monthlyTaxTicks (ri : Int) : Int := sched.ticks (toMultiple .down 10 (pos ri))

/-- Whole-MRU presentation of one monthly liability (CGI art. 114(2)-(3)). -/
def monthlyTax (ri : Int) : Int := divR .down (monthlyTaxTicks ri) BP

/-- CGI art. 114(2)-(3): sum monthly liabilities before the annual output conversion. -/
def wageTax (annual : Int) : Int :=
  divR .down (perPeriod 12 (fun m => monthlyTaxTicks (m - exemptMonthly)) (pos annual)) BP

/-- CGI art. 114(5): pensions use the monthly tariff; preserve its fractional amounts. -/
def pensionTax (annual : Int) : Int :=
  divR .down (perPeriod 12 monthlyTaxTicks (pos annual)) BP

/-- Employee CNSS; monthly remuneration ceiling under Décret 2021-186 art. 1. -/
def cnssWorkerBp : Int := 100
def cnssPlafondMonth : Int := 15000
def cnssMonth (m : Int) : Int := divR .down (min (pos m) cnssPlafondMonth * cnssWorkerBp) BP
def cnamWorkerBp : Int := 400  -- Décret 2012-261 art. 4: « Employés des sociétés privées », « Assuré », « 4% ».

/-- CGI art. 113 2) a): taxable pay is net of « les cotisations de sécurité sociale ». -/
def wageTaxNet (annual : Int) (privateWages : Bool) : Int :=
  -- CGI art. 114(2)-(3): round the monthly base, then retain the tax fractions in the sum.
  divR .down (perPeriod 12 (fun monthly =>
    let cnam := if privateWages then divR .down (pos monthly * cnamWorkerBp) BP else 0
    monthlyTaxTicks (monthly - cnssMonth monthly - cnam - exemptMonthly)) (pos annual)) BP

def cnssYear (annual : Int) : Int := perPeriod 12 cnssMonth (pos annual)
/- At the ceiling the retained 1 % allocation gives 150 MRU a month. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cnssWorkerBp + 1300 = 1400 ∧ cnssMonth 15000 = 150 ∧ cnssMonth 50000 = 150 ∧ cnssMonth 5000 = 50

/-- Sum the two liabilities before converting to whole MRU; wages are paid in 12 equal months. -/
def privateEmployeeSocialYear (annual : Int) : Int :=
  let gross := pos annual
  divR .down (min gross (12 * cnssPlafondMonth) * cnssWorkerBp + gross * cnamWorkerBp) BP

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard privateEmployeeSocialYear 0 = 0 ∧ privateEmployeeSocialYear 179999 = 8999 ∧
  privateEmployeeSocialYear 180000 = 9000 ∧ privateEmployeeSocialYear 180025 = 9001

/-- Décret n°2022-189 du 22 décembre 2022 (JO n°1524 du 30 décembre 2022, p. 739) art. 1:
    « Allocations familiales…… cinquante (50) ouguiya MRU par mois et par enfant. »
    Art. 2: effective 1 January 2023; unchanged through JO 2026-1617 (in force for 2026). -/
def allocFamMonth : Int := 50

/-- Décret n°2026-064 du 23 avril 2026 (JO n°1608 du 30 juin 2026, p. 479) arts. 1, 4:
    hourly SMIG 28.846 MRU for 40h/week (= 5,000 MRU/month, 60,000 MRU/year), effective 1 April 2026. -/
def smigAnnual2026 : Int := 60000

/-- Loi n°67-039 du 3 février 1967 (JO n°202-203, p. 97) art. 32(1):
    unmarried, non-salaried dependent child under 14 (« jusqu'à l'âge de quatorze ans »), or under 21
    (« jusqu'à vingt et un ans au plus ») if student, apprentice, or disabled. -/
def eligibleAllocFamChild (ch : Child) (rawChild : Lean.Json) : Bool :=
  let unmarried := !(TaxKernel.K.«married».bool rawChild)
  let nonSalaried := TaxKernel.K.«wages».int rawChild <= 0
  let ageOk := ch.age < 14 ||
    (ch.age < 21 && (TaxKernel.K.«student».bool rawChild || TaxKernel.K.«inEducation».bool rawChild ||
      TaxKernel.K.«apprentice».bool rawChild || TaxKernel.K.«disabled».bool rawChild))
  unmarried && nonSalaried && ageOk

/-- Annual CNSS family allowances (2026): Loi n°67-039 arts. 28, 32(1), 36(1), 38(1);
    Loi n°2021-007 du 22 février 2021 (JO n°1481, p. 191) art. 54(5) (pensioners);
    Décret n°2022-189 art. 1 (50 MRU/month per child); Décret n°2026-064 arts. 1, 4 (SMIG);
    exempt from ITS under CGI 2023 art. 110(3).
    Paid once per eligible child per household when at least one adult is a CNSS-covered salaried worker
    earning at least annual SMIG (60,000 MRU) or a CNSS old-age/invalidity pensioner (`mrCnamPrivatePension`). -/
def cnssAllocFam2026 (c : HouseholdLine) (w5 : Bool) : Int :=
  if !(w5 && c.year >= 2026) then 0
  else
    let cnssPens := (c.bool? "mrCnamPrivatePension").getD false
    let entitled := c.adults.any fun a => a.wages >= smigAnnual2026 || (cnssPens && a.pension > 0)
    if !entitled then 0
    else
      let rawKids := TaxKernel.K.«children».arr c.raw
      let nEligible := (c.children.zipIdx.filter fun (ch, i) =>
        eligibleAllocFamChild ch (rawKids.getD i Lean.Json.null)).length
      Int.ofNat nEligible * (12 * allocFamMonth)

def out (c : HouseholdLine) : Out :=
  let w5 := (c.bool? "w5Contrib").getD true
  let privateWages := (c.bool? "mrCnamPrivateWages").getD true
  let it := sumInts (c.adults.map fun a => (if w5 then wageTaxNet a.wages privateWages else wageTax a.wages) + pensionTax a.pension)
  -- Décret 2012-261 (JO 1277 du 15/12/2012) arts. 2-4, Groupe VII, confirmed by CNAM's affiliation page: retirees
  -- drawing a pension of a private company owe the insured CNAM contribution of 2.5 % of the gross pension.
  -- Input mrCnamPrivatePension (default false); 2026.
  let pens := if w5 && c.year >= 2026 && (c.bool? "mrCnamPrivatePension").getD false then
    sumInts (c.adults.map fun a => (pos a.pension * 25 + 500) / 1000) else 0
  let es := (if w5 then sumInts (c.adults.map fun a =>
    if privateWages then privateEmployeeSocialYear a.wages else cnssYear a.wages) else 0) + pens
  let allocFam := cnssAllocFam2026 c w5
  Out.make c "MR" "MRU" it (employeeSocial := es) (benefits := allocFam)
    (detail := [Out.d "taxableIncome" (sumInts (c.adults.map fun a => pos (a.wages - 12 * exemptMonthly) + pos a.pension))] ++
      (if allocFam > 0 then [Out.d "cnssAllocationsFamiliales" allocFam] else []))
    (unsupported := [if w5 then "CNAM employee contribution and ITS deduction scoped to covered private wages; pension and other coverage, and remaining CNSS exceptions not modelled" else "CNSS / CNAM employee contributions not modelled and not deducted (art. 113 2) a))",
      "self-employment (IBAPP/BIC), rents (IRF) and capital income (IRCM) not modelled"])

def country : Country :=
  { code := "MR", name := "Mauritania (CGI, ITS)", currency := "MRU", year := "2025", compute := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide

/- Art. 114 2) prints the tariff as formulas: R.I. × 0.15 up to 9,000; R.I. × 0.25 − 900 to 21,000; R.I. × 0.40 − 4,050
   above. The bands reproduce each formula at and between the limits. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard monthlyTax 9000 = 1350 ∧ monthlyTax 15000 = 15000 * 25 / 100 - 900 ∧ monthlyTax 21000 = 4350
#guard monthlyTax 30000 = 30000 * 40 / 100 - 4050 ∧ monthlyTax 9005 = 1350
#guard (List.range 400).all fun k => let x : Int := 100 * k
  monthlyTax x = (if x ≤ 9000 then x * 15 / 100 else if x ≤ 21000 then x * 25 / 100 - 900 else x * 40 / 100 - 4050)

/- Art. 114 is a monthly withholding with no annual reconciliation in arts. 109-115: 180,000 paid as 6 months of 30,000
   costs 33,300; paid as 12 months of 15,000 it costs 16,200 (FINDINGS F2). -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard 6 * monthlyTax (30000 - exemptMonthly) = 33300 ∧ 12 * monthlyTax (15000 - exemptMonthly) = 16200

/- CNSS allocations familiales (2026): Loi 67-039 arts. 28, 32(1), 36(1), 38(1); Loi 2021-007 art. 54(5);
   Décret 2022-189 art. 1 (50 MRU/mo = 600 MRU/yr); Décret 2026-064 arts. 1, 4 (SMIG 60,000 MRU/yr);
   exempt from ITS (CGI art. 110(3)). Year-guarded to 2026+; 2025 unchanged. -/
private def checkOut (s : String) : Out :=
  match Lean.Json.parse s >>= parseCanon with
  | .ok c => out c
  | .error _ => Out.make { id := "err" } "MR" "MRU" (-1)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (checkOut "{\"id\":\"g25\",\"year\":2025,\"adults\":[{\"wages\":120000}],\"children\":[{\"age\":5}]}").benefits = 0
#guard (checkOut "{\"id\":\"g26_0\",\"year\":2026,\"adults\":[{\"wages\":120000}],\"children\":[]}").benefits = 0
#guard (checkOut "{\"id\":\"g26_1\",\"year\":2026,\"adults\":[{\"wages\":120000}],\"children\":[{\"age\":5}]}").benefits = 600
#guard (checkOut "{\"id\":\"g26_2\",\"year\":2026,\"adults\":[{\"wages\":120000}],\"children\":[{\"age\":5},{\"age\":8}]}").benefits = 1200
#guard (checkOut "{\"id\":\"g26_3\",\"year\":2026,\"adults\":[{\"wages\":120000}],\"children\":[{\"age\":1},{\"age\":5},{\"age\":13}]}").benefits = 1800
#guard (checkOut "{\"id\":\"g26_it0\",\"year\":2026,\"adults\":[{\"wages\":120000}],\"children\":[]}").incomeTax =
       (checkOut "{\"id\":\"g26_it2\",\"year\":2026,\"adults\":[{\"wages\":120000}],\"children\":[{\"age\":5},{\"age\":8}]}").incomeTax
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (checkOut "{\"id\":\"g26_sub\",\"year\":2026,\"adults\":[{\"wages\":59999}],\"children\":[{\"age\":5}]}").benefits = 0
#guard (checkOut "{\"id\":\"g26_smig\",\"year\":2026,\"adults\":[{\"wages\":60000}],\"children\":[{\"age\":5}]}").benefits = 600
#guard (checkOut "{\"id\":\"g26_se\",\"year\":2026,\"adults\":[{\"wages\":0,\"selfEmployment\":200000}],\"children\":[{\"age\":5}]}").benefits = 0
#guard (checkOut "{\"id\":\"g26_now5\",\"year\":2026,\"w5Contrib\":false,\"adults\":[{\"wages\":120000}],\"children\":[{\"age\":5}]}").benefits = 0
#guard (checkOut "{\"id\":\"g26_swap1\",\"year\":2026,\"married\":true,\"adults\":[{\"wages\":120000},{\"wages\":0}],\"children\":[{\"age\":5}]}").benefits = 600
#guard (checkOut "{\"id\":\"g26_swap2\",\"year\":2026,\"married\":true,\"adults\":[{\"wages\":0},{\"wages\":120000}],\"children\":[{\"age\":5}]}").benefits = 600
#guard (checkOut "{\"id\":\"g26_both\",\"year\":2026,\"married\":true,\"adults\":[{\"wages\":120000},{\"wages\":120000}],\"children\":[{\"age\":5}]}").benefits = 600
#guard (checkOut "{\"id\":\"g26_14p\",\"year\":2026,\"adults\":[{\"wages\":120000}],\"children\":[{\"age\":14}]}").benefits = 0
#guard (checkOut "{\"id\":\"g26_16s\",\"year\":2026,\"adults\":[{\"wages\":120000}],\"children\":[{\"age\":16,\"student\":true}]}").benefits = 600
#guard (checkOut "{\"id\":\"g26_20d\",\"year\":2026,\"adults\":[{\"wages\":120000}],\"children\":[{\"age\":20,\"disabled\":true}]}").benefits = 600
#guard (checkOut "{\"id\":\"g26_21s\",\"year\":2026,\"adults\":[{\"wages\":120000}],\"children\":[{\"age\":21,\"student\":true}]}").benefits = 0
#guard (checkOut "{\"id\":\"g26_pens\",\"year\":2026,\"mrCnamPrivatePension\":true,\"adults\":[{\"pension\":100000}],\"children\":[{\"age\":5}]}").benefits = 600

end MrTax
