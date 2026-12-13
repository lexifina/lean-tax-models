import TaxKernel.World
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Chad: IRPP on wages ("impôt sur les revenus du travail"), tax year 2025

Sources (archived copies of dgi.td, the tax directorate's site, which now answers 403/suspended; files in `td/law/`):
* Loi de finances 2023 (dgi.td/docs/lf/LF2023.pdf, archived 2023-05-27; scanned, OCR `lf2023.ocr61-88.txt`, numbers
  checked against the page images), art. 36: from 1 January 2023 the CGI's article 1 reads: "I- Il est établi un impôt
  annuel sur le revenu des personnes physiques ... assis d'une part sur les revenus du travail et d'autre part sur les
  revenus du capital. II- Constituent les Revenus du Travail : 1° Traitements, salaires, indemnités, émoluments et rentes
  viagères ... IV- Le calcul de l'Impôt sur les Revenus du Travail se fait par application du Barème progressif ...
  0 à 800 000 : 0% ; 800 001 à 6 000 000 : 10,5% ; 6 000 001 à 7 500 000 : 15% ; 7 500 001 à 9 000 000 : 20% ;
  9 000 001 à 12 000 000 : 25% ; Plus de 12 000 000 : 30% (Le reste sans changement)". The unchanged V reads "Le calcul
  de l'Impôt sur les Revenus du Capital se fait par application du taux de 20% au revenu net de chaque catégorie."
* Loi 008/AN/SENAT/2025, art. 4, CGI art. 2, ancien et nouveau : « revenus réalisés dans l’État ou en provenant,
  et à raison desdits revenus ». The ordinary resident wage schedule does not establish nonresident liability.
* LF 2024 circular (archived 2024-02-16): Prélèvement pour la Sécurité Alimentaire (PSA)
  "Le tarif du PSA est de 400 FCFA et s'applique sur l'ensemble des traitements et salaires" (monthly; official
  secondary: the LF 2024 text itself was archived truncated).
* DGI, Code général des impôts, édition officielle 2025, arts. 9 II, 46–48, 109, 111 and 115. Art. 47 deducts
  mandatory payroll retentions. Art. 48 I: « Abrogé (LFI 2018) »; art. 109: « Abrogé (art 12 LFI 2018) ».
  The former professional allowance, family quotient and thousand-franc floor do not enter ordinary annual wage IRPP.
  LF 2026 art. 3 retains the annual wage schedule and reference to CGI 9 II; art. 18 concerns different provisions.
* CGI art. 45, 1°: « Sont affranchis de l'impôt : 1° Les pensions d'une manière générale ». LF 2026 art. 8
  reproduces this provision in the prior text and adds only 18° (« Le reste sans changement »).
* CGI art. 3, 3° (2025), art. 45, 18° (2026): « Les salaires versés aux personnes vivant avec un handicap,
  tant dans le secteur public que dans le secteur privé ». Per adult, `tdQualifyingDisability: true` states
  qualification for that year; in 2026 the definition is that of the Labour Code and ILO texts (LF 2026 arts. 5, 8).
Employee CNPS contributions: rate not reached; optional input `cnpsEmployee` (annual household total), 0 by default.
-/

namespace TdTax
open TaxKernel

-- provenance: statute (LF 2026 art. 30, CGI art. 229 (nouveau) IV: IGL for turnover below 50 millions of FCFA)
def iglTurnoverMax : Int := 50000000

def pct (bp x : Int) : Int := divR .halfUp (x * bp) 10000

/-- CGI art. 1 IV as rewritten by LF 2023 art. 36. -/
def sched : Schedule := Schedule.ofList [(0, 0), (800000, 1050), (6000000, 1500), (7500000, 2000), (9000000, 2500), (12000000, 3000)]

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide
def deduction : Int := 4000      -- CGI 2016 art. 48 I (assumed unchanged)
def capitalRate (year : Nat) : Int := if year == 2026 then 1500 else 2000
private def residentFlags (record : Lean.Json) : Bool :=
  ["resident", "taxResident"].all fun key =>
    match record.getObjVal? key with
    | .error _ => true
    | .ok value => value == .bool true

def ordinaryResident (adult : Lean.Json) : Bool :=
  residentFlags adult && ["residence", "residenceCountry"].all fun key =>
    match adult.getObjVal? key with
    | .error _ => true
    | .ok value => value.getStr?.toOption.any (fun country => country.toUpper == "TD")

private def residentCapitalScope (c : HouseholdLine) : Bool :=
  residentFlags c.raw && (TaxKernel.K.«adults».arr c.raw).all ordinaryResident

def psaMonth : Int := 400        -- LF 2024 (circular 001)

private def transportExempt (year : Nat) (wages : Int) (adult : Lean.Json) : Option Nat := do
  let .ok value := adult.getObjVal? TaxKernel.K.«tdMonthlyPay».name | return 0
  let rows ← value.getArr?.toOption
  if rows.isEmpty then return 0
  guard (year == 2025 || year == 2026)
  guard (rows.size ≤ 12)
  let mut months : List Nat := []
  let mut included := 0
  let mut exempt := 0
  for row in rows do
    let amount := fun key => (row.getObjVal? key).toOption.bind (·.getNat?.toOption)
    let month ← amount "month"
    guard (month ≥ 1 && month ≤ 12 && !months.contains month)
    if (row.getObjVal? TaxKernel.K.«year».name).isOk then guard (amount "year" == some year)
    let base ← amount "baseSalary"
    let allowance ← amount "transportAllowanceInWages"
    let allStaff ← (row.getObjVal? TaxKernel.K.«transportForAllStaff».name).toOption.bind (·.getBool?.toOption)
    months := month :: months
    included := included + base + allowance
    if allStaff then exempt := exempt + min allowance (base * 30 / 100)
  guard (included ≤ wages.toNat)
  return exempt

structure Person where
  taxable : Int
  tax : Int
  deriving Repr

def person (wages social : Int) : Person :=
  let net := pos (pos wages - social)
  let taxable := toMultiple .down 1000 (pos (net - pct deduction net))
  { taxable := taxable, tax := sched.tax Rule.unitDown taxable }

private def annualWage (wages social : Int) : Person :=
  let taxable := pos (pos wages - pos social)
  { taxable := taxable, tax := sched.tax Rule.unitDown taxable }

def out (c : HouseholdLine) : Out :=
  let soc := (c.int? "cnpsEmployee").getD 0
  let n := c.adults.length
  /- W5 review pass 2 (sweep P2-6): the household-total employee contribution is allotted to the adults in
  proportion to their wages (each person's own contribution is deducted from that person's income); it was halved, which
  gave a one-earner couple half its deduction. Halves only when nobody has wages. -/
  let socW : List Int := c.adults.map (fun a => pos a.wages)
  let wsumS := sumInts socW
  let socBy (x : Int) (i : Nat) : Int :=
    if n ≤ 1 then x else if wsumS = 0 then (if i = 0 then half1 x else half2 x)
    else if i = 0 then x - divR .down (x * socW.getD 1 0) wsumS else divR .down (x * socW.getD 1 0) wsumS
  let share (i : Nat) : Int := socBy soc i
  let adultFacts := TaxKernel.K.«adults».arr c.raw
  let modelYear := c.year == 2025 || c.year == 2026
  let unpriced := c.adults.zipIdx.map fun (adult, index) =>
    let facts := adultFacts[index]?.getD .null
    -- 2026-11-30: CGI 2025 art. 2 III: "Les personnes physiques de nationalité tchadienne ou étrangère n'ayant ni
    -- domicile ni résidence dans la République du Tchad pour autant qu'elles aient des revenus réalisés dans l'État ou en
    -- provenant, et à raison desdits revenus" are liable to the IRPP: from 2026 a non-resident's Chad pay is on the barème.
    c.year == 2025 && adult.wages > 0 && !ordinaryResident facts && !TaxKernel.K.«tdQualifyingDisability».bool facts
  let transport := (c.adults.zipIdx).map fun (adult, index) =>
    if unpriced.getD index false then some 0 else transportExempt c.year adult.wages (adultFacts[index]?.getD .null)
  let wage := if modelYear then annualWage else person
  /- CGI (édition officielle 2025) art. 1 II 2° and 4°, IV and art. 9 II: « Constituent les revenus du travail ... 2° Bénéfices
  des activités industrielles, commerciales, artisanales, agricoles et minières ; ... 4° Bénéfices des professions non
  commerciales »; « Le calcul de l'impôt sur les revenus du travail se fait par application du barème progressif aux
  revenus visés à l'article 9-II »; « Le revenu du travail est constitué par la somme des revenus nets catégoriels du
  travail ». Art. 31 keeps under the liberatory IGL the « personnes physiques réalisant un chiffre d'affaires annuel hors
  taxe inférieur à 50 millions »: a net profit of 50 000 000 or more cannot come from such a turnover, so it is on the
  scale with the pay; a smaller profit is on the scale when the adult states `tdRegimeReel` = true, and otherwise stays
  uncomputed here (IGL by turnover class and zone: TdGlobal/RetailRegime.lean facts). -/
  let seOn (a : Adult) (i : Nat) : Int :=
    if modelYear && a.selfEmployment > 0 &&
        (a.selfEmployment ≥ iglTurnoverMax || adultFacts[i]?.any (fun adult => TaxKernel.K.«tdRegimeReel».bool adult)) then a.selfEmployment else 0
  let ps := (c.adults.zip (List.range n)).map fun (a, i) =>
    if unpriced.getD i false || adultFacts[i]?.any (fun adult => TaxKernel.K.«tdQualifyingDisability».bool adult) then wage (seOn a i) 0
    else wage (a.wages - Int.ofNat ((transport[i]?.join).getD 0) + seOn a i) (share i)
  let wageTax := sumInts (ps.map (·.tax))
  -- 2026-11-30: art. 2 III also charges a non-resident's Chad-source capital income (household aggregates are domestic).
  let residentCapital := residentCapitalScope c || c.year == 2026
  let scopedRent := modelYear && residentCapital
  let rentTax := if scopedRent then pct (if c.year == 2026 then 1000 else 2000) (pos c.rentalIncome) else 0
  let securitiesTax := if modelYear && !residentCapital then 0 else pct (capitalRate c.year) (pos c.interest + pos c.dividends)
  let capTax := securitiesTax + rentTax
  let capNote := if c.year == 2026 then "taxable net interest and dividends 15 % (CGI art. 1 V)"
    else "capital income 20 % (art. 1 V)"
  let psa := 12 * psaMonth * (c.adults.filter (·.wages > 0)).length
  let unsup :=
    (if modelYear && adultFacts.any (fun adult => (adult.getObjVal? TaxKernel.K.«wagesForWorkAbroad».name).toOption.any (fun value => value.getInt?.toOption != some 0)) then
      ["CGI arts. 1–2: the separate adult foreign-work amount is not assessed from this field or added to global gross resources. Report a receipt only once; source, residence and treaty treatment may affect liability."] else []) ++
    (if c.year == 2026 && !residentCapitalScope c then ["CGI art. 2 III (2026): a non-resident is taxed on Chad-source pay and capital income as a resident; treaty relief, deemed domicile and public-service cases not applied"] else []) ++
    (if unpriced.any id then ["CGI art. 2: wage IRPP not assessed for an earner outside the ordinary resident case. Chad-source pay, deemed domicile, public service and treaty treatment may affect liability. Omission is not an exemption; separate PSA and social amounts do not determine IRPP."] else []) ++
    (if transport.any (·.isNone) then ["CGI art. 45, 13°: incomplete or inconsistent monthly pay facts; the ordinary gross-wage estimate includes any unverified transport allowance."] else []) ++
    (if (c.adults.map (·.selfEmployment)).any (· ≠ 0) then ["self-employment: a profit of 50 000 000 FCFA or more, or with tdRegimeReel = true, is taxed on the scale with the pay (CGI arts. 1 II, 1 IV, 9 II); below that the liberatory IGL (arts. 31-37) needs the turnover class and zone and is not computed from the profit; minimum tax and instalments not modelled"] else []) ++
    (if c.rentalIncome == 0 then (if c.capitalGains != 0 then ["annual rental income and capital gains not modelled"] else []) else
      (if !scopedRent then ["Annual aggregate rent not assessed: year or recipient residence is outside the ordinary resident case; ownership, source and treaty treatment not determined."]
       else if c.rentalIncome < 0 then ["Rental loss not offset against other categories; prior losses and carry-forward not assessed."]
       else [if c.year == 2026 then "CGI art. 1 V: annual IRPP/loyer on ordinary resident net property rent at 10%, before prepayments. No second deduction, withholding or foreign tax credit calculated."
             else "CGI art. 1 ancien: annual IRPP on ordinary resident net property rent at 20%, before prepayments. No second deduction, withholding or foreign tax credit calculated."]) ++
      (if c.capitalGains != 0 then ["Annual capital gains not assessed from an unclassified aggregate."] else [])) ++
    (if c.interest ≠ 0 || c.dividends ≠ 0 then
      [if modelYear && !residentCapital then "CGI art. 2: worldwide annual securities income not assessed on these residence facts. Unallocated totals do not establish a recipient or Chad-source amount; any source tax or treaty liability is undetermined."
       else "Annual household interest and dividends represent ordinary net taxable personal income; instrument-specific exemptions, source tax credits and nonresident rules are not determined from these totals."] else []) ++
    (if soc = 0 then ["employee CNPS contribution not modelled (rate not reached): give cnpsEmployee to deduct it"] else [])
  Out.make c "TD" "XAF" (wageTax + capTax) (surtaxes := [("PSA", psa)]) (employeeSocial := soc)
    (detail := [Out.d "taxableIncome" (sumInts (ps.map (·.taxable))), Out.d "irppTravail" wageTax, Out.d "irppCapital" capTax,
      Out.dStr "note" ((if modelYear then "Annual wage IRPP: taxable pay less reported compulsory social withholding (CGI arts. 1 IV, 9 II, 46–48); arts. 48 I and 109 repealed. " else "Historical wage-base estimate. ") ++ capNote ++ "; PSA 400 FCFA a month")])
    (unsupported := unsup ++ (if modelYear && (c.int? "pensionContributions").getD 0 != 0 then
      ["CGI art. 47: a household pension contribution does not establish a compulsory employer withholding for a qualifying retirement pension; no separate deduction from this aggregate."] else []))

def country : Country := { code := "TD", name := "Chad (IRPP revenus du travail)", currency := "XAF", year := "2025", compute := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide

/- Hand-computed: gross 6 000 000: less 40 % = 3 600 000; 10.5 % x 2 800 000 = 294 000. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (person 6000000 0).tax = 294000
/- gross 30 000 000: 18 000 000: 546 000 + 225 000 + 300 000 + 750 000 + 30 % x 6 000 000 = 3 621 000. -/
#guard (person 30000000 0).tax = 3621000

end TdTax
