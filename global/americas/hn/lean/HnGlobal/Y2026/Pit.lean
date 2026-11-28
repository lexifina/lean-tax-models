import HnGlobal.Model

/-! # Honduras 2026: Impuesto Sobre la Renta of a resident individual (hn pit)

Written for fiscal year 2026 from the 1.x model `HnTax` (vendored, not edited), reusing `HnTax.art13Deduction`,
`HnTax.art13DeductionOver65` and the 1.x output shape, with the 2026 scale:
* Acuerdo SAR-01-2026 (La Gaceta No. 37,051, 23 January 2026; sar.gob.hn download page) raises the LISR art. 22 b)
  scale by 4.98 % from fiscal year 2026: TABLA PROGRESIVA 2026 "Exentos L 0.01 - L228,324.32; 15% L228,324.33 -
  L348,154.10; 20% L348,154.11 - L809,660.75; 25% L809,660.76 en adelante". Rates unchanged.
* LISR art. 13 a) deductions confirmed by SAR2026 AB12: L40,000 below65 / L80,000 from65; Art30(14) fixed L30,000 from60 confirmed by AC12. -/
namespace HnGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

/-- Acuerdo SAR-01-2026 / LISR art. 22 b): marginal bands in centavos ("Desde" of each taxed band less one centavo). -/
def tabla2026 : Schedule := Schedule.ofList [(0, 0), (22832432, 1500), (34815410, 2000), (80966075, 2500)]

/-- As `HnTax.person`, on the 2026 scale. -/
def person26 (wage se rent : Int) (age : Nat) (pensionPaid : Int := 0)
    (adultBeneficiary : Option Bool := none) : HnTax.Person :=
  let gross := pos wage + pos se + pos rent
  let ded := (if age >= 65 then HnTax.art13DeductionOver65 else HnTax.art13Deduction) +
    HnTax.adultMedicalDeduction age adultBeneficiary -- Decreto 199-2006 arts. 3, 30(14); SAR 2026 AB12 / AC12.
  let base := pos (gross - ded - pos pensionPaid) -- LISR art. 10(h): "aportaciones hechas"; SAR 2026 AF -> AI -> AN -> AJ.
  { base, tax := divR .halfUp (tabla2026.ticks (base * 100)) (BP * 100) }

/-- As `HnTax.out`, on the 2026 scale (same unsupported texts, plus the deduction note). -/
def out26 (c : Canon) : Out :=
  let n := c.adults.length
  let sh := fun (x : Int) => if n == 2 then [half1 x, half2 x] else [x]
  let pensionPaid := (List.range n).map fun i => HnTax.pensionPaidInput c i 0
  let ps := (((c.adults.zip (List.range n)).zip (sh c.rentalIncome)).zip pensionPaid).map fun (((a, i), r), p) =>
    person26 a.wages a.selfEmployment r a.age p
      (c.bool? (if i = 0 then "hnAdultBenefit1" else "hnAdultBenefit2"))
  /- Decreto199-2006 art.30(14), La Gaceta31361, 21July2007: "por la compra de medicamentos, materiales médicos, prótesis".
     Official SAR held PDF SHA25645b0d3c3f59b8a827c5149d73a69a146ceff83faa29fda5273aa2c75a1a3d966; URL
     Fixed2025/2026 amount confirmed by annual SAR workbooks; full amendment chain unread. -/
  let unsup :=
    ["employee contributions: IHSS liability continues under Decreto 48-2024 arts. 1-2; the 2026 board ceiling is unread, so employeeSocial is an unpriced placeholder; current RAP figures unread; pensionContributions declares actual qualifying annual household pension payments shared equally; hnIVMPaid1/2 identify known public subtotals within the full pension total under LISR art. 10(h)",
     "the 13th and 14th month salaries are taxed with the rest of the wage (their exemptions, Codigo del Trabajo / LISR art. 10, not modelled)",
     "Decreto 199-2006 arts. 3, 30(14): resident adults aged 60+ receive the published fixed medical allowance; hnAdultBenefit1/2 declare beneficiary exceptions including recognized retirees; detailed purchase discounts not modelled",
     "2026: LISR art. 13(a) L40,000 below 65 / L80,000 from 65 confirmed by SAR 2026 AB12; full intervening amendment chain not read"] ++
    (if c.interest != 0 || c.dividends != 0 || c.capitalGains != 0 then ["interest, dividends and capital gains: final withholding regimes (10 %) not read; ignored"] else []) ++
    (if c.rentalIncome != 0 then ["rent: taxed in the global base; the cedular tax on residential rent (Codigo 106) not modelled"] else []) ++
    (if c.adults.any (·.selfEmployment != 0) then ["selfEmployment: gross taxed; art. 13 b) expenses not modelled"] else []) ++
    (if c.adults.any (·.pension != 0) then ["pensions: not modelled"] else [])
  Out.make c "HN" "HNL" (sumInts (ps.map (·.tax)))
    (detail := [Out.dStr "employeeSocialStatus" (if c.adults.zipIdx.any (fun (a, i) => a.wages > 0 && (c.bool? (if i == 0 then "hnIHSSMember1" else "hnIHSSMember2")).getD true) then "unpriced" else "computed_zero"), Out.d "taxableIncome" (sumInts (ps.map (·.base))), Out.d "pensionContributionDeduction" (sumInts pensionPaid)] ++ HnTax.pensionIvmDetail c pensionPaid)
    (unsupported := unsup)

def k26 : Country := { HnTax.country with year := "2026", compute := out26, computeWith := fun _ c => out26 c }

def pitEvidence : String :=
  "Acuerdo SAR-01-2026 (La Gaceta 37,051, 23.1.2026): LISR art. 22 b) TABLA PROGRESIVA 2026 exempt to L228,324.32, 15 % to L348,154.10, 20 % to L809,660.75, 25 % above (+4.98 %); art. 13 a) deductions confirmed by SAR2026 AB12; Art30(14) AC12 (hn pit)"

/-! Guards (PATTERN.md section 7), one resident aged 40 (deduction L 40,000): every moved threshold on both sides in
both years. Base 228,324: 2026 exempt, 2025 15 % x 10,830.84 = 1,624.63 -> 1,625. Base 348,154: 2026 15 % x
119,829.68 = 17,974.45 -> 17,974; 2025 17,121.80 + 20 % x 16,515.50 = 20,424.90 -> 20,425. Base 1,000,000: 2026
17,974.47 + 92,301.33 + 25 % x 190,339.25 = 157,860.61 -> 157,861; 2025 162,231.48 -> 162,231. Base 200,000 (no
threshold moved below it): 0 in both years. -/
#guard (person26 268324 0 0 40).tax == 0
#guard (HnTax.person 268324 0 0 40).tax == 1625
#guard (person26 278324 0 0 40).tax == 1500
#guard (person26 388154 0 0 40).tax == 17974
#guard (HnTax.person 388154 0 0 40).tax == 20425
#guard (person26 1040000 0 0 40).tax == 157861
#guard (HnTax.person 1040000 0 0 40).tax == 162231
#guard (person26 240000 0 0 40).tax == (HnTax.person 240000 0 0 40).tax
#guard divR .halfUp (tabla2026.ticks 34815410) (BP * 100) == 17974

end HnGlobal.Y2026
