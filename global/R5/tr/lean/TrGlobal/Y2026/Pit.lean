import TrTax.Legacy
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-! # Türkiye 2026: the 1.x wage tax, minimum-wage exemption, premiums, stamp duty and declaration with 2026 values

The 1.x parameters (`TrTax/Params.lean`) are constants without a year, so the 2026 model re-states `TrTax/Basic.lean`
(same steps, same readings R1 and R2) on these 2026 values (builder 3, research `y2026/research/tr.json` pit and
RESEARCH_ERRATA 2026-11-22):
* GVK m. 103 tariffs for 2026 income: Gelir Vergisi Genel Tebliği (Seri No: 332), RG 31.12.2025 (5. mükerrer):
  "190.000 TL'ye kadar % 15; 400.000 TL'nin 190.000 TL'si için 28.500 TL, fazlası % 20" ...; wages
  "(ücret gelirlerinde 1.500.000 TL'nin 400.000 TL'si için 70.500 TL), fazlası % 27"; 5.300.000 TL fourth band limit.
* Minimum wage 2026: 1 101 TL a day, 33 030 TL a month (Asgari Ücret Tespit Komisyonu Kararı 2025/1, RG 26.12.2025).
* 5510 s. 82 (1) as amended by Kanun 7566 md. 24 (from 1.1.2026): ceiling 9 x the minimum wage (297 270 TL a month).
* Employee premiums: MYÖ 9 % (Kanun 7566 changes only the total and the employer share), GSS 5 % and İSK 1 % (not
  amended by 7566; other acts not checked: B).
* GVK m. 21 rent exemption 58 000 TL (GVGT 332); its loss limit = the wage tariff's third band, 1 500 000 TL; GVK m. 86
  (1) (b) declaration limit = the fourth band, 5 300 000 TL.
* Not re-read for 2026 and kept: stamp duty 7,59 per mille (DVK (1) sayılı tablo IV-1 (b)), the 15 % lump-sum expense
  (GVK m. 74), the GVK m. 23 (18) exemption wording. -/

namespace TrGlobal.Y2026.Pit
open TaxKernel TrTax

def tariffTL26 : Schedule := Schedule.ofList [(0, 1500), (190000, 2000), (400000, 2700), (1000000, 3500), (5300000, 4000)]

-- provenance: property (well-formedness of the parameter record)
theorem tariffTL26_valid : TaxKernel.Schedule.wf tariffTL26 = true := by decide
def wageTariffTL26 : Schedule := Schedule.ofList [(0, 1500), (190000, 2000), (400000, 2700), (1500000, 3500), (5300000, 4000)]

-- provenance: property (well-formedness of the parameter record)
theorem wageTariffTL26_valid : TaxKernel.Schedule.wf wageTariffTL26 = true := by decide
/- The printed cumulative amounts of GVGT 332 (TL): 28 500 at 190 000, 70 500 at 400 000, 232 500 at 1 000 000 and
1 737 500 at 5 300 000 (general); wages 367 500 at 1 500 000 and 1 697 500 at 5 300 000. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard tariffTL26.ticks 190000 / BP = 28500 ∧ tariffTL26.ticks 400000 / BP = 70500
#guard tariffTL26.ticks 1000000 / BP = 232500 ∧ tariffTL26.ticks 5300000 / BP = 1737500
#guard wageTariffTL26.ticks 1500000 / BP = 367500 ∧ wageTariffTL26.ticks 5300000 / BP = 1697500
def tariff26 : Schedule := tariffTL26.mapLo (· * KR)

-- provenance: property (well-formedness of the parameter record)
theorem tariff26_valid : TaxKernel.Schedule.wf tariff26 = true := by decide
def wageTariff26 : Schedule := wageTariffTL26.mapLo (· * KR)

-- provenance: property (well-formedness of the parameter record)
theorem wageTariff26_valid : TaxKernel.Schedule.wf wageTariff26 = true := by decide
def minWage26 : Int := 3303000
def ssCeiling26 : Int := minWage26 * 18 / 2
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ssCeiling26 = 29727000
def rentExemptTL26 : Int := 58000
def rentExemptLimitTL26 : Int := 1500000
def wageDeclLimitTL26 : Int := 5300000

-- 5510 provisional art. 14(a): eligible SGDP employee share is 30% / 4 = 7.5%; GVK art. 63(2).
def premium26 (g : Int) (employeeRate : Int := rateEmployee) : Int :=
  divR .halfUp (min g ssCeiling26 * employeeRate) BP
def wageT26 (x : Int) : Int := wageTariff26.ticks x / BP
def genT26 (x : Int) : Int := tariff26.ticks x / BP
def mwBase26 : Int := minWage26 - premium26 minWage26

def monthFig26 (w : Int) (m : Int) (housing : Int := 0) (employeeRate : Int := rateEmployee) : Month :=
  let cumBase := fun (k : Int) => (List.range (Int.toNat k)).foldl (fun s (i : Nat) =>
    let month := (i : Int) + 1
    let cash := monthOf w month
    s + (cash + monthOf housing month - premium26 cash employeeRate)) 0
  let cash := monthOf w m
  let g := cash + monthOf housing m
  let p := premium26 cash employeeRate
  let cum := cumBase m
  let prev := cumBase (m - 1)
  let own := wageT26 cum - wageT26 prev
  let mw := wageT26 (m * mwBase26) - wageT26 ((m - 1) * mwBase26)
  { gross := g, prem := p, base := g - p, cum, taxGross := own, exempt := min own mw,
    stamp := divR .halfUp (pos (g - minWage26) * stampNum) stampDen }

def wageYear26 (wTL : Int) (housingTL : Int := 0) (employeeRate : Int := rateEmployee) : WageYear :=
  if wTL ≤ 0 && housingTL ≤ 0 then ⟨0, 0, 0, 0, 0, 0⟩ else
  let w := pos wTL * KR
  let ms := months.map (fun month => monthFig26 w month (housingTL * KR) employeeRate)
  { premiums := sumInts (ms.map (·.prem)), base := sumInts (ms.map (·.base)),
    taxGross := sumInts (ms.map (·.taxGross)), exempt := sumInts (ms.map (·.exempt)),
    tax := sumInts (ms.map fun x => pos (x.taxGross - x.exempt)), stamp := sumInts (ms.map (·.stamp)) }

def rentNet26 (rentTL grossTL : Int) (seFiler : Bool := false) : Int :=
  if rentTL ≤ 0 then 0 else
  let ex := if !seFiler && grossTL ≤ rentExemptLimitTL26 then min rentTL rentExemptTL26 else 0
  let taxable := (rentTL - ex) * KR
  taxable - divR .down (taxable * rentLumpRate) BP

def person26 (wTL seTL rentTL : Int) (housingTL : Int := 0) (employeeRate : Int := rateEmployee) : Person :=
  let wy := wageYear26 wTL housingTL employeeRate
  let gross := wTL + housingTL + seTL + rentTL
  let rn := rentNet26 rentTL gross (seTL != 0)
  let se := pos seTL * KR
  let other := rn + se
  let decl := wy.base > wageDeclLimitTL26 * KR
  let dt := if other ≤ 0 then 0 else
    if decl then pos (genT26 (wy.base + other) - genT26 wy.base) else genT26 other
  { wage := wy, rent := rn, se, wagesDeclared := decl, declTax := dt }

/-! ### Birth grant (Doğum Yardımı) — Decree-Law No. 633 Ek Madde 4 (as amended by Law No. 7546 Art. 14)

Official sources verified verbatim (tax year 2026):
1. Law No. 7546 Art. 14 (adopted 27.03.2025, Official Gazette No. 32857, 30.03.2025),
   URL: https://www.resmigazete.gov.tr/eskiler/2025/03/20250330-1.htm
   amending Decree-Law No. 633 (03.06.2011) Ek Madde 4 (consolidated text verified on Mevzuat Bilgi Sistemi:
   https://www.mevzuat.gov.tr/anasayfa/MevzuatFihristDetayIframe?MevzuatTur=4&MevzuatNo=633&MevzuatTertip=5):
   * Ek Madde 4(1): "Türk vatandaşlarına, 1/1/2025 ve sonrasında canlı doğan çocukları için başvuru yapılması ve
     Türkiye'de ikamet ediyor olmaları koşuluyla; a) Birinci çocuk için tek seferlik 5.000 TL, b) İkinci çocuk için
     başvurunun yapıldığı ay itibarıyla 5 yaşını tamamlayana kadar (altmışıncı ay dâhil) aylık 1.500 TL, c) Üçüncü
     ve sonraki çocuklar için başvurunun yapıldığı ay itibarıyla 5 yaşını tamamlayana kadar (altmışıncı ay dâhil)
     aylık 5.000 TL, tutarında doğum yardımı yapılır."
   * Ek Madde 4(2): "Doğum yardımı ödemeleri, 29/5/1986 tarihli ve 3294 sayılı Sosyal Yardımlaşma ve Dayanışmayı
     Teşvik Kanununun 2 nci maddesi kapsamında muhtaçlık şartı aranmaksızın Sosyal Yardımlaşma ve Dayanışmayı
     Teşvik Fonundan yapılır." (non-means-tested)
   * Ek Madde 4(3): "Doğum yardımı, hiçbir vergi ve kesintiye tabi tutulmaksızın ödenir ve haczedilemez."
     (tax-exempt cash benefit booked in `benefits`, excluded from `incomeTax` and `employeeSocial`)
2. Doğum Yardımı Yönetmeliği (Presidential Decision No. 9721 of 09.04.2025, RG No. 32866, 10.04.2025),
   consolidated live text verified on Mevzuat Bilgi Sistemi:
   https://www.mevzuat.gov.tr/anasayfa/MevzuatFihristDetayIframe?MevzuatTur=21&MevzuatNo=9721&MevzuatTertip=5
   (amounts unchanged at 5.000 TL / 1.500 TL / 5.000 TL in 2026; no Presidential revaluation decree under
   Ek Madde 4(1) has amended Madde 9(4)):
   * Madde 5(1): (a) live birth on or after 1/1/2025; (b) mother or father or both Turkish citizen;
     (c) residence in Turkey; (ç) duly filed application.
   * Madde 8(3): "Çocuk sayısının tespitinde, 1/1/2025 tarihinden önce doğmuş olan çocuklar da dikkate alınır."
     (older children born before 1/1/2025 count toward birth order while receiving 0 themselves)
   * Madde 9(4): 5.000 TL one-time (1st child), 1.500 TL/month (2nd child), 5.000 TL/month (3rd+ child) through
     completion of age 5 (60th month inclusive).

Conditions status (2026):
* Birth date >= 1/1/2025: modelled (`age ≤ 1` in tax year 2026; `age == 0` born 2026, `age == 1` born 2025).
* Birth order including pre-2025 children (Madde 8(3)): modelled by sorting `c.children` by `age` descending.
* 1st child one-time 5.000 TL: modelled in birth year (`rank == 1 && age == 0`); 1st child aged 1 in 2026 was born
  in 2025 (0 in 2026).
* 2nd child (18.000 TL/year) & 3rd+ child (60.000 TL/year) through age 5 (60th month inclusive): modelled for
  `age ≤ 1` in 2026 (annualized 12 months; partial birth-month proration in birth year not modelled because
  `HouseholdLine.Child` stores whole-year `age` only).
* Residence in Turkey (Madde 5(1)(c)): input flag (`resident`, `taxResident`, `nonResident`; defaults to resident
  when unstated).
* Turkish citizenship of at least one parent (Madde 5(1)(b)): input flag (`citizen`, `turkishCitizen`; defaults to
  Turkish citizen when unstated).
* Application filed & live birth (Madde 5(1)(a),(ç)): not modelled as separate flags (assumed satisfied).
* Non-means-tested (Ek Madde 4(2)) & tax-exempt (Ek Madde 4(3)): modelled. National central-government benefit. -/
def dogumYardimiFirstOneTimeTL26 : Int := 5000
def dogumYardimiSecondMonthlyTL26 : Int := 1500
def dogumYardimiThirdPlusMonthlyTL26 : Int := 5000

def dogumYardimiEligible26 (c : HouseholdLine) : Bool :=
  if c.adults.isEmpty then false else
  let topResident :=
    TaxKernel.K.«resident».bool c.raw true &&
    TaxKernel.K.«taxResident».bool c.raw true &&
    !TaxKernel.K.«nonResident».bool c.raw false
  let topCitizen :=
    TaxKernel.K.«citizen».bool c.raw true &&
    TaxKernel.K.«turkishCitizen».bool c.raw true
  let adultsJson := (TaxKernel.K.«adults».arr c.raw).toList
  let anyAdultResident :=
    if adultsJson.isEmpty then true
    else adultsJson.any fun a =>
      TaxKernel.K.«resident».bool a true &&
      TaxKernel.K.«taxResident».bool a true &&
      !TaxKernel.K.«nonResident».bool a false
  let anyAdultCitizen :=
    if adultsJson.isEmpty then true
    else adultsJson.any fun a =>
      TaxKernel.K.«citizen».bool a true &&
      TaxKernel.K.«turkishCitizen».bool a true
  topResident && topCitizen && anyAdultResident && anyAdultCitizen

/-- Annual 2026 birth-grant cash benefit (TL) under Decree-Law No. 633 Ek Madde 4
    as amended by Law No. 7546 Art. 14. Invoked exclusively by the 2026 model. -/
def dogumYardimi26 (c : HouseholdLine) : Int :=
  if !dogumYardimiEligible26 c || c.children.isEmpty then 0 else
  let agesDesc := (c.children.map (·.age)).mergeSort (fun a b => decide (a ≥ b))
  sumInts (agesDesc.zipIdx.map fun (age, idx) =>
    let rank := idx + 1
    if age > 1 then 0
    else if rank == 1 then
      if age == 0 then dogumYardimiFirstOneTimeTL26 else 0
    else if rank == 2 then dogumYardimiSecondMonthlyTL26 * 12
    else dogumYardimiThirdPlusMonthlyTL26 * 12)

/-- `TrTax.out` with the 2026 person; one more unsupported line names the values kept from 2025. -/
def out26WithHousing (c : HouseholdLine) (housingValues : List Int) (employeeRates : List Int := [])
    (rentOwner : Option Nat := none) : Out :=
  let rentShares := TrTax.homeRentalShares c rentOwner
  let ps := (c.adults.zip rentShares).zipIdx.map fun ((a, r), idx) =>
    person26 a.wages a.selfEmployment r (housingValues.getD idx 0) (employeeRates.getD idx rateEmployee)
  let wageTax := sumInts (ps.map (·.wage.tax))
  let decl := sumInts (ps.map (·.declTax))
  let stamp := sumInts (ps.map (·.wage.stamp))
  let prem := sumInts (ps.map (·.wage.premiums))
  let dogumYardimi := dogumYardimi26 c
  let unsup :=
    (if c.interest != 0 then ["interest: final withholding at rates set by presidential decision (GVK geçici 67); not modelled"] else []) ++
    (if c.dividends != 0 then ["dividends: half exempt (GVK art. 22 (3)) with withholding under art. 94 at a rate set by presidential decision not reached; not modelled"] else []) ++
    (if c.capitalGains != 0 then ["capitalGains: listed shares taxed by withholding under GVK geçici 67 at rates set by presidential decision; not modelled"] else []) ++
    (if c.adults.any (·.pension != 0) then ["pension: SGK pension treatment not modelled"] else []) ++
    (if c.adults.any (·.selfEmployment != 0) then ["selfEmployment: taken as net income (GVK art. 66-68 expenses unknown); Bağ-Kur premiums (SSK art. 4/1-b) not modelled"] else []) ++
    (if c.charitable != 0 || c.pensionContributions != 0 then ["charitable/pensionContributions: GVK art. 63 (3) and 89 deductions not modelled"] else []) ++
    ["2026: GSS 5 % and İSK 1 % employee rates, stamp duty 7,59 per mille and the GVK m. 23 (18) wording kept from 2025 (not re-read for 2026)"]
  Out.make c "TR" "TRY" (toTL (wageTax + decl)) (surtaxes := [("stampDutyOnWages", toTL stamp)])
    (employeeSocial := toTL prem)
    (benefits := dogumYardimi)
    (detail := TrTax.professionalWithholdingDetail c ++ [Out.d "wageTaxBase" (toTL (sumInts (ps.map (·.wage.base)))),
                Out.d "wageTaxBeforeExemption" (toTL (sumInts (ps.map (·.wage.taxGross)))),
                Out.d "minimumWageExemption" (toTL (sumInts (ps.map (·.wage.exempt)))),
                Out.d "wageTax" (toTL wageTax), Out.d "declaredIncomeTax" (toTL decl),
                Out.d "taxableIncome" (toTL (sumInts (ps.map fun p => p.wage.base + p.rent + p.se))),
                Out.d "dogumYardimi" dogumYardimi,
                Out.dStr "note" "individual assessment; no PIT child relief (GVK art. 31 disability only; art. 32 repealed by Law 7349); tax-exempt cash birth benefit under Decree-Law 633 Ek Madde 4 (Law 7546 art. 14) for children born >= 1.1.2025"])
    (unsupported := unsup)

def out26 (c : HouseholdLine) : Out := out26WithHousing c []

def k26 : Country :=
  { TrTax.country with year := "2026", compute := out26, computeWith := fun _ c => out26 c }

def evidence : String :=
  "GVK m. 103 tariffs 2026 (GVGT 332, RG 31.12.2025), minimum wage 33 030 TL (AÜTK 2025/1), 5510 s. 82 ceiling 9 x (Kanun 7566 md. 24), rent exemption 58 000 TL; birth grant Decree-Law 633 Ek Madde 4 (Law 7546 art. 14, RG 30.03.2025; Regulation 9721, RG 10.04.2025); employee MYÖ 9 % unchanged; GSS 5 %, İSK 1 %, stamp duty 7,59 per mille kept (not re-read); Y2026/Pit.lean"

/- A minimum-wage earner (12 x 33 030 = 396 360 TL): the exemption takes all the wage tax. -/
def hMw : HouseholdLine := { id := "a", adults := [{ age := 35, wages := 396360 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] hMw).incomeTax = 0
/- Year boundary: 396 360 TL in 2025 is above the 2025 minimum wage (312 066 TL): wage tax is due. -/
#guard (TrTax.country.computeWith [] hMw).incomeTax > 0
/- Employee premiums 15 % below the ceiling: 59 454 TL in both years. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] hMw).employeeSocial = 59454
#guard (TrTax.country.computeWith [] hMw).employeeSocial = 59454
/- Ceiling: 4 000 000 TL a year (333 333 TL a month) is above 9 x 33 030 = 297 270 TL: premiums 15 % x 12 x 297 270 =
535 086 TL in 2026; in 2025 the ceiling is 7,5 x 26 005,50 = 195 041,25: 15 % x 12 x 195 041,25 = 351 074 TL. -/
def hHi : HouseholdLine := { id := "a", adults := [{ age := 35, wages := 4000000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] hHi).employeeSocial = 535086
#guard (TrTax.country.computeWith [] hHi).employeeSocial = 351074
/- Rent exemption: 58 000 TL of rent alone is exempt in 2026 (only 47 000 TL in 2025). -/
def hRent : HouseholdLine := { id := "a", adults := [{ age := 60 }], rentalIncome := 58000 }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] hRent).incomeTax = 0
#guard (TrTax.country.computeWith [] hRent).incomeTax > 0
/- General tariff on 1 000 000 TL of self-employment income: 232 500 TL in 2026; 2025: 185 000 + 35 % x 200 000 =
255 000 TL. -/
def hSe : HouseholdLine := { id := "a", adults := [{ age := 45, selfEmployment := 1000000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] hSe).incomeTax = 232500
#guard (TrTax.country.computeWith [] hSe).incomeTax = 255000
/- GVK arts. 21(2), 74(3), 85(2), 103: self-employment return bars residential rent exemption (670 000 TL base),
while standalone residential rent below the art. 103 wage bracket 3 limit keeps the exemption. -/
def hSeRent : HouseholdLine := { id := "a", adults := [{ age := 45, selfEmployment := 500000 }], rentalIncome := 200000 }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] hSeRent).incomeTax = 143400
#guard (TrTax.country.computeWith [] hSeRent).incomeTax = 149900
def hRentOnly200k : HouseholdLine := { id := "a", adults := [{ age := 45 }], rentalIncome := 200000 }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] hRentOnly200k).incomeTax = 18105


/- Decree-Law 633 Ek Madde 4 (Law 7546 art. 14) & Regulation 9721 arts. 5, 8(3), 9(4): 2026 birth grant checks. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] hMw).benefits = 0
#guard (k26.computeWith [] { hMw with children := [{ age := 0 }] }).benefits = 5000
#guard (k26.computeWith [] { hMw with children := [{ age := 1 }] }).benefits = 0
#guard (k26.computeWith [] { hMw with children := [{ age := 5 }] }).benefits = 0
#guard (k26.computeWith [] { hMw with children := [{ age := 8 }, { age := 0 }] }).benefits = 18000
#guard (k26.computeWith [] { hMw with children := [{ age := 2 }, { age := 1 }] }).benefits = 18000
#guard (k26.computeWith [] { hMw with children := [{ age := 1 }, { age := 0 }] }).benefits = 18000
#guard (k26.computeWith [] { hMw with children := [{ age := 0 }, { age := 0 }] }).benefits = 23000
#guard (k26.computeWith [] { hMw with children := [{ age := 10 }, { age := 6 }, { age := 0 }] }).benefits = 60000
#guard (k26.computeWith [] { hMw with children := [{ age := 2 }, { age := 1 }, { age := 0 }] }).benefits = 78000
#guard (k26.computeWith [] { hMw with children := [{ age := 6 }, { age := 11 }] }).benefits = 0
#guard (k26.computeWith [] { hMw with children := [{ age := 0 }], raw := Lean.Json.mkObj [("resident", Lean.Json.bool false)] }).benefits = 0
#guard (k26.computeWith [] { hMw with children := [{ age := 0 }], raw := Lean.Json.mkObj [("citizen", Lean.Json.bool false)] }).benefits = 0
#guard (TrTax.country.computeWith [] { hMw with children := [{ age := 0 }] }).benefits = 0

end TrGlobal.Y2026.Pit

-- B6 statute tests: begin (kuruş, 2026 income; expected values by arithmetic from the anchored exemption (TrGlobal/Anchors.lean) and the quoted GVK articles; not the model's output)
/- GVK md. 21: residential rent of 58 000 TL a year exempt (2026) for a person whose gross income is at most the md. 21
   limit and who is not a business filer; md. 74: 15 % lump-sum costs. Rent 100 000: (100 000 - 58 000) x 85 % =
   35 700 TL; 58 000: 0; 58 001: 1 TL x 85 % = 0,85 TL; as a business filer 100 000 x 85 % = 85 000 TL. -/
-- provenance: statute (GVK md. 21 58 000 TL (2026), via anchor anchor_TrGlobal_Y2026_Pit_rentExemptTL26; md. 74 %15)
#guard TrGlobal.Y2026.Pit.rentNet26 100000 100000 == 3570000
#guard TrGlobal.Y2026.Pit.rentNet26 58000 58000 == 0
#guard TrGlobal.Y2026.Pit.rentNet26 58001 58001 == 85
#guard TrGlobal.Y2026.Pit.rentNet26 100000 100000 true == 8500000
-- B6 statute tests: end
