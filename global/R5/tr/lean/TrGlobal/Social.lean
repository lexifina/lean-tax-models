import TaxKernel.Global
import R5Common
import TrTax
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Türkiye 2025: employer social security premiums (2200)

Sosyal Sigortalar ve Genel Sağlık Sigortası Kanunu No. 5510 (`law/tr_5510.pdf`) art. 81: (a) long-term (MYÖ) premium
"%20'sidir … %11'i işveren hissesidir" (the consolidated text prints 21 % / 12 % as changed by Law 7566 of 4/12/2025,
in force from 2026: footnote 141); GSS premium "%12,5'idir. Bu primin %5'i sigortalı, %7,5'i ise işveren hissesidir".
Employer bases use the published2025 ceiling (GIB Teblig331 art3). The2025 extension below adds short-term
branches2.25%, unemployment2%, company payroll, and a declared full-year lower base. Treasury incentives and
special-sector exceptions remain uncomputed. The1.x employee/PIT schedule is unchanged.
-/

namespace TrGlobal
open TaxKernel TaxKernel.Global R5Common

def annualCeiling : Int := 12 * TrTax.ssCeiling / TrTax.KR

/-- 5510 provisional art. 14(a), both 2025/2026: the input confirms pre-October-2008 insurance,
ordinary old-age SGK pension continuing during private-sector art. 4(1)(a) employment,
and SGDP coverage rather than ordinary long-term insurance. Not inferred from age or pension alone.
"Yüzde 30 oranının dörtte biri sigortalı, dörtte üçü işveren hissesidir."
Held official: exchange/law/TR/tr_5510.pdf, consolidated 2026-11-13, provisional art. 14(a). -/
def sgdpEligible (c : HouseholdLine) (index : Nat) : Bool :=
  match c.adults[index]? with
  | none => false
  | some adult =>
    let facts := (TaxKernel.K.«adults».arr c.raw).toList.getD index Lean.Json.null
    adult.wages > 0 && adult.pension > 0 && adult.selfEmployment == 0 &&
      TaxKernel.K.«sgkProvisional14PrivatePensionEmployment».bool facts


/-- 2025 statutory branches, excluding Treasury subsidies and special-sector surcharges.
Law5510 arts81(a),(c),(f),82; Law4447 art49. Official text:
https://www.mevzuat.gov.tr/MevzuatMetin/1.5.5510.pdf
https://www.mevzuat.gov.tr/MevzuatMetin/1.5.4447.pdf
GIB Teblig331 art3 example1 publishes2025 monthly cap195041.40TL, including daily rounding.
Without sgkFullYear, wage is assessed contribution earnings. The flag declares360insured days;
the employer then also pays the employee15% share on any shortfall below the statutory lower base. -/
def sgkPart2025 (name statute : String) (bp : Int) (g : CanonGlobal) (gapOnly : Bool := false) (rateDenom : Int := BP) : List Charge :=
  let full := (g.raw.getObjValAs? Bool "sgkFullYear").toOption.getD false
  let amountBase := fun (w n : Int) =>
    if gapOnly then (if full then pos (312066 * n - w) else 0) else
    min (234049680 * n / 100) (if full then max (312066 * n) (pos w) else pos w)
  if g.entity == .company then
    let n := pos g.company.employees
    if n == 0 || (g.company.payroll <= 0 && !full) then [] else
    [charge .sscEmployer name g.company.payroll (fun w => amountBase w n)
      (fun b => divR .down (bp * b) rateDenom) (level := .social) (bearer := .entity) (statute := statute)]
  else (g.household.adults.zipIdx.filter fun (a, k) =>
      (a.wages > 0 || full) && !TrGlobal.sgdpEligible g.household k).map fun (a, k) =>
    charge .sscEmployer name a.wages (fun w => amountBase w 1)
      (fun b => divR .down (bp * b) rateDenom) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := statute)

/-- Declared eligible months in February..December2025 under5510art81(ı),
provisional108;7538 effective1Feb2025. January eligibility is outside this profile.
All represented workers have constant monthly earnings and the same final eligibility.
Private-sector filing/payment/debt/exclusion conditions must already be established. -/
def treasuryMonths2025 (g : CanonGlobal) : Int :=
  if g.year != 2025 || !(g.raw.getObjValAs? Bool "sgkTreasuryEligible").toOption.getD false then 0 else
    min 11 (pos ((g.raw.getObjValAs? Int "sgkTreasuryMonthsFebDec").toOption.getD 0))

def social : Family :=
  { name := "2200 SGK işveren primleri", covers := [.sscEmployer],
    run := fun _ g _ =>
      if g.year != 2025 then
        employerOn "MYÖ primi (işveren)" "5510 art. 81(a) (11 % employer, 2025 wording)" 1100 annualCeiling g
        ++ employerOn "GSS primi (işveren)" "5510 art. 81 GSS (7,5 % employer)" 750 annualCeiling g
      else
        (if treasuryMonths2025 g == 0 then
          sgkPart2025 "MYÖ primi (işveren)" "5510 art81(a): employer11% in2025, before7566effective2026; art82; GIB331art3 ceiling" 1100 g
        else
          let relief := if (g.raw.getObjValAs? Bool "sgkManufacturingSector").toOption.getD false then 500 else 400
          sgkPart2025 "MYÖ primi (işveren)" "5510art81(a)/(ı),provisional108;7538effective1Feb2025:11% employer less4points (manufacturing5) for declaredFeb-Decmonths; January ineligible; constantmonthlybase; annualwholeTRYfloor" (13200 - relief * treasuryMonths2025 g) g false (12 * BP))
        ++ sgkPart2025 "GSS primi (işveren)" "5510 art81(f): employer7.5%; art82; GIB331art3 ceiling" 750 g
        ++ sgkPart2025 "Kısa vadeli sigorta kolları (işveren)" "5510 art81(c),7524art28 effective1Sep2024: employer2.25%; art82" 225 g
        ++ sgkPart2025 "İşsizlik sigortası (işveren)" "4447art49: employer2%;5510art80/82base" 200 g
        ++ sgkPart2025 "SGK lower-base employee-share adjustment" "5510art82paragraph3;4447art49: employer pays all premiums on wage shortfall, including employee15%" 1500 g true }

def socialUnsupported (g : CanonGlobal) : List String :=
  if treasuryMonths2025 g > 0 then ["SGK employer pension: declared eligibleFeb-Decmonths only; January eligibility absent, uniformmonthly earnings/workforce. Other Treasury supports, changingbases and eligibility tests uncomputed. Treasury-financed amounts are not deductible under5510art81; corporate deductions not recalculated by this contribution profile."] else
  if g.year == 2025 then ["SGK employer: Treasury incentives, special-sector premiums and eligibility exceptions not computed; wages taken as assessed earnings unless sgkFullYear is declared; company payroll assumes equal insured earnings"] else
  if g.household.adults.any (·.wages > 0) then ["employer: unemployment insurance (Law 4447), short-term branches and the 5-point incentive not modelled"] else []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard annualCeiling == 12 * (2600550 * 15 / 2) / 100

end TrGlobal
