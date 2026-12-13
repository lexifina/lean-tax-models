import PkTax.Basic
import PkGlobal.Y2026.Super
import TaxKernel.Keys
import TaxKernel.WellFormed

/-! # Pakistan: tax year 2027 (1 July 2026 - 30 June 2027), the year holding most of the second half of 2026

The 2025 model is tax year 2026 (July 2025 - June 2026, the year holding most of 2025); the 2026 model is tax year
2027. Finance Act, 2026 substitutes the salaried table of the Income Tax Ordinance 2001, First Schedule Part I Division I
(pakistan-law ordinances/2001/income-tax-ordinance/schedule-8.md at HEAD, fn. 2477; research pk.json pit): 0 % to
600 000; 1 %; 11 % above 1 200 000; "Rs. 116,000 + 20%" above 2 200 000; 316 000 + 25 % above 3 200 000; 541 000 + 29 %
above 4 100 000; 976 000 + 32 % above 5 600 000; 1 424 000 + 35 % above 7 000 000. The general table (clause (1)) remains carried from the 2025 model. The 2026 FBR consolidation confirms the pension
table is unchanged: "Where the amount of pension received does not exceed rupees ten million: 0% of the amount"
and "Where the amount of pension received exceeds rupees ten million: 5% of the amount exceeding rupees ten million". ITO s. 12(2A)(i) says "the individual
who has attained the age of seventy years shall not be charged to tax on pension income"; s. 12(2A)(ii) sends a person
who "continues to work for former employer or its associate" to ordinary Division I rates. The model applies the age
relief but lacks a continued-employment input and assumes the former-employer pension table. FBR, Income Tax Ordinance
amended through 30.06.2026, tax year 2027, s. 12(2A), First Schedule Part I Division I,
https://download1.fbr.gov.pk/Docs/2026724177725705IncomeTaxOrdinanace2001.pdf, SHA-256
1b611d31c667107a65d3d47a97e163df2ee8ba403952930f527db11d40b32c8b. ITO s. 4AB was read in the official FBR
consolidation amended through 30 June 2026: the general rule is “at the rate of ten percent of the income tax imposed
under Division I of Part I of the First Schedule where the taxable income exceeds rupees ten million”; the proviso for
an individual deriving Salary now says “no surcharge shall be payable.” FBR PDF SHA-256
1b611d31c667107a65d3d47a97e163df2ee8ba403952930f527db11d40b32c8b. Section 4C uses the current Division IIB table below. s.7B/151 and DivisionIIIA were read in both official annual versions: bank20%, declared NationalSavings/individualGovernmentSecurity15%, gross5million ceiling unchanged. s.5, credits and EOBI remain carried from tax year2026 and flagged. Builder 3. -/

namespace PkGlobal.Y2026.Pit
open TaxKernel PkTax

def salaried26 : Schedule :=
  Schedule.ofList [(0, 0), (600000, 100), (1200000, 1100), (2200000, 2000), (3200000, 2500), (4100000, 2900),
    (5600000, 3200), (7000000, 3500)]

-- provenance: property (well-formedness of the parameter record)
theorem salaried26_valid : TaxKernel.Schedule.wf salaried26 = true := by decide
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cum salaried26 1200000 = 6000 ∧ cum salaried26 2200000 = 116000 ∧ cum salaried26 3200000 = 316000 ∧
  cum salaried26 4100000 = 541000 ∧ cum salaried26 5600000 = 976000 ∧ cum salaried26 7000000 = 1424000
/- Year boundary: tax year 2026 (the 2025 model) 346 000 at 3.2 m and 616 000 + 35 % x 2.9 m = 1 631 000 at 7.0 m. -/
#guard cum salaried 3200000 = 346000 ∧ cum salaried 7000000 = 1631000
#guard cum salaried26 2200000 = cum salaried 2200000

/- ITO s. 4C(1)-(2), tax year 2027: "income of every person" includes
 "profit on debt, dividend, capital gains, brokerage and commission", taxable income
 excluding brought-forward depreciation/business losses, imputable income and the
 specified Schedule income. Per-adult s4CIncome declares this complete statutory sum;
 without it the salary/business/property/debt/dividend/capital-gain proxy is retained.
 Division IIB sector conditions are per-adult input facts: fertilizerIncome means sale
 of fertilizer; fifthSchedulePartIWithinRule4 means the full Part I/rule 4 condition.
 The rule 4 limit and missing income components are not reconstructed. FBR official
 consolidation 30.06.2026, s. 4C and Division IIB (PDF p. 533), tax year 2027,
 https://download1.fbr.gov.pk/Docs/2026724177725705IncomeTaxOrdinanace2001.pdf,
 SHA-256 1b611d31c667107a65d3d47a97e163df2ee8ba403952930f527db11d40b32c8b. -/
def superTax26 (specialSector : Bool) (income : Int) : Int :=
  divR .halfUp (PkGlobal.Y2026.Super.rateFor specialSector income * pos income) BP

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard superTax26 false 500000000 = 0 ∧ superTax26 false 500000001 = 40000000
#guard superTax26 true 150000000 = 0 ∧ superTax26 true 150000001 = 15000000
/- The 2025 key remains on tax year 2026, Division IIB's preceding table. -/
#guard superTax 500000000 = 37500000 ∧ superTax 500000001 = 50000000

def person26 (minWage : Option Int) (p : PersonIn)
    (specialSector : Bool := false) (statutoryIncome : Option Int := none) : PersonOut :=
  -- ITO7B/151: only declared supported source classes establish a debt-tax computation.
  let pod := if profitOnDebtSupported p.podCategory then p.pod else 0
  let podInTI := if pod > s7BLimit then pod else 0
  -- ITO s.56(1): "except income under the head salary"; s.56(2): no property-loss carry-forward.
  -- Both TY2026/TY2027 FBR texts; signed negative rent declares an eligible net current loss.
  -- Explicit netPropertyIncome includes allowable s.15A expenses; no second repairs allowance.
  let propNet := p.netPropertyIncome.getD (if p.rent < 0 then p.rent else p.rent - repairsAllowance p.rent)
  let prop := pos propNet
  -- ITO s.56(1): salary excluded; proviso: business loss cannot reduce property income.
  -- ITO s.56(3): "loss under ... Income from Business shall be set off last".
  -- ITO s.8(1)(c): separate final-tax amounts are not reduced by "any loss".
  let otherSources := pos podInTI + pos p.taxableGiftReceipts
  let propertyLoss := pos (-propNet)
  let propertyLossAgainstBusiness := min (pos p.business) propertyLoss
  let propertyLossAgainstOther := min otherSources (propertyLoss - propertyLossAgainstBusiness)
  let propertyLossSetoff := propertyLossAgainstBusiness + propertyLossAgainstOther
  let businessAfterPropertyLoss := pos p.business - propertyLossAgainstBusiness
  let otherAfterPropertyLoss := otherSources - propertyLossAgainstOther
  -- s.58: speculation loss requires speculation income; no ordinary-source setoff.
  let businessLossSetoff := if p.speculationBusinessLoss then 0 else min (pos (-p.business)) otherAfterPropertyLoss
  let otherSourcesAfterLosses := otherAfterPropertyLoss - businessLossSetoff
  -- ITO s.12(2A)(ii): continued employment pension is taxed at ordinary Division I rates.
  -- ITO s.12(2A)(i), ss.9-11/4C(2)(ii): exempt former pensions at age70
  -- are excluded from taxable-income tests; s.12(2A)(ii) continued pensions remain chargeable.
  let taxablePension := if p.age >= 70 && !p.continuesFormerEmployer then 0 else p.pension
  let ordinaryPension := if p.continuesFormerEmployer then taxablePension else 0
  -- ITO s.39(1)(la): "property received without consideration or received as gift".
  -- FBR TY2026/TY2027 consolidations; ss.39(3),85(5) conditions declared per adult.
  let tiRest := pos (p.salary + businessAfterPropertyLoss + prop + otherSourcesAfterLosses + ordinaryPension - p.zakat)
  let ti := tiRest + (taxablePension - ordinaryPension)
  -- ITO ss.9-11/37A(4): declared nonexempt gains enter taxable-income tests,
  -- while their separate Division VII charge is not added to the ordinary tax base.
  let taxableForTests := pos (p.salary + businessAfterPropertyLoss + prop + otherSourcesAfterLosses + ordinaryPension + pos p.taxableGains - p.zakat) + (taxablePension - ordinaryPension)
  -- Division I (2): salary income "exceeds seventy-five per cent of his taxable income".
  let salariedT := 4 * (p.salary + taxablePension) > 3 * taxableForTests && taxableForTests > 0
  let main := (if salariedT then salaried26 else general).tax r219 tiRest
  let pen := pensionTax p.age (taxablePension - ordinaryPension)
  let divI := main + pen
  let derivesSalary := p.salary + taxablePension > 0
  -- ITO ss.9-11, 4AB/37A(4): nonexempt gains remain in the threshold;
  -- Finance Act 2026 retains "no surcharge shall be payable" for Salary.
  let surchargeTI := taxableForTests
  let sur := if surchargeTI > surchargeThreshold && !derivesSalary then divR .halfUp (surchargeRate false * divI) BP else 0
  let cDon := avgRateCredit divI ti (min p.donation (divR .down (donationCap * ti) BP))
  -- ITO s.63(1): eligible approved-fund contribution and income under Salary or Business.
  -- ITO s.63(2): A/B require complete assessed-tax and taxable-income amounts.
  -- The new former-pension path supports a declared pension-only profile.
  let pensionOnlyVps := p.pensionFundEligible && taxablePension > 0 &&
    p.salary == 0 && p.business == 0 && propNet == 0 && pod == 0 &&
    p.div == 0 && p.gains == 0 && p.taxableGains == 0 && p.taxableGiftReceipts == 0 && p.zakat == 0
  let cVps := if p.salary + pos p.business + ordinaryPension > 0 || pensionOnlyVps then avgRateCredit divI ti (min p.vps (divR .down (pensionFundCap * ti) BP)) else 0
  let cred := min divI (cDon + cVps)
  let s7B := if pod > s7BLimit then 0 else divR .halfUp (profitOnDebtRateFor p.podCategory * pos pod) BP
  let s5 := divR .halfUp (dividendRate * pos p.div) BP
  -- ITO s. 4C(2)(i): "profit on debt, dividend, capital gains, brokerage and commission".
  -- FBR consolidations 31.07.2025 (TY2026) and 30.06.2026 (TY2027), URLs/hashes in FIXES.md.
  let stInc := ti + pos pod - podInTI + pos p.div + pos p.gains
  let eobi := match minWage with
    | some w => if p.salary > 0 && p.age < 60 then 12 * divR .halfUp (eobiRate * w) BP else 0
    | none => 0
  { ti, salariedTable := salariedT, divI, credits := cred, surcharge := sur, superTax := superTax26 specialSector (statutoryIncome.getD stInc), s7B, s5, eobi, propertyLossSetoff, businessLossSetoff }

def compute26 (c : HouseholdLine) : Out :=
  let n := c.adults.length
  let share (x : Int) (i : Nat) : Int := if n = 1 then x else if i = 0 then half1 x else half2 x
  let minWage := c.int? "pkMinWageMonthly"
  let zak := (c.int? "zakat").getD 0
  let ps := (c.adults.zip (List.range n)).map fun (a, i) =>
    ({ age := a.age, salary := a.wages, pension := a.pension, business := a.selfEmployment,
       rent := (attributedRentalIncome? c i).getD (share c.rentalIncome i), pod := share c.interest i + childAttributedInterest c i, div := share c.dividends i,
       podCategory := profitOnDebtCategoryFor c i,
       zakat := if i = 0 then zak else 0, donation := if i = 0 then c.charitable else 0,
       vps := if i = 0 then c.pensionContributions else 0,
       gains := share c.capitalGains i,
       taxableGains := taxableGainsFor c i (share c.capitalGains i),
       taxableGiftReceipts := taxableGiftReceiptsFor c i,
       netPropertyIncome := netPropertyIncomeFor c i,
       speculationBusinessLoss := speculationBusinessLossFor c i,
       continuesFormerEmployer := continuesFormerEmployerFor c i,
       pensionFundEligible := pensionFundEligibleFor c i } : PersonIn)
  -- ITO s. 4C(2)/Division IIB: declarations belong to each individual, not the household.
  let rawHH := (c.raw.getObjVal? TaxKernel.K.«household».name).toOption.getD c.raw
  let rawAdults := ((rawHH.getObjVal? TaxKernel.K.«adults».name).bind Lean.Json.getArr?).toOption.getD #[]
  let rs := (ps.zip (List.range n)).map fun (p, i) =>
    let a := (rawAdults[i]?).getD Lean.Json.null
    let special := (a.getObjValAs? Bool "fertilizerIncome").toOption.getD false ||
      (a.getObjValAs? Bool "fifthSchedulePartIWithinRule4").toOption.getD false
    person26 minWage p special (a.getObjValAs? Int "s4CIncome").toOption
  let s (f : PersonOut → Int) := sumInts (rs.map f)
  Out.make c "PK" "PKR" (s fun r => r.divI - r.credits)
    (surtaxes := [("surcharge4AB", s (·.surcharge)), ("superTax4C", s (·.superTax)),
                  ("profitOnDebt7B", s (·.s7B)), ("dividend5", s (·.s5))])
    (employeeSocial := s (·.eobi))
    -- ITO s.39(1)(la),(3): disclose the actual declared gift amount consumed by PIT.
    (detail := [Out.d "businessLossSetoff56" (s (·.businessLossSetoff)),
                 Out.d "propertyLossSetoff56" (s (·.propertyLossSetoff)),
                 Out.d "taxableGiftReceipts39" (sumInts (ps.map (·.taxableGiftReceipts))),
      Out.d "taxableIncome" (s (·.ti)), Out.d "taxBeforeCredits" (s (·.divI)),
      Out.d "credits61_63" (s (·.credits)),
      Out.dStr "table" (String.intercalate "," (rs.map fun r => if r.salariedTable then "salaried(Div I (2))" else "general(Div I (1))"))])
    (unsupported := profitOnDebtNotes c ++ rentalOwnershipNotes c ++ (if ps.any (fun p => p.business < 0 || p.rent < 0 || p.netPropertyIncome.getD 0 < 0) then ["ITO ss.56(1),(3),57,58: negative selfEmployment declares a current ordinary Business loss unless adult.pkSpeculationBusinessLoss declares speculation. Current property loss first offsets positive business and then ordinary Other Sources; ordinary business loss offsets remaining ordinary Other Sources last. Salary and property income are protected from business-loss setoff; separate final-tax bases are not reduced. Capital-head adjustments, speculation-only income offsets, business-loss carry-forward and automatic expense/classification verification are not computed."] else []) ++ (if ps.any (·.taxableGiftReceipts > 0) then ["ITO ss.39(1)(la),(3),85(5): adult.pkTaxableGiftReceipts is that adult's actual nonexempt received-gift amount, with receipt/valuation/relationship/payment and exemption conditions declared. It enters ordinary income, the Salary 75% test, section 4AB and section 4C. Loans, deposits, promised gifts, other-head income and automatically inferred relationship/payment eligibility are not computed. An adult tax-only declaration does not establish an additional cash transfer. Completed transfer records supply cash resources through the global contract; overlap reconciliation between declarations and records is not computed."] else []) ++ (if c.capitalGains ≠ 0 then ["aggregate capitalGains is included in section 4C income and declares nonexempt gains for the section 4AB threshold; adult pkTaxableCapitalGains overrides the allocated nonexempt amount, including zero for exempt gains. Asset exemption eligibility is not calculated. Separate sections 37/37A tax needs asset, acquisition and disposal facts (global listedShares disposals are handled separately)"] else []) ++
      (if minWage.isNone && c.adults.any (·.wages > 0) then ["EOBI employee contribution (EOBI Act s. 9B: 1 % of the notified minimum wage) needs pkMinWageMonthly; employeeSocial 0"] else []) ++
      -- ITO7B/151/DivisionIIIA: profitOnDebtNotes above states the actual declared source and unsupported scope.
      (if c.pensionContributions > 0 then ["ITO ss.2(19A),63,149(1A): adult.pkPensionFundEligible declares an eligible Pakistani holding valid NTN/CNIC/NICOP, qualifying approved-fund contributions, combined scheme cap compliance and no excluded balance transfer. The new former-pension credit also requires a complete pension-only profile, with no other separately assessed income or allowances; missing or false declaration leaves it unclaimed. Mixed former-pension profiles are not computed under the new credit path because complete section 63 A/B amounts are not available. Existing wage/business/continued-employment qualification is declared through pensionContributions; eligibility and documents are not independently verified."] else []) ++
      (if c.adults.any (·.pension > 0) then ["ITO s. 12(2A)(ii): adult.pkContinuesFormerEmployer declares that the supplied pension is from an employer or associate for whom the adult continues to work; true uses ordinary Division I rates. The default false treats it as a former-employer pension. Mixed pension employment statuses and independent eligibility verification are not computed. Statutory pension year2027, FBR ITO30June2026 section12(2A); held official source SHA2561b611d31c667107a65d3d47a97e163df2ee8ba403952930f527db11d40b32c8b"] else []) ++
      ["2026 (tax year 2027): salaried table, s. 4AB and s. 4C Division IIB rates were read (Finance Act 2026); Division I (1) general table read for tax year 2027 in the official consolidation; s.7B/151/DivisionIIIA readbothannualversions; s.5 and EOBI carried forward from tax year2026 and not re-read", "Section 4C(2): per-adult s4CIncome supplies the complete statutory income; otherwise salary/business/property/debt/dividend/capital-gain proxy is used, without brokerage/commission, imputable or Schedule income, or brought-forward adjustments. Per-adult fertilizerIncome and fifthSchedulePartIWithinRule4 declare the full sector conditions; rule 4 eligibility is not calculated", "provincial social security and workers' funds are employer-side; Workers' Welfare/Participation Funds not modelled"])

def k26 : Country :=
  { PkTax.country with
    name := "Pakistan (tax year 2027: July 2026 - June 2027)", year := "2027 (2026-27)", compute := compute26
    computeWith := fun _ c => compute26 c }

def evidence : String :=
  "Finance Act 2026: ITO 2001 s. 4AB for tax year 2027: general surcharge is ten percent where taxable income exceeds rupees ten million, but for an individual deriving income chargeable under Salary 'no surcharge shall be payable'; s. 12(2)(f) includes 'any pension or annuity' in Salary. FBR Income Tax Ordinance amended to 30.06.2026, s. 4AB p. 34 and s. 12 p. 48, https://download1.fbr.gov.pk/Docs/2026724177725705IncomeTaxOrdinanace2001.pdf, SHA-256 1b611d31c667107a65d3d47a97e163df2ee8ba403952930f527db11d40b32c8b (A); salaried table as substituted by Finance Act 2026; general table read for tax year 2027 in the official FBR consolidation; ITO ss.56(1),(3),58 and8(1)(c) loss rules read in both annual versions: Salary/property/final-tax exclusions, property before ordinary Business loss, and declared speculation restriction; pension schedule and age-70 rule cross-checked against the current FBR consolidation, s. 4C Division IIB current Finance Act 2026 table: ordinary person income exceeding Rs. 500 million, 8% of the income; fertilizer-sale/qualifying Fifth Schedule Part I income exceeding Rs. 150 million, 10%; per-adult statutory-income and sector declarations with disclosed proxy limitations; s.7B/151/DivisionIIIA readbothyears: declared bank20%/NationalSavings or individualgovernmentsecurity15%, gross5million ceiling; s.5 and EOBI carried from tax year2026 and not re-read (B)"

/- Salary 3 600 000: tax year 2027 316 000 + 25 % x 400 000 = 416 000 (tax year 2026: 346 000 + 30 % x 400 000 = 466 000). -/
def h1 : HouseholdLine := { id := "p", adults := [{ age := 40, wages := 3600000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] h1).incomeTax = 416000 ∧ (PkTax.country.computeWith [] h1).incomeTax = 466000
/- Salary 1 000 000: 4 000 in both years. -/
def h0 : HouseholdLine := { id := "p", adults := [{ age := 40, wages := 1000000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] h0).incomeTax = 4000 ∧ (PkTax.country.computeWith [] h0).incomeTax = 4000
/- ITO s. 12(2A)(i), tax year 2027: age 69 uses the table; age 70 is not charged on pension income. -/
def pension69 : PersonIn := { age := 69, salary := 0, pension := 11000000, business := 0, rent := 0, pod := 0, div := 0, zakat := 0, donation := 0, vps := 0 }
def pension70 : PersonIn := { pension69 with age := 70 }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (person26 none pension69).divI = 50000 ∧ (person26 none pension70).divI = 0

end PkGlobal.Y2026.Pit

-- B3 band statute tests: begin (expected values: marginal-band arithmetic on the band starts and rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/ito2001_fbr_upto20260630_20261211.txt: "but does not amount exceeding Rs. exceed Rs. 4,100,000/- 3,200,000/- 6. Where taxable income exceeds Rs. 541,000 + 29% of the Rs. 4,100,000/- but does not amount exceeding Rs. exceed Rs. 5,600,000/- 4,100,000/- 7. Where taxable income exceeds Rs. 976,000 + 32% of the Rs. 5,600,000/- but does not amount exceeding Rs. exceed Rs. 7,000,000/- 5,600,000/- 8. Where taxable income exceeds Rs.", quoted; bands as printed: from 0: 0 %; from 600,000: 1 %; from 1,200,000: 11 %; from 2,200,000: 20 %; from 3,200,000: 25 %; from 4,100,000: 29 %; from 5,600,000: 32 %; from 7,000,000: 35 %): exact ticks (rate x amount) at each band start - 1, the start, + 1 and 10 % above the top start
#guard PkGlobal.Y2026.Pit.salaried26.ticks 599999 == 0
#guard PkGlobal.Y2026.Pit.salaried26.ticks 600000 == 0
#guard PkGlobal.Y2026.Pit.salaried26.ticks 600001 == 100
#guard PkGlobal.Y2026.Pit.salaried26.ticks 1199999 == 59999900
#guard PkGlobal.Y2026.Pit.salaried26.ticks 1200000 == 60000000
#guard PkGlobal.Y2026.Pit.salaried26.ticks 1200001 == 60001100
#guard PkGlobal.Y2026.Pit.salaried26.ticks 2199999 == 1159998900
#guard PkGlobal.Y2026.Pit.salaried26.ticks 2200000 == 1160000000
#guard PkGlobal.Y2026.Pit.salaried26.ticks 2200001 == 1160002000
#guard PkGlobal.Y2026.Pit.salaried26.ticks 3199999 == 3159998000
#guard PkGlobal.Y2026.Pit.salaried26.ticks 3200000 == 3160000000
#guard PkGlobal.Y2026.Pit.salaried26.ticks 3200001 == 3160002500
#guard PkGlobal.Y2026.Pit.salaried26.ticks 4099999 == 5409997500
#guard PkGlobal.Y2026.Pit.salaried26.ticks 4100000 == 5410000000
#guard PkGlobal.Y2026.Pit.salaried26.ticks 4100001 == 5410002900
#guard PkGlobal.Y2026.Pit.salaried26.ticks 5599999 == 9759997100
#guard PkGlobal.Y2026.Pit.salaried26.ticks 5600000 == 9760000000
#guard PkGlobal.Y2026.Pit.salaried26.ticks 5600001 == 9760003200
#guard PkGlobal.Y2026.Pit.salaried26.ticks 6999999 == 14239996800
#guard PkGlobal.Y2026.Pit.salaried26.ticks 7000000 == 14240000000
#guard PkGlobal.Y2026.Pit.salaried26.ticks 7000001 == 14240003500
#guard PkGlobal.Y2026.Pit.salaried26.ticks 7700000 == 16690000000
-- B3 band statute tests: end
