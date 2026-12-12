import ThGlobal.Pit
import TaxKernel.Keys

/-!
# Thailand 2025: employer social security (2200)
Social Security Act B.E. 2533 s. 46-47 and the Ministerial Regulation (B): employer 5 % on wages between 1,650 and 15,000 baht
a month (cap 180,000 a year). Workmen's Compensation Fund (0.2-1 % by risk class): not modelled.
Gap-closing session: 3000 is a cited absence. The Workmen's Compensation Act B.E. 2537 (read in lexifina/thailand-law
`workmen-compensation`, official source searchlaw.ocs.go.th; texts in force to 2018-12-09, amended by Act No. 2 B.E. 2561)
s. 44 makes employers pay contributions (เงินสมทบ) to the Workmen's Compensation Fund, and s. 45 lets the Ministry of Labour
set the rate "not above 5 % of the wages paid each year" by the accident statistics of each type of business. A
compulsory payment to general government that confers an entitlement to employment-injury benefits is a social security
contribution (OECD Interpretative Guide §40-41: 2200), not a payroll tax (3000). The rate notice was not read: the WCF
stays unmodelled under 2200. No payroll tax (3000) is levied.
-/

namespace ThGlobal.Social
open TaxKernel TaxKernel.Global

/-- Social Security Act B.E.2533 s.4(1)-(3), amended ActNo4 B.E.2558.
https://searchlaw.ocs.go.th/council-of-state/#/public/doc/alJWY29wVXFRUUo0WkF2MTEwSndpQT09
The supplied category is final legal status shared by the represented workforce.
publicPermanent means civil servants or permanent central/regional/local government
employees; studentOwnInstitution means students employed by their own educational
or medical institution. Other public-sector employment is not inferred exempt.
Both2025/2026: held OCS s.4 and current SSO Act list; owners/TH/FIXES.md TH03.
Operative words: "พระราชบัญญัตินี้ไม่ใช้บังคับแก่". -/
def section4Excluded (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) &&
    ThTax.section4CategoryExcluded (match g.raw.getObjVal? TaxKernel.K.«thSsoSection4Category».name with
      | .ok value => value.getStr?.toOption.getD ""
      | .error _ => (g.household.str? "thSsoSection4Category").getD "")

/-- Social Security Act ss.33,46, both2025/2026: insured employee minimum age15;
"ให้ลูกจ้างซึ่งมีอายุไม่ต่ำกว่าสิบห้าปีบริบูรณ์". Existing insured status
after60 is retained under s.33 paragraph2. Held OCS/version/hash: owners/TH/FIXES.md TH07.
No change to rates, wage bases or other contribution schemes. -/
/- 2025 ordinary section33 contributions, twelve equal whole-baht wage months.
MR7 B.E.2538 clause1: "ไม่ต่ำกว่าเดือนละหนึ่งพันหกร้อยห้าสิบบาท"
and "ไม่เกินเดือนละหนึ่งหมื่นห้าพันบาท" (1650..15000 monthly).
Act s46: "ตั้งแต่ห้าสิบสตางค์ขึ้นไปให้นับเป็นหนึ่งบาท" (monthly half-up).
The existing 5% combines MR2545 schedules B/C and MR2546 clause1(2).
Held official URL/version/hash and conditions: owners/TH/TH09_SOURCE_REVIEW.md.
Uneven/partial employment months and special rates are not determined here. -/
def fam0 : Family :=
  { name := "2200 employer social contributions", covers := [.sscEmployer],
    run := fun _ g _ => if section4Excluded g || g.entity == .company then [] else
      ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0 && a.age >= 15).map fun (a, k) =>
        charge .sscEmployer "Social security (employer 5 %)" a.wages (fun w => 12 * max 1650 (min (w / 12) 15000))
          (fun b => 12 * divR .halfUp (500 * (b / 12)) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "Social Security Act B.E. 2533 s. 46-47; MR B.E. 2545")) }

def families : List Family := [fam0]

def absent : List Absent :=
  [{ oecd := .payroll, why := "No payroll tax (3000) in Thailand. The Workmen's Compensation Fund contribution (Workmen's Compensation Act B.E. 2537 ss. 44-45, read in lexifina/thailand-law) is a social security contribution (OECD Interpretative Guide §40-41: 2200), not a payroll tax; grade B" }]

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if section4Excluded g then
    ["Social Security Act section4(1)-(3): supplied final category excludes the represented employees from this Act. Employee and employer contributions under this Act, and the assumed employee-contribution PIT deduction, do not apply. Contributions under other schemes are not determined."]
  else []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fam0.run [] { id := "t", household := { id := "t", adults := [{ wages := 600000 }] } } []).map (·.due) == [9000]

end ThGlobal.Social
