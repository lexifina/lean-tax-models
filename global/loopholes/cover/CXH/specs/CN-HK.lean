namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Hong Kong SAR (Inland Revenue Ordinance, Cap. 112; elegislation.gov.hk) -/

def hkRules (newbornAge : Int) : List Rule := [
  { key := "employerHousingValue", who := .adult, name := "Rental value of a place of residence provided by the employer",
    statute := "IRO s. 9 (1) (b), (2) (rental value: 10 % of the income from the employment for a house or flat)",
    taxable := fun a _ => bp (num a "wages") 1000, acts := [.add "wages" .pit] },
  { key := "homeLoanInterest", who := .household, name := "Home loan interest deduction",
    statute := "IRO s. 26E (interest on a loan to acquire the dwelling used as the place of residence, up to HK$100,000 a year; HK$120,000 from 2024/25 for a taxpayer residing with a child born on or after 25 October 2023)",
    taxable := fun h _ => min (num h "homeLoanInterest")
      (if (arr h "children").any (fun c => num c "age" ≤ newbornAge) then 120000 else 100000), acts := [.deduct] },
  { key := "employerPensionContribution", who := .adult, name := "Employer MPF contributions",
    statute := "IRO s. 9 (1) (a) (iv) (employer discharges its primary contribution liability to a recognised retirement scheme; s. 8 (2) (cc) concerns withdrawal benefits)",
    taxable := fun a _ => num a "employerPensionContribution", acts := [] },
  { key := "employeeShareBenefit", who := .adult, name := "Gain on the exercise of a share option",
    statute := "IRO s. 9 (1) (d) (gains from the exercise of a right to acquire shares obtained as an employee are income from employment)",
    taxable := fun a _ => num a "employeeShareBenefit", acts := [.add "wages" .pit] },
  { key := "childEarnings", who := .child, name := "The child's own salaries tax",
    statute := "IRO s. 8 (1)",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] } ]

def rules25 : List Rule := hkRules 2
def rules26 : List Rule := hkRules 3
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__
