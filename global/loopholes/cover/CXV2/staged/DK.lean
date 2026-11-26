namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Denmark (ligningsloven, personskatteloven, arbejdsmarkedsbidragsloven, pensionsbeskatningsloven; retsinformation.dk) -/

def rules25 : List Rule := [
  { key := "employeeShareBenefit", who := .adult, name := "Aktier og købeoptioner i ansættelsesforhold",
    statute := "ligningsloven § 28 (værdien er personlig indkomst); § 7 P (ordning efter aftale: beskattes først ved afståelse som aktieindkomst)",
    taxable := fun a _ => let x := num a "employeeShareBenefit"; if flag a "employeeShareScheme" then 0 else x, acts := [.add "wages" .income] },
  { key := "terminationPayment", who := .adult, name := "Skat og AM-bidrag af fratrædelsesgodtgørelse",
    statute := "ligningsloven § 7 U (fratrædelsesgodtgørelse skattefri med 8.000 kr), personskatteloven § 3; arbejdsmarkedsbidragsloven § 2",
    taxable := fun a _ => pos (num a "terminationPayment" - 8000), acts := [.add "wages" .income] },
  { key := "employerPensionContribution", who := .adult, name := "AM-bidrag af arbejdsgiverindbetalt pensionsbidrag",
    statute := "pensionsbeskatningsloven § 19 (bidrag til arbejdsgiveradministreret ordning medregnes ikke i indkomsten); arbejdsmarkedsbidragsloven § 2 (8 %)",
    taxable := fun a _ => num a "employerPensionContribution", acts := [.levy .pit .entity .central "Arbejdsmarkedsbidrag (8 %)" 800] },
  { key := "homeLoanInterest", who := .household, name := "Renteudgifter: negativ kapitalindkomst",
    statute := "personskatteloven § 4 (1) nr. 1 (renteudgifter i kapitalindkomst), § 11 (nedslag 8 % af negativ kapitalindkomst op til 50.000 kr) og kommuneskatten (gennemsnit 25 %)",
    taxable := fun h _ => min (num h "homeLoanInterest") 50000, acts := [.credit "Skatteværdi af negativ kapitalindkomst" 3300 (-1) false] },
  { key := "homeLoanInterest", who := .household, name := "Renteudgifter over 50.000 kr",
    statute := "personskatteloven § 4 (1) nr. 1 (kommuneskat, gennemsnit 25 %)",
    taxable := fun h _ => pos (num h "homeLoanInterest" - 50000), acts := [.credit "Skatteværdi af negativ kapitalindkomst" 2500 (-1) false] },
  { key := "investmentLoanInterest", who := .household, name := "Renteudgifter: negativ kapitalindkomst",
    statute := "personskatteloven § 4 (1) nr. 1, § 11 (nedslag 8 % af negativ kapitalindkomst op til 50.000 kr i alt) og kommuneskatten (gennemsnit 25 %)",
    taxable := fun h _ => min (num h "investmentLoanInterest") (pos (50000 - num h "homeLoanInterest")),
    acts := [.credit "Skatteværdi af negativ kapitalindkomst" 3300 (-1) false] },
  { key := "investmentLoanInterest", who := .household, name := "Renteudgifter over 50.000 kr",
    statute := "personskatteloven § 4 (1) nr. 1 (kommuneskat, gennemsnit 25 %)",
    taxable := fun h _ => num h "investmentLoanInterest" - min (num h "investmentLoanInterest") (pos (50000 - num h "homeLoanInterest")),
    acts := [.credit "Skatteværdi af negativ kapitalindkomst" 2500 (-1) false] },
  { key := "childEarnings", who := .child, name := "Barnets egen skat og AM-bidrag",
    statute := "kildeskatteloven § 1, personskatteloven § 3; arbejdsmarkedsbidragsloven § 2",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] },
  { key := "employerHousingValue", who := .adult, name := "Fri bolig",
    statute := "ligningsloven § 16 (1), (9) (fri helårsbolig: markedslejen); arbejdsmarkedsbidragsloven § 2",
    taxable := fun a _ => num a "employerHousingValue", acts := [.add "wages" .income] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__
