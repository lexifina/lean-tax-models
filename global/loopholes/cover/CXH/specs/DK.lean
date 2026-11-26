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
    statute := "pensionsbeskatningsloven § 19 (bidrag til arbejdsgiveradministreret ordning medregnes ikke i indkomsten); arbejdsmarkedsbidragsloven §§ 1-2 (8 %); ligningsloven §§ 9 J, 9 L (fradragsgrundlag omfatter kvalificerende pensionsbidrag)",
    taxable := fun a _ => num a "employerPensionContribution", acts := [.alias "employerPension", .levy .pit .entity .central "Arbejdsmarkedsbidrag (8 %)" 800] },
  { key := "homeLoanInterest", who := .household, name := "Renteudgifter i kapitalindkomst",
    statute := "personskatteloven § 4 (1) nr. 1; § 11 (negativ nettokapitalindkomst, 50.000 kr pr. person, ægtefælleoverførsel); kommuneskat efter native bopæl",
    taxable := fun h _ => -num h "homeLoanInterest", acts := [.add "interest" .income] },
  { key := "investmentLoanInterest", who := .household, name := "Renteudgifter i kapitalindkomst",
    statute := "personskatteloven § 4 (1) nr. 1; § 11 (netto med øvrige renter, 50.000 kr pr. person, ægtefælleoverførsel)",
    taxable := fun h _ => -num h "investmentLoanInterest", acts := [.add "interest" .income] },
  { key := "childEarnings", who := .child, name := "Barnets egen skat og AM-bidrag",
    statute := "kildeskatteloven § 1, personskatteloven § 3; arbejdsmarkedsbidragsloven § 2",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] },
  { key := "employerHousingValue", who := .adult, name := "Fri bolig",
    statute := "ligningsloven § 16 (1), (3) (fri helårsbolig: almindelig markedsværdi; stk. 9 har særregel for bestemmende indflydelse); arbejdsmarkedsbidragsloven § 2",
    taxable := fun a _ => num a "employerHousingValue", acts := [.add "wages" .income] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__
