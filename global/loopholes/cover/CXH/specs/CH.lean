namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Switzerland (DBG, SR 642.11; fedlex.admin.ch) -/

def chCap (h : Json) : Int := pos (num h "interest" + num h "dividends" + num h "rentalIncome") + 50000

def rules25 : List Rule := [
  { key := "employeeShareBenefit", who := .adult, name := "Mitarbeiterbeteiligungen",
    statute := "DBG Art. 17 (1), Art. 17b (geldwerter Vorteil aus Mitarbeiteraktien bei Erwerb, aus gesperrten Optionen bei Ausübung); AHVV Art. 7 Bst. c bis",
    taxable := fun a _ => let x := num a "employeeShareBenefit"; x, acts := [.add "wages" .income] },
  { key := "companyCarListPrice", who := .adult, name := "Privatanteil Geschäftsfahrzeug",
    statute := "DBG Art. 17 (1); Berufskostenverordnung Art. 5a (Privatanteil 0,9 % des Kaufpreises pro Monat, Arbeitsweg eingeschlossen)",
    taxable := fun a _ => bp (num a "companyCarListPrice") 1080, acts := [.add "wages" .income] },
  { key := "employerPensionContribution", who := .adult, name := "Arbeitgeberbeiträge an die berufliche Vorsorge",
    statute := "BVG Art. 81 (1); DBG Art. 17 (1), Art. 22 (Arbeitgeberbeiträge an Vorsorgeeinrichtungen sind kein steuerbares Erwerbseinkommen; Besteuerung bei Auszahlung); AHVV Art. 8 Bst. a",
    taxable := fun a _ => num a "employerPensionContribution", acts := [] },
  { key := "homeLoanInterest", who := .household, name := "Abzug privater Schuldzinsen",
    statute := "DBG Art. 33 (1) Bst. a (private Schuldzinsen im Umfang der Vermögenserträge und weiterer 50 000 CHF); Art. 21 (1) Bst. b (Eigenmietwert); vom gesamten Einkommen abgezogen (DBG Art. 25: Einkünfte abzüglich der Abzüge der Art. 26-33a)",
    taxable := fun h _ => min (num h "homeLoanInterest") (chCap h), acts := [.deduct],
    against := ["wages", "selfEmployment", "pension", "rentalIncome", "incomes:rent", "interest", "incomes:interest", "dividends", "incomes:dividend"] },
  { key := "investmentLoanInterest", who := .household, name := "Abzug privater Schuldzinsen",
    statute := "DBG Art. 33 (1) Bst. a (private Schuldzinsen im Umfang der Vermögenserträge und weiterer 50 000 CHF); vom gesamten Einkommen abgezogen (DBG Art. 25)",
    taxable := fun h _ => min (num h "investmentLoanInterest") (pos (chCap h - num h "homeLoanInterest")), acts := [.deduct],
    against := ["wages", "selfEmployment", "pension", "rentalIncome", "incomes:rent", "interest", "incomes:interest", "dividends", "incomes:dividend"] },
  { key := "childInvestmentIncome", who := .child, name := "Einkommen minderjähriger Kinder dem Inhaber der elterlichen Sorge zugerechnet",
    statute := "DBG Art. 9 (2) (das Einkommen Minderjähriger wird dem Inhaber der elterlichen Sorge zugerechnet, ausgenommen Erwerbseinkommen)",
    taxable := fun c _ => if num c "age" < 18 then num c "childInvestmentIncome" else 0, acts := [.add "interest" .pit] },
  { key := "childEarnings", who := .child, name := "Erwerbseinkommen des Kindes (selbständig besteuert)",
    statute := "DBG Art. 9 (2) (für Erwerbseinkommen werden Minderjährige selbständig besteuert); AHVG Art. 3 (2) Bst. a",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] },
  { key := "employerHousingValue", who := .adult, name := "Naturallohn Unterkunft",
    statute := "DBG Art. 16 (2), Art. 17 (1) (Naturalleistungen zum Marktwert); AHVV Art. 11",
    taxable := fun a _ => num a "employerHousingValue", acts := [.add "wages" .income] } ]

def rules26 : List Rule := rules25

def disp25 : List DispRule := [
  { key := "donatedToCharity", name := "Zuwendung an eine steuerbefreite Institution",
    statute := "DBG Art. 33a (Geld und übrige Vermögenswerte bis 20 % des Reineinkommens), Art. 16 (3) (private Kapitalgewinne steuerfrei)",
    rw := charityRw2 true 2 } ]

def disp26 : List DispRule := disp25

end __NS__
