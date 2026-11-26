namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Sweden (Inkomstskattelagen 1999:1229, lag 1991:687; riksdagen.se) -/

def rules25 : List Rule := [
  { key := "employeeShareBenefit", who := .adult, name := "Förmån av personaloptioner och aktier",
    statute := "IL 10 kap. 11 §, 11 kap. 1 § (förmånen beskattas som inkomst av tjänst när optionen utnyttjas); 11 a kap. (kvalificerade personaloptioner: ingen förmånsbeskattning)",
    taxable := fun a _ => let x := num a "employeeShareBenefit"; if flag a "employeeShareScheme" then 0 else x, acts := [.add "wages" .income] },
  { key := "retirementLumpSum", who := .adult, name := "Engångsbelopp från pensionsförsäkring",
    statute := "IL 10 kap. 5 § och 11 kap. 1 § (pension, även engångsbelopp, tas upp i inkomstslaget tjänst)",
    taxable := fun a _ => num a "retirementLumpSum", acts := [.add "pension" .pit] },
  { key := "terminationPayment", who := .adult, name := "Inkomstskatt och arbetsgivaravgifter på avgångsvederlag",
    statute := "IL 10 kap. 1 §, 11 kap. 1 § (ersättningar på grund av tjänst); SAL 2 kap. 1, 10 §§",
    taxable := fun a _ => num a "terminationPayment", acts := [.add "wages" .income] },
  { key := "employerPensionContribution", who := .adult, name := "Särskild löneskatt på pensionskostnader",
    statute := "IL 11 kap. 6 § (tjänstepensionspremier är inte skattepliktiga för den anställde); lag (1991:687) om särskild löneskatt på pensionskostnader 1-2 §§ (24,26 %)",
    taxable := fun a _ => num a "employerPensionContribution", acts := [.levy .payroll .employer .central "Särskild löneskatt på pensionskostnader" 2426] },
  { key := "homeLoanInterest", who := .household, name := "Ränteutgifter i inkomstslaget kapital",
    statute := "IL 42 kap. 1 §; 67 kap. 2 och 10 §§: eligible interest reduces capital income, only the remaining deficit gives a non-refundable reduction within the tax available, in the statutory order",
    taxable := fun h _ => num h "homeLoanInterest", acts := [.alias "interestPaid"] },
  { key := "investmentLoanInterest", who := .household, name := "Ränteutgifter i inkomstslaget kapital",
    statute := "IL 42 kap. 1 §; 67 kap. 2 och 10 §§: eligible interest reduces capital income, only the remaining deficit gives a non-refundable reduction within the tax available, in the statutory order",
    taxable := fun h _ => num h "investmentLoanInterest", acts := [.alias "interestPaid"] },
  { key := "childInvestmentIncome", who := .child, name := "Kapitalinkomstskatt för barnet",
    statute := "IL 3 kap. 3 § (obegränsat skattskyldig), 42 kap. 1 §, 65 kap. 7 § (30 % på inkomst av kapital)",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "Barnets egen inkomstskatt och avgifter",
    statute := "IL 3 kap. 3 §, 11 kap. 1 §; SAL 2 kap. 1 §",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] },
  { key := "employerHousingValue", who := .adult, name := "Förmån av bostad",
    statute := "IL 61 kap. 2 § (förmåner värderas till marknadsvärdet), 11 kap. 1 §; SAL 2 kap. 10 §",
    taxable := fun a _ => num a "employerHousingValue", acts := [.add "wages" .income] },
  { key := "farmIncome", who := .adult, name := "Inkomst av näringsverksamhet (jordbruk)",
    statute := "IL 13 kap. 1 § (näringsverksamhet), 14 kap.; SAL 3 kap. (egenavgifter)",
    taxable := fun a _ => num a "farmIncome", acts := [.add "selfEmployment" .income] } ]

def rules26 : List Rule := rules25

def disp25 : List DispRule := [
  { key := "acquiredBy", name := "Omkostnadsbelopp vid arv, testamente och gåva",
    statute := "IL 44 kap. 21 § (förvärv genom arv, testamente, gåva eller bodelning: förvärvaren inträder i överlåtarens skattemässiga situation)",
    rw := basisRw false false false },
  { key := "donatedToCharity", name := "Gåva av tillgång till en godkänd gåvomottagare",
    statute := "IL 67 kap. 20-26 §§ (skattereduktion endast för gåvor i pengar); en gåva är ingen avyttring (IL 44 kap. 3 §)",
    rw := charityRw2 true 0 } ]

def disp26 : List DispRule := disp25

end __NS__
