namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Philippines (National Internal Revenue Code of 1997 as amended by RA 10963 TRAIN; bir.gov.ph) -/

def phEight (a : Json) : Bool := flag a "simplifiedRegime" && num a "businessRevenue" ≤ 3000000

def rules25 : List Rule := [
  { key := "businessRevenue", who := .adult, name := "Income tax on business income at the graduated rates",
    statute := "NIRC s. 24 (A) (2) (a) (graduated rates on taxable income: gross less allowable deductions, s. 34)",
    taxable := fun a _ => if phEight a then 0 else pos (num a "businessRevenue" - num a "businessCosts"),
    acts := [.add "selfEmployment" .pit] },
  { key := "businessRevenue", who := .adult, name := "8 % income tax on gross sales or receipts",
    statute := "NIRC s. 24 (A) (2) (b) (optional 8 % on gross sales or receipts above PHP 250,000, in lieu of the graduated rates and the percentage tax, up to the VAT threshold of PHP 3,000,000)",
    taxable := fun a _ => if phEight a then pos (num a "businessRevenue" - 250000) else 0,
    acts := [.flat "Income tax (8 % option)" 800] },
  { key := "companyCarListPrice", who := .adult, name := "Fringe benefit tax: motor vehicle",
    statute := "NIRC s. 33 (35 % on the grossed-up monetary value); RR 3-98 s. 2.33 (C) (vehicle owned by the employer: one fifth of the acquisition cost, half for private use)",
    taxable := fun a _ => (pos (bp (num a "companyCarListPrice") 1000) * 100) / 65, acts := [.levy .pit .employer .central "Fringe benefit tax (vehicle)" 3500] },
  { key := "employerHousingValue", who := .adult, name := "Fringe benefit tax: housing",
    statute := "NIRC s. 33 (35 % on the grossed-up monetary value); RR 3-98 s. 2.33 (C) (leased residence: 50 % of the rental value)",
    taxable := fun a _ => (pos (bp (num a "employerHousingValue") 5000) * 100) / 65, acts := [.levy .pit .employer .central "Fringe benefit tax (housing)" 3500] },
  { key := "childInvestmentIncome", who := .child, name := "Final tax on the child's interest",
    statute := "NIRC s. 24 (B) (1) (20 % final tax on interest from bank deposits)",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "The child's own tax on compensation",
    statute := "NIRC s. 24 (A), s. 32 (A)",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] },
  { key := "ownCompanyShareGain", who := .adult, name := "Final tax on net capital gains from shares not traded in the stock exchange",
    statute := "NIRC Sec. 24 (C) as amended by Republic Act No. 10963 (a final tax of 15 % on the net capital gains realized during the taxable year from the sale, barter, exchange or other disposition of shares of stock in a domestic corporation, except shares sold or disposed of through the stock exchange)",
    taxable := fun a _ => pos (num a "ownCompanyShareGain"),
    acts := [.flat "Capital gains tax 15 % (shares not traded in the stock exchange)" 1500] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__
