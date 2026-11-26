namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Netherlands (Wet IB 2001, Wet LB 1964; wetten.overheid.nl) -/

def rules25 : List Rule := [
  { key := "farmIncome", who := .adult, name := "Winst uit landbouwonderneming",
    statute := "Wet IB 2001 art. 3.2, 3.8 (winst uit onderneming), art. 3.12 (landbouwvrijstelling voor waardeveranderingen van landbouwgrond)",
    taxable := fun a _ => num a "farmIncome", acts := [.add "selfEmployment" .pit] },
  { key := "businessRevenue", who := .adult, name := "Winst uit onderneming",
    statute := "Wet IB 2001 art. 3.2, 3.8 (winst: opbrengsten minus kosten), art. 3.76 (zelfstandigenaftrek), art. 3.79a (mkb-winstvrijstelling)",
    taxable := fun a _ => let r := num a "businessRevenue"; pos (r - num a "businessCosts"), acts := [.add "selfEmployment" .pit] },
  { key := "terminationPayment", who := .adult, name := "Loonbelasting op ontslagvergoeding",
    statute := "Wet LB 1964 art. 10 (loon: ook een ontslagvergoeding), Wet IB 2001 art. 3.80, 3.81 (belastbaar loon in box 1)",
    taxable := fun a _ => num a "terminationPayment", acts := [.add "wages" .pit] },
  { key := "retirementLumpSum", who := .adult, name := "Bedrag ineens bij pensioeningang",
    statute := "Pensioenwet art. 69a (bedrag ineens tot 10 % bij ingang van het pensioen); Wet IB 2001 art. 3.81, 3.82 (loon uit vroegere dienstbetrekking in box 1)",
    taxable := fun a _ => num a "retirementLumpSum", acts := [.add "pension" .pit] },
  { key := "employerPensionContribution", who := .adult, name := "Werkgeverspensioenpremie",
    statute := "Wet LB 1964 art. 11 (1) c en art. 18-18g (aanspraken op pensioen binnen de grenzen zijn geen loon)",
    taxable := fun a _ => num a "employerPensionContribution", acts := [] },
  { key := "companyCarListPrice", who := .adult, name := "Bijtelling auto van de zaak",
    statute := "Wet LB 1964 art. 13bis, Wet IB 2001 art. 3.81 (22 % van de cataloguswaarde; 17 % in 2025, 18 % in 2026 voor emissievrije auto's tot 30 000 EUR)",
    taxable := fun a _ => num a "companyCarListPrice", acts := [.alias "carListPrice"] },
  { key := "employeeShareBenefit", who := .adult, name := "Loon uit werknemersaandelen en -opties",
    statute := "Wet LB 1964 art. 10 (loon), art. 10a (optierecht: belast bij uitoefening of, vanaf 2023, bij verhandelbaarheid van de aandelen)",
    taxable := fun a _ => num a "employeeShareBenefit", acts := [.add "wages" .pit] },
  { key := "homeLoanInterest", who := .household, name := "Hypotheekrenteaftrek eigen woning",
    statute := "Wet IB 2001 art. 3.119a, 3.120 (aftrekbare kosten eigen woning), art. 3.112 (eigenwoningforfait), art. 2.10 lid 2-3 (aftrekbeperking)",
    taxable := fun h _ => num h "homeLoanInterest", acts := [.alias "ownHomeMortgageInterest"] },
  { key := "childEarnings", who := .child, name := "Loonbelasting van het kind",
    statute := "Wet IB 2001 art. 2.1 (ieder natuurlijk persoon is belastingplichtig), art. 3.80",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] },
  { key := "employerHousingValue", who := .adult, name := "Huisvesting door de werkgever",
    statute := "Wet LB 1964 art. 13 (loon in natura: waarde in het economisch verkeer), art. 31a (vrije ruimte werkkostenregeling)",
    taxable := fun a _ => num a "employerHousingValue", acts := [.add "wages" .income] },
  { key := "ownCompanyDividends", who := .adult, name := "Inkomen uit aanmerkelijk belang (reguliere voordelen)",
    statute := "Wet IB 2001 art. 4.6 (aanmerkelijk belang: ten minste 5 % van het geplaatste kapitaal), art. 4.12 onderdeel a (reguliere voordelen: dividenden en uitkeringen uit een aanmerkelijk belang), art. 4.13 (tot de reguliere voordelen behoort het voordeel dat wordt getrokken uit de aandelen of winstbewijzen), art. 2.12 (box 2: 24,5 % tot EUR 67.804, 31 % daarboven; tabel 2025)",
    taxable := fun a _ => if has a "ownCompanyStakeBp" && num a "ownCompanyStakeBp" < 500 then 0
      else pos (num a "ownCompanyDividends"),
    acts := [.scale "Inkomstenbelasting box 2 (aanmerkelijk belang)" [(0, 2450), (67804, 3100)] 10000] },
  { key := "ownCompanyShareGain", who := .adult, name := "Inkomen uit aanmerkelijk belang (vervreemdingsvoordeel)",
    statute := "Wet IB 2001 art. 4.6 (aanmerkelijk belang: ten minste 5 % van het geplaatste kapitaal), art. 4.12 onderdeel b (vervreemdingsvoordelen), art. 4.16 lid 1 onderdelen a en c (het inkopen van aandelen en het betaalbaar stellen van liquidatie-uitkeringen gelden als vervreemding), art. 2.12 (box 2: 24,5 % tot EUR 67.804, 31 % daarboven; tabel 2025)",
    taxable := fun a _ => if has a "ownCompanyStakeBp" && num a "ownCompanyStakeBp" < 500 then 0
      else pos (num a "ownCompanyShareGain") + pos (num a "ownCompanyLiquidationGain"),
    acts := [.scale "Inkomstenbelasting box 2 (aanmerkelijk belang)" [(0, 2450), (67804, 3100)] 10000] },
  { key := "ownCompanyLiquidationGain", who := .adult, name := "Inkomen uit aanmerkelijk belang (liquidatie-uitkering)",
    statute := "Wet IB 2001 art. 4.6 (aanmerkelijk belang: ten minste 5 % van het geplaatste kapitaal), art. 4.12 onderdeel b (vervreemdingsvoordelen), art. 4.16 lid 1 onderdelen a en c (het inkopen van aandelen en het betaalbaar stellen van liquidatie-uitkeringen gelden als vervreemding), art. 2.12 (box 2: 24,5 % tot EUR 67.804, 31 % daarboven; tabel 2025)",
    taxable := fun a _ => if has a "ownCompanyShareGain" || (has a "ownCompanyStakeBp" && num a "ownCompanyStakeBp" < 500) then 0
      else pos (num a "ownCompanyLiquidationGain"),
    acts := [.scale "Inkomstenbelasting box 2 (aanmerkelijk belang)" [(0, 2450), (67804, 3100)] 10000] } ]

def rules26 : List Rule := rules25

def disp25 : List DispRule := [
  { key := "donatedToCharity", name := "Gift aan een ANBI",
    statute := "Wet IB 2001 art. 6.32-6.39 (giftenaftrek boven 1 % en tot 10 % van het verzamelinkomen; een gift in natura voor de waarde in het economisch verkeer)",
    rw := charityRw2 true 2 } ]

def disp26 : List DispRule := disp25

end __NS__
