namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Netherlands (Wet IB 2001, Wet LB 1964; wetten.overheid.nl) -/

/-! Own-company Box 2 component, national Netherlands. Wet IB 2001 art.4.12:
"het gezamenlijke bedrag" of regular benefits and disposal benefits; art.4.19:
"overdrachtsprijs verminderd met de verkrijgingsprijs"; art.4.47 treats a negative
annual total as a Box 2 loss. Current-year aggregation only; loss carry is not computed.
The registered dividend amount is gross before tax; deductible regular costs,
personal deductions and allocation between partners are not supplied by these keys.
Art.2.12, 2025: "€ 67.804", "€ 16.611", "24,5%" / "31%";
2026: "€ 68.843", "€ 16.866", "24,5%" / "31%". Each first-band floor reproduces
that year's printed fixed base at this whole-euro output precision.
https://wetten.overheid.nl/BWBR0011353/2025-07-01
https://wetten.overheid.nl/BWBR0011353/2026-01-01 -/
def ownCompanyBox2Total (a : Json) : Int :=
  if has a "ownCompanyStakeBp" && num a "ownCompanyStakeBp" < 500 then 0
  else pos (pos (num a "ownCompanyDividends") + num a "ownCompanyShareGain" +
    num a "ownCompanyLiquidationGain")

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
  { key := "ownCompanyDividends", who := .adult, name := "Inkomen uit aanmerkelijk belang (gezamenlijke voordelen)",
    statute := "Wet IB 2001 arts.4.6/4.12/4.19/4.47; art.2.12, 2025: gezamenlijke voordelen, 24,5% tot EUR67.804, vaste voet EUR16.611, daarna31%; actuele verliesverrekening, geen verliesoverdracht; https://wetten.overheid.nl/BWBR0011353/2025-07-01",
    taxable := fun a _ => if 0 < num a "ownCompanyDividends" then ownCompanyBox2Total a else 0,
    acts := [.scale "Inkomstenbelasting box 2 (aanmerkelijk belang)" [(0, 2450), (67804, 3100)] 10000] },
  { key := "ownCompanyShareGain", who := .adult, name := "Inkomen uit aanmerkelijk belang (gezamenlijke voordelen)",
    statute := "Wet IB 2001 arts.4.6/4.12/4.19/4.47; art.2.12, 2025: gezamenlijke voordelen, 24,5% tot EUR67.804, vaste voet EUR16.611, daarna31%; actuele verliesverrekening, geen verliesoverdracht; https://wetten.overheid.nl/BWBR0011353/2025-07-01",
    taxable := fun a _ => if 0 < num a "ownCompanyDividends" || num a "ownCompanyShareGain" == 0 then 0
      else ownCompanyBox2Total a,
    acts := [.scale "Inkomstenbelasting box 2 (aanmerkelijk belang)" [(0, 2450), (67804, 3100)] 10000] },
  { key := "ownCompanyLiquidationGain", who := .adult, name := "Inkomen uit aanmerkelijk belang (gezamenlijke voordelen)",
    statute := "Wet IB 2001 arts.4.6/4.12/4.19/4.47; art.2.12, 2025: gezamenlijke voordelen, 24,5% tot EUR67.804, vaste voet EUR16.611, daarna31%; actuele verliesverrekening, geen verliesoverdracht; https://wetten.overheid.nl/BWBR0011353/2025-07-01",
    taxable := fun a _ => if 0 < num a "ownCompanyDividends" || num a "ownCompanyShareGain" != 0 then 0
      else ownCompanyBox2Total a,
    acts := [.scale "Inkomstenbelasting box 2 (aanmerkelijk belang)" [(0, 2450), (67804, 3100)] 10000] } ]

def rules26 : List Rule := rules25.map fun r =>
  if ["ownCompanyDividends", "ownCompanyShareGain", "ownCompanyLiquidationGain"].contains r.key then
    { r with statute := "Wet IB 2001 arts.4.6/4.12/4.19/4.47; art.2.12, 2026: gezamenlijke voordelen, 24,5% tot EUR68.843, vaste voet EUR16.866, daarna31%; actuele verliesverrekening, geen verliesoverdracht; https://wetten.overheid.nl/BWBR0011353/2026-01-01",
             acts := [.scale "Inkomstenbelasting box 2 (aanmerkelijk belang)" [(0, 2450), (68843, 3100)] 10000] }
  else r

def disp25 : List DispRule := [
  { key := "donatedToCharity", name := "Gift aan een ANBI",
    statute := "Wet IB 2001 art. 6.32-6.39 (giftenaftrek boven 1 % en tot 10 % van het verzamelinkomen; een gift in natura voor de waarde in het economisch verkeer)",
    rw := charityRw2 true 2 } ]

def disp26 : List DispRule := disp25

end __NS__
