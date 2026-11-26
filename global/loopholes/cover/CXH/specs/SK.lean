namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Slovakia (zákon č. 595/2003 Z. z. o dani z príjmov; slov-lex.sk) -/

def skInc (h : Json) : Int :=
  let a := (arr h "adults").getD 0 Json.null
  num a "wages" + num a "selfEmployment" + num h "rentalIncome" + num h "interest" + num h "dividends" + num h "capitalGains"

def skRules (limit : Int) : List Rule := [
  { key := "terminationPayment", who := .adult, name := "Daň a poistné z odstupného",
    statute := "ZDP § 5 ods. 1 písm. a) a ods. 2 (príjmy zo závislej činnosti vrátane odstupného); zákon 461/2003 Z. z. § 138 ods. 1 (vymeriavací základ pre poistné)",
    taxable := fun a _ => num a "terminationPayment", acts := [.add "wages" .income] },
  { key := "companyCarListPrice", who := .adult, name := "Použitie služobného vozidla na súkromné účely",
    statute := "ZDP § 5 ods. 3 písm. a) (1 % vstupnej ceny vozidla mesačne, 0,5 % pre bezemisné vozidlá v odpisovej skupine 0); zákon 461/2003 Z. z. § 138 (vymeriavací základ)",
    taxable := fun a _ => bp (num a "companyCarListPrice") (if str a "carFuelType" == "electric" then 600 else 1200),
    acts := [.add "wages" .income] },
  { key := "businessRevenue", who := .adult, name := "Príjmy z podnikania (paušálne alebo skutočné výdavky)",
    statute := "ZDP § 6 ods. 10 (paušálne výdavky 60 % z príjmov, najviac 20 000 EUR ročne), § 6 ods. 1-2",
    taxable := fun a _ =>
      let r := num a "businessRevenue"
      if flag a "simplifiedRegime" then r - min (bp r 6000) 20000 else pos (r - num a "businessCosts"),
    acts := [.add "selfEmployment" .income] },
  { key := "homeLoanInterest", who := .household, name := "Daňový bonus na zaplatené úroky",
    statute := "ZDP § 33a ods. 1 a 3 (50 % zaplatených úrokov, najviac 1 200 EUR ročne, pre daňovníka do 35 rokov s príjmom do 1,6-násobku priemernej mzdy: 27 456 EUR v 2025, 29 261 EUR v 2026)",
    taxable := fun h _ => let a := (arr h "adults").getD 0 Json.null;
      if num a "age" ≤ 35 && skInc h ≤ limit then num h "homeLoanInterest" else 0,
    acts := [.credit "Daňový bonus na zaplatené úroky" 5000 1200 true] },
  { key := "childInvestmentIncome", who := .child, name := "Daň z úrokov dieťaťa",
    statute := "ZDP § 2, § 43 ods. 1 písm. b) (zrážková daň 19 % z úrokov)",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "Daň a poistné dieťaťa",
    statute := "ZDP § 2, § 5",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] } ]

/-- 1,6 × priemerná mesačná mzda × 12: 1,6 × 1 430 × 12 = 27 456 EUR (pre 2025), 1,6 × 1 524 × 12 = 29 261 EUR (pre 2026). -/
def rules25 : List Rule := skRules 27456
def rules26 : List Rule := skRules 29261
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__
