namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Czechia (zákon č. 586/1992 Sb., o daních z příjmů; zakonyprolidi.cz) -/

def czPct (a : Json) : Int :=
  if str a "businessActivity" == "profession" then 4000 else 6000

def czCar (a : Json) : Int :=
  let p := num a "companyCarListPrice"
  let fuel := str a "carFuelType"
  let zero := fuel == "electric" || fuel == "hydrogen" || (has a "carCo2" && num a "carCo2" == 0)
  let rate := if zero then 25 else if has a "carCo2" && num a "carCo2" ≤ 50 then 50 else 100
  max 12000 (bp p (rate * 12))

def rules25 : List Rule := [
  { key := "employeeShareBenefit", who := .adult, name := "Nepeněžní příjem z podílu zaměstnance",
    statute := "ZDP § 6 odst. 3 (rozdíl mezi cenou obvyklou a cenou zaplacenou je příjmem ze závislé činnosti), § 6 odst. 1",
    taxable := fun a _ => let x := num a "employeeShareBenefit"; x, acts := [.add "wages" .income] },
  { key := "terminationPayment", who := .adult, name := "Daň z odstupného",
    statute := "ZDP § 6 odst. 1 (příjmy ze závislé činnosti, včetně odstupného); odstupné není vyměřovacím základem pojistného (zákon 589/1992 Sb. § 5 odst. 2)",
    taxable := fun a _ => num a "terminationPayment", acts := [.add "wages" .pit] },
  { key := "employerPensionContribution", who := .adult, name := "Příspěvek zaměstnavatele na penzijní spoření nad 50 000 Kč",
    statute := "ZDP § 6 odst. 9 písm. m) (osvobozeno do 50 000 Kč ročně úhrnem s pojištěním)",
    taxable := fun a _ => pos (num a "employerPensionContribution" - 50000), acts := [.add "wages" .income] },
  { key := "companyCarListPrice", who := .adult, name := "Bezplatné užívání služebního vozidla",
    statute := "ZDP § 6 odst. 6 (1 % vstupní ceny měsíčně; 0,5 % u nízkoemisních do 50 g/km; 0,25 % u bezemisních; nejméně 1 000 Kč za měsíc; § 21b odst. 6-7)",
    taxable := fun a _ => czCar a, acts := [.add "wages" .income] },
  { key := "businessRevenue", who := .adult, name := "Příjmy ze samostatné činnosti (výdaje paušálem nebo skutečné)",
    statute := "ZDP § 7 odst. 7 (výdaje 60 % z příjmů do 1 200 000 Kč, 40 % u svobodných povolání do 800 000 Kč), § 7 odst. 1",
    taxable := fun a _ =>
      let r := num a "businessRevenue"
      if flag a "simplifiedRegime" then r - min (bp r (czPct a)) (bp 2000000 (czPct a))
      else pos (r - num a "businessCosts"),
    acts := [.add "selfEmployment" .income] },
  { key := "homeLoanInterest", who := .household, name := "Odpočet úroků z úvěru na bydlení",
    statute := "ZDP § 15 odst. 3 a 4 (úroky z úvěru na financování bytových potřeb, nejvýše 150 000 Kč za domácnost); od základu daně ze součtu dílčích základů (§ 15 odst. 1; nájem § 9 s výdaji 30 %, § 9 odst. 4; ne příjmy se samostatným základem daně, § 36)",
    taxable := fun h _ => min (num h "homeLoanInterest") 150000, acts := [.alias "czMortgageInterest"] },
  { key := "childInvestmentIncome", who := .child, name := "Daň z úroků dítěte",
    statute := "ZDP § 2 (poplatníci), § 36 odst. 2 (srážková daň 15 % z úroků)",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "Daň a pojistné dítěte",
    statute := "ZDP § 2, § 6",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] },
  { key := "employerHousingValue", who := .adult, name := "Bezplatné ubytování od zaměstnavatele",
    statute := "ZDP § 6 odst. 3 (nepeněžní příjem v obvyklé ceně); § 6 odst. 9 písm. i) (osvobození do 3 500 Kč měsíčně jen v místě pracoviště mimo bydliště, nepoužito)",
    taxable := fun a _ => num a "employerHousingValue", acts := [.add "wages" .income] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := [
  { key := "buyerConnected", name := "Úprava základu daně u spojených osob",
    statute := "ZDP § 23 odst. 7 (ceny mezi spojenými osobami se upraví na cenu obvyklou)",
    rw := connectedRw 0 false } ]
def disp26 : List DispRule := disp25

end __NS__
