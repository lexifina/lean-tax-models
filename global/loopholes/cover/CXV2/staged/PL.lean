namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Poland (ustawa o podatku dochodowym od osób fizycznych 1991; ustawa o zryczałtowanym podatku dochodowym 1998; isap.sejm.gov.pl) -/

def plRate (a : Json) : Int :=
  if str a "businessActivity" == "goods" then 300 else if str a "businessActivity" == "profession" then 1700 else 850

def plRycz (a : Json) : Bool := flag a "simplifiedRegime" && num a "businessRevenue" ≤ 8500000

def rules25 : List Rule := [
  { key := "employeeShareBenefit", who := .adult, name := "Przychód z akcji w programie motywacyjnym",
    statute := "updof art. 24 ust. 11-12b (program motywacyjny: brak przychodu przy nabyciu, opodatkowanie przy zbyciu); poza programem art. 11 ust. 2a (wartość rynkowa)",
    taxable := fun a _ => let x := num a "employeeShareBenefit"; if flag a "employeeShareScheme" then 0 else x, acts := [.add "wages" .income] },
  { key := "terminationPayment", who := .adult, name := "PIT od odprawy",
    statute := "updof art. 12 ust. 1 (przychód ze stosunku pracy, w tym odprawy); odprawa nie stanowi podstawy wymiaru składek (rozporządzenie MPiPS z 18.12.1998 § 2 ust. 1 pkt 2)",
    taxable := fun a _ => num a "terminationPayment", acts := [.add "wages" .pit] },
  { key := "employerPensionContribution", who := .adult, name := "PIT od wpłaty pracodawcy do PPK",
    statute := "updof art. 12 ust. 1 (wpłata podstawowa i dodatkowa finansowana przez pracodawcę do PPK jest przychodem pracownika); ustawa o PPK art. 26",
    taxable := fun a _ => num a "employerPensionContribution", acts := [.add "wages" .pit] },
  { key := "companyCarListPrice", who := .adult, name := "Wykorzystywanie samochodu służbowego do celów prywatnych",
    statute := "updof art. 12 ust. 2a (250 zł miesięcznie dla silnika do 1600 cm3 i samochodów elektrycznych, 400 zł powyżej); podstawa składek",
    taxable := fun a _ => if num a "companyCarEngineCc" > 1600 && str a "carFuelType" != "electric" then 4800 else 3000,
    acts := [.add "wages" .income] },
  { key := "businessRevenue", who := .adult, name := "Dochód z działalności (zasady ogólne)",
    statute := "updof art. 14, 22 (przychód minus koszty uzyskania przychodu)",
    taxable := fun a _ => if plRycz a then 0 else pos (num a "businessRevenue" - num a "businessCosts"),
    acts := [.add "selfEmployment" .income] },
  { key := "businessRevenue", who := .adult, name := "Ryczałt od przychodów ewidencjonowanych",
    statute := "ustawa o zryczałtowanym podatku dochodowym art. 6 ust. 4 (przychody do 2 mln EUR), art. 12 ust. 1 (3 % handel, 8,5 % usługi, 17 % wolne zawody)",
    taxable := fun a _ => if plRycz a then bp (num a "businessRevenue") (plRate a) else 0,
    acts := [.flat "Ryczałt od przychodów ewidencjonowanych" 10000] },
  { key := "childInvestmentIncome", who := .child, name := "Podatek od odsetek dziecka",
    statute := "updof art. 3 ust. 1 (osoby fizyczne), art. 30a ust. 1 pkt 3 (19 % od odsetek)",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "PIT i składki dziecka",
    statute := "updof art. 3 ust. 1, art. 12; art. 21 ust. 1 pkt 148 (zwolnienie do 26 lat)",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] },
  { key := "employerHousingValue", who := .adult, name := "Nieodpłatne świadczenie mieszkaniowe",
    statute := "updof art. 11 ust. 2a pkt 4 (wartość rynkowa czynszu), art. 12 ust. 1; art. 21 ust. 1 pkt 19 (zwolnienie dla pracowników zamiejscowych, nie stosowane)",
    taxable := fun a _ => num a "employerHousingValue", acts := [.add "wages" .income] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := [
  { key := "buyerConnected", name := "Przychód w wysokości wartości rynkowej",
    statute := "updof art. 19 ust. 1 i 3-4 (przychodem jest cena z umowy; gdy cena bez uzasadnionej przyczyny znacznie odbiega od wartości rynkowej, przychód określa się według wartości rynkowej), art. 23o (podmioty powiązane)",
    rw := connectedRw 10000 false } ]
def disp26 : List DispRule := disp25

end __NS__
