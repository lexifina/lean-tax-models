namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Poland (ustawa o podatku dochodowym od osób fizycznych 1991; ustawa o zryczałtowanym podatku dochodowym 1998; api.sejm.gov.pl, api.nbp.pl) -/

def plRate (a : Json) : Int :=
  if str a "businessActivity" == "goods" then 300 else if str a "businessActivity" == "profession" then 1700 else 850

def plRycz (lim : Int) (a : Json) : Bool := flag a "simplifiedRegime" && num a "businessRevenue" ≤ lim

def plCar (a : Json) : Int :=
  if str a "carFuelType" == "electric" || str a "carFuelType" == "hydrogen"
    || (has a "companyCarEngineCc" && num a "companyCarEngineCc" ≤ 1200) then 3000 else 4800

def plRules (ryczLim : Int) : List Rule := [
  { key := "employeeShareBenefit", who := .adult, name := "Przychód z akcji w programie motywacyjnym",
    statute := "updof art. 24 ust. 11-12b (program motywacyjny: brak przychodu przy nabyciu, opodatkowanie przy zbyciu); poza programem art. 11 ust. 2a (wartość rynkowa)",
    taxable := fun a _ => let x := num a "employeeShareBenefit"; if flag a "employeeShareScheme" then 0 else x, acts := [.add "wages" .income] },
  { key := "terminationPayment", who := .adult, name := "PIT od odprawy",
    statute := "updof art. 12 ust. 1 (przychód ze stosunku pracy, w tym odprawy); odprawa nie stanowi podstawy wymiaru składek (rozporządzenie MPiPS z 18.12.1998 § 2 ust. 1 pkt 3)",
    taxable := fun a _ => num a "terminationPayment", acts := [.add "wages" .pit] },
  { key := "employerPensionContribution", who := .adult, name := "PIT od wpłaty pracodawcy do PPK",
    statute := "updof art. 12 ust. 1 (wpłata podstawowa i dodatkowa finansowana przez pracodawcę do PPK jest przychodem pracownika); ustawa o PPK art. 26 ust. 5; ustawa o PPE art. 24 ust. 5; updof art. 26 ust. 1 pkt 2 (odliczenie składek faktycznie potrąconych ze środków podatnika)",
    taxable := fun a _ => num a "employerPensionContribution", acts := [.alias "plPitOnlyEmploymentBenefit"] },
  { key := "companyCarListPrice", who := .adult, name := "Wykorzystywanie samochodu służbowego do celów prywatnych",
    statute := "updof art. 12 ust. 2a (250 zł miesięcznie dla silnika o mocy do 60 kW oraz pojazdów elektrycznych i napędzanych wodorem, 400 zł dla pozostałych); podstawa składek",
    taxable := fun a _ => plCar a,
    acts := [.add "wages" .income] },
  { key := "businessRevenue", who := .adult, name := "Dochód z działalności (zasady ogólne)",
    statute := "updof art. 14, 22 (przychód minus koszty uzyskania przychodu)",
    taxable := fun a _ => if plRycz ryczLim a then 0 else pos (num a "businessRevenue" - num a "businessCosts"),
    acts := [.add "selfEmployment" .income] },
  { key := "businessRevenue", who := .adult, name := "Ryczałt od przychodów ewidencjonowanych",
    statute := "ustawa o zryczałtowanym podatku dochodowym art. 6 ust. 4 i art. 4 ust. 2 (przychody do 2 mln EUR po kursie NBP z 1 października: 8 569 200 zł w 2025, 8 517 200 zł w 2026), art. 12 ust. 1 (3 % handel, 8,5 % usługi, 17 % wolne zawody)",
    taxable := fun a _ => if plRycz ryczLim a then bp (num a "businessRevenue") (plRate a) else 0,
    acts := [.flat "Ryczałt od przychodów ewidencjonowanych" 10000] },
  { key := "childInvestmentIncome", who := .child, name := "Podatek od odsetek dziecka",
    statute := "updof art. 3 ust. 1, art. 30a ust. 1 pkt 3 i ust. 7 (19 % zryczałtowany podatek od odsetek, nie łączy się z dochodami na zasadach ogólnych)",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "PIT i składki dziecka",
    statute := "updof art. 3 ust. 1, art. 7 ust. 1 (dochody z pracy małoletniego nie podlegają doliczeniu do dochodów rodziców), art. 12; art. 21 ust. 1 pkt 148 (zwolnienie do 26 lat)",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] },
  { key := "employerHousingValue", who := .adult, name := "Nieodpłatne świadczenie mieszkaniowe",
    statute := "updof art. 11 ust. 2a pkt 3 (równowartość czynszu najmu), art. 12 ust. 1; art. 21 ust. 1 pkt 19 (zwolnienie dla pracowników zamiejscowych do 500 zł miesięcznie, nie stosowane)",
    taxable := fun a _ => num a "employerHousingValue", acts := [.add "wages" .income] },
  { key := "taxFavouredAccountIncome", who := .household, name := "Income from saving on an individual retirement account (interest)",
    statute := "ustawa o PIT art. 21 ust. 1 pkt 58a (wolne od podatku dochody z tytułu oszczędzania na indywidualnym koncie emerytalnym, uzyskane w związku z gromadzeniem i wypłatą środków przez oszczędzającego)",
    taxable := fun h _ => 0 - min (pos (num h "taxFavouredAccountIncome")) (pos (num h "interest")), acts := [.add "interest" .income] },
  { key := "taxFavouredAccountIncome", who := .household, name := "Income from saving on an individual retirement account (dividends)",
    statute := "ustawa o PIT art. 21 ust. 1 pkt 58a (wolne od podatku dochody z tytułu oszczędzania na indywidualnym koncie emerytalnym, uzyskane w związku z gromadzeniem i wypłatą środków przez oszczędzającego)",
    taxable := fun h _ => 0 - min (pos (num h "taxFavouredAccountIncome" - pos (num h "interest"))) (pos (num h "dividends")), acts := [.add "dividends" .income] } ]

/-- 2 000 000 EUR × 4,2846 PLN (tabela 191/A/NBP/2024 z 1.10.2024) = 8 569 200 PLN; × 4,2586 PLN (190/A/NBP/2025 z 1.10.2025) = 8 517 200 PLN. -/
def rules25 : List Rule := plRules 8569200
def rules26 : List Rule := plRules 8517200
def disp25 : List DispRule := [
  { key := "buyerConnected", name := "Przychód w wysokości wartości rynkowej",
    statute := "updof art. 19 ust. 1 i 3-4 (przychodem jest cena z umowy; gdy cena bez uzasadnionej przyczyny znacznie odbiega od wartości rynkowej, przychód określa się według wartości rynkowej), art. 23o (podmioty powiązane)",
    rw := connectedRw 10000 false } ]
def disp26 : List DispRule := disp25

/-! Net value of a qualifying inherited residential interest within the recipient's 110 square metre allowance. -/
def transfer25 : List TransferRule := [
  { key := "qualifyingHomeValue", name := "Inherited residential interest valuation",
    statute := "Inheritance and Gift Tax Act art. 16(1)-(2), official consolidated text Dz.U. 2026 poz. 478, https://eli.gov.pl/api/acts/DU/2026/478/text/T/D20260478L.pdf (qualified inherited dwelling net value up to 110 square metres, subject to recipient class, ownership, residence and retention conditions; group III additionally requires a qualifying care contract)",
    rw := fun _ xs => xs.map (fun j =>
      let cut := if str j "kind" == "inheritance" then
        min (pos (num j "qualifyingHomeValue")) (pos (num j "value")) else 0
      let j' := if cut == 0 then j else setI j "value" (num j "value" - cut)
      if cut > 0 && has j "assessed" && num j "assessed" >= 0 then
        setI j' "assessed" (pos (num j "assessed" - cut)) else j') } ]

def transfer26 : List TransferRule := transfer25

def dated (d : DatedModel) : DatedModel :=
  wrapTransferDated transfer25 transfer26 (wrapDated rules25 rules26 disp25 disp26 d)
def model (m : GlobalModel) : GlobalModel := wrapTransfer transfer25 (wrap rules25 disp25 m)

end __NS__
