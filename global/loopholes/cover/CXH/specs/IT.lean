namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Italy (TUIR, DPR 917/1986; D.Lgs. 252/2005; L. 190/2014; L. 207/2024; L. 199/2025; normattiva.it) -/

def itInc (a : Json) : Int := num a "wages" + num a "selfEmployment" + num a "pension"

/-- art. 15 c. 3-bis TUIR: detrazioni del 19 % in full up to 120.000 EUR of income, falling to nil at 240.000 EUR
(art. 15 c. 3-quater exempts mortgage interest under c. 1 lett. b) from this phase-out). -/
def itShare (inc x : Int) : Int := if inc ≤ 120000 then x else x * pos (240000 - inc) / 120000

/-- art. 16-ter c. 1-3 TUIR (L. 207/2024 art. 1 c. 10): ceiling on deductible expenses above 75.000 EUR. -/
def itOneriCeil (inc : Int) (nKids : Nat) : Int :=
  if inc ≤ 75000 then -1 else
  let base := if inc ≤ 100000 then 14000 else 8000
  let coeff := if nKids == 0 then 50 else if nKids == 1 then 70 else if nKids == 2 then 85 else 100
  base * coeff / 100

def itCoeff (a : Json) : Int :=
  if str a "businessActivity" == "goods" then 4000 else if str a "businessActivity" == "profession" then 7800 else 6700

def itForf (a : Json) : Bool := flag a "simplifiedRegime" && num a "businessRevenue" ≤ 85000

def itRules (y26 : Bool) : List Rule :=
  let penCap : Int := if y26 then 5300 else 5164
  let penCite := if y26
    then "TUIR art. 10 c. 1 lett. e-bis) e art. 51 c. 2 lett. h); D.Lgs. 252/2005 art. 8 c. 4 (deducibili fino a 5.300 EUR dal 2026, L. 199/2025)"
    else "TUIR art. 10 c. 1 lett. e-bis) e art. 51 c. 2 lett. h); D.Lgs. 252/2005 art. 8 c. 4 (deducibili fino a 5.164,57 EUR)"
  let homeCite := if y26
    then "TUIR art. 15 c. 1 lett. b), c. 3-quater (19 % degli interessi fino a 4.000 EUR senza decalage c. 3-bis); art. 16-ter c. 5-bis (riduzione di 440 EUR oltre 200.000 EUR di reddito dal 2026)"
    else "TUIR art. 15 c. 1 lett. b), c. 3-quater (19 % degli interessi fino a 4.000 EUR, escluso dal decalage di cui al c. 3-bis)"
  let tuitCite := if y26
    then "TUIR art. 15 c. 1 lett. e-bis) (19 % delle spese per la frequenza scolastica fino a 1.000 EUR per alunno, L. 207/2024 art. 1 c. 13), c. 3-bis; art. 16-ter c. 1-3, 5-bis"
    else "TUIR art. 15 c. 1 lett. e-bis) (19 % delle spese per la frequenza scolastica fino a 1.000 EUR per alunno, L. 207/2024 art. 1 c. 13), c. 3-bis; art. 16-ter c. 1-3"
  [
  { key := "employeeShareBenefit", who := .adult, name := "Azioni assegnate ai dipendenti",
    statute := "TUIR art. 51 c. 1 e c. 2 lett. g) (azioni offerte alla generalità dei dipendenti esenti fino a 2.065,83 EUR; altrimenti reddito di lavoro dipendente)",
    taxable := fun a _ => let x := num a "employeeShareBenefit"; if flag a "employeeShareScheme" then pos (x - 2065) else x, acts := [.add "wages" .income] },
  { key := "investmentLoanInterest", who := .household, name := "Interessi passivi su finanziamenti per investimenti",
    statute := "TUIR art. 45 c. 1 (il reddito di capitale è costituito dagli interessi e proventi senza alcuna deduzione)",
    taxable := fun h _ => num h "investmentLoanInterest", acts := [] },
  { key := "retirementLumpSum", who := .adult, name := "Prestazione in capitale della previdenza complementare",
    statute := "D.Lgs. 252/2005 art. 11 c. 6 (ritenuta a titolo d'imposta del 15 %, ridotta di 0,30 punti per ogni anno oltre il quindicesimo di partecipazione, fino al 9 %)",
    taxable := fun a _ => bp (num a "retirementLumpSum") (max 900 (1500 - 30 * pos (num a "serviceYears" - 15))),
    acts := [.flat "Ritenuta sulla prestazione in capitale" 10000] },
  { key := "employerPensionContribution", who := .adult, name := "IRPEF: contributi alla previdenza complementare oltre il limite deducibile",
    statute := penCite,
    taxable := fun a _ => pos (num a "employerPensionContribution" - penCap), acts := [.add "wages" .pit] },
  { key := "employerPensionContribution", who := .adult, name := "Contributo di solidarietà INPS (previdenza complementare)",
    statute := "D.Lgs. 252/2005 art. 16 c. 1; D.L. 103/1991 art. 9-bis conv. L. 166/1991 (contributo di solidarietà del 10 % a carico del datore di lavoro sulle contribuzioni alla previdenza complementare)",
    taxable := fun a _ => pos (num a "employerPensionContribution"),
    acts := [.levy .sscEmployer .employer .social "Contributo di solidarietà INPS" 1000] },
  { key := "businessRevenue", who := .adult, name := "Reddito d'impresa o di lavoro autonomo (regime ordinario)",
    statute := "TUIR artt. 54, 56, 66 (ricavi o compensi meno spese)",
    taxable := fun a _ => if itForf a then 0 else pos (num a "businessRevenue" - num a "businessCosts"),
    acts := [.add "selfEmployment" .income] },
  { key := "businessRevenue", who := .adult, name := "Imposta sostitutiva del regime forfetario",
    statute := "L. 190/2014 art. 1 c. 54 (ricavi fino a 85.000 EUR), c. 64 (reddito: ricavi per il coefficiente di redditività, allegato 4: commercio 40 %, professioni 78 %, altre attività 67 %; imposta sostitutiva 15 %)",
    taxable := fun a _ => if itForf a then bp (num a "businessRevenue") (itCoeff a) else 0,
    acts := [.flat "Imposta sostitutiva (regime forfetario)" 1500, .add "selfEmployment" .ssc] },
  { key := "homeLoanInterest", who := .household, name := "Detrazione interessi passivi sul mutuo per l'abitazione principale",
    statute := homeCite,
    taxable := fun h _ =>
      let inc := itInc ((arr h "adults").getD 0 Json.null)
      let c0 := bp (min (pos (num h "homeLoanInterest")) 4000) 1900
      if y26 && inc > 200000 then pos (c0 - 440) else c0,
    acts := [.credit "Detrazione interessi mutuo abitazione principale" 10000 (-1) false] },
  { key := "tuitionPaid", who := .household, name := "Detrazione spese di istruzione",
    statute := tuitCite,
    taxable := fun h _ =>
      let inc := itInc ((arr h "adults").getD 0 Json.null)
      let nKids := (arr h "children").length
      let b0 := min (pos (num h "tuitionPaid")) (1000 * max 1 nKids)
      let b1 := capAt (itOneriCeil inc nKids) b0
      let c0 := bp (itShare inc b1) 1900
      let cutUsed := if has h "homeLoanInterest" then min 440 (bp (min (pos (num h "homeLoanInterest")) 4000) 1900) else 0
      if y26 && inc > 200000 then pos (c0 - (440 - cutUsed)) else c0,
    acts := [.credit "Detrazione spese di istruzione" 10000 (-1) false] },
  { key := "childInvestmentIncome", who := .child, name := "Redditi del figlio minore imputati ai genitori (usufrutto legale)",
    statute := "TUIR art. 4 c. 1 lett. c) (i redditi dei figli minori soggetti all'usufrutto legale sono imputati per metà a ciascun genitore)",
    taxable := fun c _ => if num c "age" < 18 then num c "childInvestmentIncome" else 0, acts := [.add "interest" .pit] },
  { key := "childEarnings", who := .child, name := "Reddito di lavoro del figlio (tassazione propria)",
    statute := "TUIR art. 4 c. 1 lett. c) (esclusi i redditi di lavoro del minore); Cod. Civ. art. 324; TUIR art. 49",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] },
  { key := "employerHousingValue", who := .adult, name := "Fabbricato concesso in uso al dipendente",
    statute := "TUIR art. 51 c. 4 lett. c) (rendita catastale o canone di locazione, meno quanto trattenuto); art. 51 c. 1",
    taxable := fun a _ => num a "employerHousingValue", acts := [.add "wages" .income] } ]

def rules25 : List Rule := itRules false
def rules26 : List Rule := itRules true

def disp25 : List DispRule := [
  { key := "acquiredBy", name := "Costo dei beni acquisiti per successione o donazione",
    statute := "TUIR art. 68 c. 1 e c. 6 (successione: valore definito o dichiarato ai fini dell'imposta di successione; donazione: costo del donante)",
    rw := basisRw false true false },
  { key := "donatedToCharity", name := "Erogazione liberale in natura a un ente del Terzo settore",
    statute := "D.Lgs. 117/2017 art. 83 (detrazione 30 % fino a 30.000 EUR o deduzione nel limite del 10 % del reddito); DM 28 novembre 2019 (valore normale); la donazione non è una cessione a titolo oneroso (TUIR art. 67)",
    rw := charityRw true true } ]

def disp26 : List DispRule := disp25

end __NS__
