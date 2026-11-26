namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Austria (EStG 1988, ASVG, Sachbezugswerteverordnung; ris.bka.gv.at) -/

/-- Sachbezugswerteverordnung § 4: 2 % of the acquisition cost a month (at most 960 EUR), 1.5 % (at most 720 EUR) up to
126 g/km CO2, nil for cars without CO2 emissions. -/
def atCar (a : Json) : Int :=
  let p := num a "companyCarListPrice"
  if str a "carFuelType" == "electric" || (has a "carCo2" && num a "carCo2" == 0) then 0
  else if has a "carCo2" && num a "carCo2" ≤ 126 then 12 * min 720 (bp p 150)
  else 12 * min 960 (bp p 200)

def atRules (hbgl : Int) : List Rule := [
  { key := "farmIncome", who := .adult, name := "Einkünfte aus Land- und Forstwirtschaft",
    statute := "EStG 1988 § 21 (Einkünfte aus Land- und Forstwirtschaft), § 17 (Pauschalierung nach der LuF-PauschVO, nicht angewendet)",
    taxable := fun a _ => num a "farmIncome", acts := [.add "selfEmployment" .pit] },
  { key := "investmentLoanInterest", who := .household, name := "Schuldzinsen bei Einkünften aus Kapitalvermögen",
    statute := "EStG 1988 § 20 (2) (Aufwendungen in Zusammenhang mit Kapitaleinkünften zum Sondersteuersatz nicht abzugsfähig)",
    taxable := fun h _ => num h "investmentLoanInterest", acts := [] },
  { key := "terminationPayment", who := .adult, name := "Lohnsteuer auf freiwillige Abfertigung (6 % auf ein Viertel der laufenden Bezüge)",
    statute := "EStG 1988 § 67 (6) (6 % bis zu einem Viertel der laufenden Bezüge der letzten zwölf Monate, höchstens das Neunfache der monatlichen Höchstbeitragsgrundlage: 6.450 EUR 2025, 6.930 EUR 2026, BGBl. II Nr. 263/2025), § 67 (10) (der Rest nach dem Tarif); ASVG § 49 (3) Z 7 (beitragsfrei)",
    taxable := fun a _ => min (num a "terminationPayment") (min (num a "wages" / 4) (9 * hbgl)),
    acts := [.flat "Lohnsteuer 6 % (§ 67 (6))" 600] },
  { key := "terminationPayment", who := .adult, name := "Lohnsteuer auf den Rest der freiwilligen Abfertigung (Tarif)",
    statute := "EStG 1988 § 67 (10), § 33",
    taxable := fun a _ => pos (num a "terminationPayment" - min (num a "wages" / 4) (9 * hbgl)), acts := [.add "wages" .pit] },
  { key := "employerPensionContribution", who := .adult, name := "Beiträge des Arbeitgebers an Pensionskassen",
    statute := "EStG 1988 § 26 Z 7 lit. a (Beiträge an Pensionskassen gehören nicht zu den Einkünften); ASVG § 49 (3) Z 18",
    taxable := fun a _ => num a "employerPensionContribution", acts := [] },
  { key := "companyCarListPrice", who := .adult, name := "Sachbezug Dienstwagen",
    statute := "EStG 1988 § 15 (2); Sachbezugswerteverordnung § 4 (1)-(1a) (2 % der Anschaffungskosten monatlich, höchstens 960 EUR; 1,5 % bis 126 g/km, höchstens 720 EUR; 0 für Fahrzeuge ohne CO2-Emission); ASVG § 49",
    taxable := fun a _ => atCar a, acts := [.add "wages" .income] },
  { key := "employeeShareBenefit", who := .adult, name := "Mitarbeiterbeteiligung über dem Freibetrag",
    statute := "EStG 1988 § 3 (1) Z 15 lit. b (unentgeltliche oder verbilligte Abgabe von Beteiligungen an alle Arbeitnehmer: 3.000 EUR jährlich steuerfrei), § 15 (2) Z 1; ASVG § 49 (1), (3) Z 18 lit. c; FLAG 1967 § 41 (4) lit. c; KommStG 1993 § 5 (2) lit. c",
    taxable := fun a _ => let x := num a "employeeShareBenefit"; if flag a "employeeShareScheme" then pos (x - 3000) else x,
    acts := [.add "wages" .income] },
  { key := "childInvestmentIncome", who := .child, name := "Kapitalertragsteuer des Kindes",
    statute := "EStG 1988 § 1 (jede natürliche Person ist steuerpflichtig), § 27a (27,5 %, 25 % für Geldeinlagen)",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "Lohnsteuer und Beiträge des Kindes",
    statute := "EStG 1988 §§ 1, 25; ASVG § 49",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] } ]

def rules25 : List Rule := atRules 6450
def rules26 : List Rule := atRules 6930

def disp25 : List DispRule := [
  { key := "acquiredBy", name := "Anschaffungskosten bei unentgeltlichem Erwerb",
    statute := "EStG 1988 § 27a (4) Z 1 (Kapitalvermögen) und § 30 (1) S. 3, (3) (Grundstücke): bei unentgeltlichem Erwerb die Anschaffungskosten des Rechtsvorgängers",
    rw := basisRw false false false },
  { key := "donatedToCharity", name := "Sachzuwendung an eine begünstigte Einrichtung",
    statute := "EStG 1988 § 18 (1) Z 7 (nur Geldzuwendungen aus dem Privatvermögen absetzbar); die Schenkung ist keine Veräußerung (§ 27 (3), § 30 (1))",
    rw := charityRw2 true 0 } ]

def disp26 : List DispRule := disp25

-- statutory values checked against the printed tables
#guard atCar (Json.mkObj [("companyCarListPrice", toJson (40000 : Int)), ("carCo2", toJson (150 : Int))]) == 9600
#guard atCar (Json.mkObj [("companyCarListPrice", toJson (40000 : Int)), ("carFuelType", Json.str "electric")]) == 0

end __NS__
