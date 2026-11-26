namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Germany (gesetze-im-internet.de; EStG, SvEV) -/

def deRules (bbg : Int) : List Rule := [
  { key := "assessmentUnit", who := .household, name := "Einzelveranlagung von Ehegatten",
    statute := "EStG § 26 (1) und (2) (Ehegatten wählen zwischen Einzelveranlagung und Zusammenveranlagung), § 26a (1) (Einzelveranlagung: jedem Ehegatten sind die von ihm bezogenen Einkünfte zuzurechnen; Grundtarif, § 32a (1)); die Kinder dem ersten Ehegatten zugeordnet",
    taxable := fun h _ => if str h "assessmentUnit" == "separate" && flag h "married" then 1 else 0,
    acts := [.separate] },
  { key := "businessRevenue", who := .adult, name := "Gewinn aus Gewerbebetrieb oder selbständiger Arbeit",
    statute := "EStG § 4 (3) (Überschuss der Betriebseinnahmen über die Betriebsausgaben), §§ 15, 18; Kleinunternehmerregelung UStG § 19 betrifft nur die Umsatzsteuer",
    taxable := fun a _ => let r := num a "businessRevenue"; pos (r - num a "businessCosts"), acts := [.add "selfEmployment" .pit] },
  { key := "terminationPayment", who := .adult, name := "Einkommensteuer auf Entlassungsentschädigung (Fünftelregelung)",
    statute := "EStG §§ 19, 24 Nr. 1 a, 34 (1) (außerordentliche Einkünfte: das Fünffache der Steuer auf ein Fünftel); keine Beiträge (Abfindung für den Verlust des Arbeitsplatzes ist kein Arbeitsentgelt, SGB IV § 14)",
    taxable := fun a _ => num a "terminationPayment", acts := [.spread "wages" 5] },
  { key := "retirementLumpSum", who := .adult, name := "Einkommensteuer auf Kapitalauszahlung der betrieblichen Altersversorgung",
    statute := "EStG § 22 Nr. 5 S. 1 (Leistungen aus Pensionsfonds, Pensionskassen und Direktversicherungen aus steuerfreien Beiträgen sind voll steuerpflichtig)",
    taxable := fun a _ => num a "retirementLumpSum", acts := [.add "pension" .pit] },
  { key := "employerPensionContribution", who := .adult, name := "Arbeitgeberbeiträge zur bAV über 8 % der BBG",
    statute := "EStG § 3 Nr. 63 (steuerfrei bis 8 % der Beitragsbemessungsgrenze der Rentenversicherung)",
    taxable := fun a _ => pos (num a "employerPensionContribution" - bp bbg 800), acts := [.add "wages" .pit] },
  { key := "employerPensionContribution", who := .adult, name := "Sozialversicherung auf Arbeitgeberbeiträge zur bAV über 4 % der BBG",
    statute := "SvEV § 1 (1) S. 1 Nr. 9 (beitragsfrei bis 4 % der Beitragsbemessungsgrenze der Rentenversicherung)",
    taxable := fun a _ => pos (num a "employerPensionContribution" - bp bbg 400), acts := [.add "wages" .ssc] },
  { key := "companyCarListPrice", who := .adult, name := "Dienstwagen (geldwerter Vorteil)",
    statute := "EStG § 8 (2) S. 2-5, § 6 (1) Nr. 4 S. 2 (1 % des Listenpreises im Monat, 0,03 % je km; Elektro- und Hybridfahrzeuge ein Viertel oder die Hälfte); SvEV § 1",
    taxable := fun a _ => num a "companyCarListPrice", acts := [.alias "carListPrice"] },
  { key := "employeeShareBenefit", who := .adult, name := "Lohnsteuer und Beiträge auf Vermögensbeteiligungen",
    statute := "EStG § 19 (1), § 3 Nr. 39 (Vermögensbeteiligungen allen Beschäftigten angeboten: 2.000 EUR im Jahr steuer- und beitragsfrei, SvEV § 1 (1) Nr. 1)",
    taxable := fun a _ => let x := num a "employeeShareBenefit"; if flag a "employeeShareScheme" then pos (x - 2000) else x,
    acts := [.add "wages" .income] },
  { key := "farmIncome", who := .adult, name := "Einkommensteuer auf Einkünfte aus Land- und Forstwirtschaft",
    statute := "EStG § 13 (1), (3) (Freibetrag 900 EUR, wenn die Summe der Einkünfte 30.700 EUR nicht übersteigt); Alterssicherung der Landwirte gesondert",
    taxable := fun a _ => let x := num a "farmIncome";
      if num a "wages" + num a "selfEmployment" + num a "pension" + x ≤ 30700 then pos (x - 900) else x,
    acts := [.add "selfEmployment" .pit] },
  { key := "investmentLoanInterest", who := .household, name := "Schuldzinsen bei Einkünften aus Kapitalvermögen",
    statute := "EStG § 20 (9) S. 1 (Abzug der tatsächlichen Werbungskosten ausgeschlossen; nur der Sparer-Pauschbetrag)",
    taxable := fun h _ => num h "investmentLoanInterest", acts := [] },
  { key := "tuitionPaid", who := .household, name := "Schulgeld als Sonderausgabe",
    statute := "EStG § 10 (1) Nr. 9 (30 % des Schulgelds für ein Kind mit Kindergeld, höchstens 5.000 EUR je Kind); vom Gesamtbetrag der Einkünfte abgezogen (§ 2 (4); Kapitalerträge nach § 32d ausgenommen, § 2 (5b)); anstelle des Sonderausgaben-Pauschbetrags (§ 10c: 36 EUR, bei Zusammenveranlagung 72 EUR), soweit ihn Zuwendungen (§ 10b) nicht schon übersteigen",
    taxable := fun h _ => let n := (arr h "children").length; min (bp (num h "tuitionPaid") 3000) (5000 * n),
    acts := [.deduct],
    against := ["wages", "selfEmployment", "pension", "rentalIncome", "incomes:rent"],
    std := some (fun h _ => pos (36 * (if flag h "married" then 2 else 1) - num h "charitable")) },
  { key := "childInvestmentIncome", who := .child, name := "Kapitalertragsteuer des Kindes (eigene Veranlagung)",
    statute := "EStG §§ 1, 20, 32d (das Kind ist selbst steuerpflichtig; Sparer-Pauschbetrag 1.000 EUR, § 20 (9))",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "Lohnsteuer und Beiträge des Kindes",
    statute := "EStG §§ 1, 19 (das Kind ist selbst steuerpflichtig); SGB IV § 14",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] },
  { key := "childEarnings", who := .child, name := "Arbeitslohn an das Kind als Betriebsausgabe des Elternteils",
    statute := "EStG § 4 (4) (Arbeitsverhältnis mit Angehörigen, fremdüblich vereinbart und durchgeführt)",
    taxable := fun c _ => if flag c "childEmployedByParent" then num c "childEarnings" else 0, acts := [.sub "selfEmployment" .pit] },
  { key := "employerHousingValue", who := .adult, name := "Wohnung vom Arbeitgeber (Sachbezug)",
    statute := "EStG § 8 (2) S. 1 (ortsübliche Miete); SvEV § 2 (4) (Wohnung mit dem ortsüblichen Mietpreis)",
    taxable := fun a _ => num a "employerHousingValue", acts := [.add "wages" .income] } ]

def rules25 : List Rule := deRules 96600
def rules26 : List Rule := deRules 101400

/-- EStG § 10b (3) S. 3-4: the gift is valued at its gemeiner Wert only if its sale would not be taxable; otherwise at most
at its cost (shares and bonds, § 20 (2); land held less than ten years, § 23 (1) Nr. 1). -/
def deCharity (d : Json) : Option Json × Int :=
  let k := str d "kind"
  let taxable := k == "listedShares" || k == "unlistedShares" || k == "bonds" ||
    ((k == "realEstate" || k == "land") && has d "heldMonths" && num d "heldMonths" < 120)
  charityRw2 true (if taxable then 1 else 2) d

def disp25 : List DispRule := [
  { key := "acquiredBy", name := "Anschaffungskosten bei unentgeltlichem Erwerb",
    statute := "EStG § 23 (1) S. 3 (Anschaffung und Anschaffungskosten des Rechtsvorgängers), § 17 (2) S. 5 (bei Erbschaft, Schenkung und unter Ehegatten)",
    rw := basisRw false false false },
  { key := "donatedToCharity", name := "Sachspende an eine gemeinnützige Körperschaft",
    statute := "EStG § 10b (1) (Zuwendungen bis 20 % des Gesamtbetrags der Einkünfte), (3) S. 1-4 (Sachspende aus dem Privatvermögen: keine Veräußerung; gemeiner Wert, höchstens die Anschaffungskosten, wenn die Veräußerung steuerbar wäre)",
    rw := deCharity } ]

def disp26 : List DispRule := disp25

end __NS__
