import KzGlobal.Consumption
import KzGlobal.Corporate
import TaxKernel.WellFormed

/-!
# Kazakhstan 2026: 5111 НДС, 5121 акцизы (new Tax Code), 1200 КПН and withholding on non-residents

Source: `y2026/research/kz.json`: Налоговый кодекс Республики Казахстан of 18 July 2025 No. 214-VIII, in force
1 January 2026 (old.adilet.zan.kz; `y2026/workB/fetch/kz/tc2025.html.txt`).
* **НДС, ст. 503 п. 1**: 16 % (2025: 12 %); **п. 2**: 5 % in 2026 (10 % from 2027) for medicines and medical goods
  (2025: exempt). The household basket andcompanysupplies arecharged at these rates. Readart99(4)(2)/101: registrationthreshold10000MRP; Budget2026art7 MRP4325, threshold43250000tenge. Annualturnoverproxy doesnotrepresentregistrationdate orspecialregimequalifications.
* **Акцизы, ст. 537 п. 6** (builder 6, a reviewer kz 2): row 8 alcoholic products other than wine and beer "2 805 теңге
  /литр 100 % спирта" (2025: 2 550), row 9 wine "38 теңге /литр" (35), row 12 beer "99 теңге /литр" (90), row 14
  filter cigarettes "18 051 теңге / 1 000 штук" for 1.1-31.12.2026 (15 900). Motor fuels and other tobacco: not
  modelled (grade C, noted).
* **КПН, ст. 357 п. 2**: 20 % general (unchanged); 25 % for the activities of подп. 4 (list not read: not applied,
  noted).
* **Withholding, ст. 682 п. 1** (builder 6, a reviewer kz 4): 1) other income 20 %; 5) gains, dividends, interest,
  royalties 15 %; 6) dividends to a person owning, directly or indirectly, at least 25 % of the resident payer: 5 % up
  to 230 000 МРП (the МРП of 1 January 2026, 4 325: 994 750 000 тенге), the tax on that amount + 15 % above (applied
  to each payment's amount); 7) interest on loans and debt securities 10 % (the kernel's interest is taken as such).
  Not applied (noted): п. 2 (20 % for persons registered in low-tax states), п. 3 (5 %, art. 17 persons), п. 1 2)-4),
  8), 9) and treaty rates.
-/

namespace KzGlobal.Y2026.Consumption
open TaxKernel TaxKernel.Global KzGlobal.Consumption

-- Y2026: ст. 503 п. 1 16 %; п. 2 5 % for medicines (2026)
def vat : Vat :=
  { KzGlobal.Consumption.vat with
    standard := 1600, reduced := 500, threshold := 10000 * 4325,
    classOf := fun gd => match gd with
      | .medicines => .reduced
      | _ => KzGlobal.Consumption.vat.classOf gd }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute26 : String := "Налоговый кодекс 2025 (No. 214-VIII) ст. 503 п. 1 (16 %), п. 2 (5 % for medicines and medical goods in 2026)"

-- Y2026: ст. 537 п. 6 rows 8, 9, 12, 14 (builder 6, a reviewer kz 2)
def excise26 : Excise :=
  { rates := [
      { good := .spirits, name := "Акциз (алкогольная продукция)", perUnitNum := 2805, onPureAlcohol := true,
        statute := "Налоговый кодекс 2025 (No. 214-VIII) ст. 537 п. 6 стр. 8 (2 805 тенге/литр 100 % спирта)" },
      { good := .wine, name := "Акциз (вина)", perUnitNum := 38, statute := "Налоговый кодекс 2025 ст. 537 п. 6 стр. 9 (38 тенге/литр)" },
      { good := .beer, name := "Акциз (пивоваренная продукция)", perUnitNum := 99,
        statute := "Налоговый кодекс 2025 ст. 537 п. 6 стр. 12 (99 тенге/литр)" },
      { good := .cigarettes, name := "Акциз (сигареты)", perUnitNum := 18051, perUnitDen := 1000,
        statute := "Налоговый кодекс 2025 ст. 537 п. 6 стр. 14 (18 051 тенге/1 000 штук, 2026)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem excise26_valid : TaxKernel.Global.Excise.wf excise26 = true := by decide

def consumption : Family :=
  { name := "5111 НДС, 5121 акцизы", covers := [.vat, .excise],
    run := fun _ g _ =>
      (if g.consumption.isEmpty then [] else KzGlobal.VatFacts.basket vat g vatStatute26)
      ++ (if g.entity == .company && !g.company.sales.isEmpty then KzGlobal.VatFacts.business vat g (vatStatute26 ++ "; art99(4)(2):10000MRP; Budget2026art7 MRP4325; art101 mandatoryregistration afterexceeding threshold") else [])
      ++ excise26.charges g.consumption }

-- Y2026: ст. 682 п. 1 (builder 6, a reviewer kz 4)
def wht26 : Wht :=
  { name := "Подоходный налог у источника выплаты (нерезиденты)", rules := [
      { kind := .dividend, rateBp := 1500, statute := "Налоговый кодекс 2025 ст. 682 п. 1 пп. 5) (дивиденды 15 %)" },
      { kind := .interest, rateBp := 1000, statute := "Налоговый кодекс 2025 ст. 682 п. 1 пп. 7) (вознаграждения по кредитам (займам), долговым ценным бумагам 10 %)" },
      { kind := .royalty, rateBp := 1500, statute := "Налоговый кодекс 2025 ст. 682 п. 1 пп. 5) (роялти 15 %)" },
      { kind := .services, rateBp := 2000, statute := "Налоговый кодекс 2025 ст. 682 п. 1 пп. 1) (прочие доходы 20 %)" },
      { kind := .other, rateBp := 2000, statute := "Налоговый кодекс 2025 ст. 682 п. 1 пп. 1) (20 %)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht26_valid : TaxKernel.Global.Wht.wf wht26 = true := by decide

/-- 230 000 МРП at the МРП of 1 January 2026 (4 325). -/
def divCap26 : Int := 230000 * 4325

def divStatute26 : String := "Налоговый кодекс 2025 ст. 682 п. 1 пп. 6) (дивиденды лицу с долей не менее 25 %: 5 % до 230 000 МРП = 994 750 000 тенге, 15 % с превышения)"

def divTax26 (a : Int) : Int := wht26.round.ofTicks (500 * min (pos a) divCap26 + 1500 * pos (a - divCap26))

def whtCharge26 (p : Payment) (i : Nat) : Charge :=
  if p.kind == .dividend && decide (2500 ≤ p.stakeBp) then
    charge (if p.toCompany then .cit else .pit) wht26.name p.amount id divTax26
      (event := s!"payment {i + 1} ({p.kind.name})") (bearer := .withheld) (statute := divStatute26)
  else wht26.chargeOf p i

def corporate : Family :=
  { name := "1200 corporate income tax and withholding", covers := [.cit],
    run := fun _ g _ => if g.entity != .company then [] else
      [KzGlobal.Corporate.cit.citCharge g.company "Налоговый кодекс 2025 (No. 214-VIII) ст. 357 п. 2: 20 % (general rate, as in 2025)"]
      ++ g.company.paymentsAbroad.zipIdx.map fun (p, i) => whtCharge26 p i }

def families : List Family := [consumption]
def corpFamilies : List Family := [corporate]

def unsupported (args : List String) (g : CanonGlobal) : List String :=
  KzGlobal.VatFacts.notes vat g ++ (if g.consumption.any (fun s => s.good == .petrol || s.good == .diesel) then ["5121 акцизы on motor fuels (Tax Code 2025 ст. 537, per tonne by seller type): 2026 not modelled (grade C)"] else [])
  ++ (if g.consumption.any (·.good == .tobaccoOther) then ["5121 акцизы on other tobacco: 2026 not modelled (grade C)"] else [])
  ++ (KzGlobal.Corporate.unsupported args g).filter (fun s => !s.startsWith "art. 646")
  ++ (if g.entity == .company && !g.company.sales.isEmpty && KzGlobal.VatFacts.mode g == "" then ["5111 businessVAT: readart99/101 threshold43250000tenge and16%; annualturnoverproxy used, registrationdate, exemptturnoverqualification andspecialregimeexceptions notrepresented"] else [])
  ++ (if g.entity == .company then ["1200 КПН 25 % (ст. 357 п. 2 подп. 4 activities) not applied"] else [])
  ++ (if g.entity == .company && !g.company.paymentsAbroad.isEmpty then ["1200 withholding: Tax Code 2025 ст. 682 п. 2 (20 % for persons registered in low-tax states), п. 3 (5 %) and treaty rates not applied"] else [])

-- 116 tenge incl. 16 % VAT holds 16; medicines 105 holds 5 (2025: 112 holds 12; medicines exempt)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 116 } == 16
#guard vat.embedded { good := .medicines, amount := 105 } == 5
#guard KzGlobal.Consumption.vat.embedded { good := .clothing, amount := 112 } == 12
#guard KzGlobal.Consumption.vat.embedded { good := .medicines, amount := 105 } == 0

-- excise: 1 litre of 40 % vodka 0.4 × 2 805 (2025: 0.4 × 2 550)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard excise26.duty { good := .spirits, amount := 5000, quantity := 1000, abvBp := 4000 } == 1122
#guard KzGlobal.Consumption.excise.duty { good := .spirits, amount := 5000, quantity := 1000, abvBp := 4000 } == 1020
-- 1 litre of wine 38 (35), of beer 99 (90)
#guard excise26.duty { good := .wine, amount := 1000, quantity := 1000 } == 38
#guard KzGlobal.Consumption.excise.duty { good := .wine, amount := 1000, quantity := 1000 } == 35
#guard excise26.duty { good := .beer, amount := 500, quantity := 1000 } == 99
#guard KzGlobal.Consumption.excise.duty { good := .beer, amount := 500, quantity := 1000 } == 90
-- 1 000 filter cigarettes 18 051 (15 900)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard excise26.duty { good := .cigarettes, amount := 50000, quantity := 1000000 } == 18051
#guard KzGlobal.Consumption.excise.duty { good := .cigarettes, amount := 50000, quantity := 1000000 } == 15900

-- withholding: interest 10 % (2025 15 %); other dividends 15 % both years
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard wht26.amount { kind := .interest, amount := 1000 } == 100
#guard KzGlobal.Corporate.wht.amount { kind := .interest, amount := 1000 } == 150
#guard (whtCharge26 { kind := .dividend, amount := 1000, stakeBp := 2499 } 0).due == 150
#guard KzGlobal.Corporate.wht.amount { kind := .dividend, amount := 1000, stakeBp := 2500 } == 150
-- dividends to a 25 % holder: 5 % to 994 750 000 (both sides), 15 % above
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard divCap26 == 994750000
#guard (whtCharge26 { kind := .dividend, amount := 1000, stakeBp := 2500 } 0).due == 50
#guard (whtCharge26 { kind := .dividend, amount := 994750000, stakeBp := 2500 } 0).due == 49737500
#guard (whtCharge26 { kind := .dividend, amount := 1000000000, stakeBp := 2500 } 0).due == 50525000
#guard (whtCharge26 { kind := .royalty, amount := 1000 } 0).due == 150
#guard (whtCharge26 { kind := .services, amount := 1000 } 0).due == 200

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.threshold == 43250000
#guard vat.net { turnover := 43250000, sales := [{ good := .other, net := 43250000 }] } == 0
#guard vat.net { turnover := 100000000, sales := [{ good := .other, net := 100000000 }], inputs := [{ good := .other, net := 20000000 }] } == 12800000
end KzGlobal.Y2026.Consumption

-- B4 excise statute tests: begin (expected values: the specific rate printed in the saved official text x a round quantity, arithmetic only; not the model's output)
-- provenance: statute (law/kz_taxcode_adilet_20261211.txt: "| 500 теңге /литр 100% спирта | 8. | из 2205, 2206, 2208 | Алкогольная продукция (кроме вин, вина наливом (виноматериала), пива и пивного напитка) | 2 805 теңге /литр 100 % спирта | 9. | из 2204", quoted; 2805 теңге / литр 100 % спирта, алкогольная продукция): 1,000 l at 40 % vol = 400 l of pure alcohol x 2805 = 1,122,000
#guard (KzGlobal.Y2026.Consumption.excise26.rates[0]!).specific { good := .spirits, amount := 0, quantity := 1000000, abvBp := 4000 } == 1122000
-- provenance: statute (law/kz_taxcode_adilet_20261211.txt: "08 | Алкогольная продукция (кроме вин, вина наливом (виноматериала), пива и пивного напитка) | 2 805 теңге /литр 100 % спирта | 9. | из 2204 | Вино | 38 теңге /литр | 10. | из 2204 | Вино нали", quoted; 38 теңге / литр, вино): 1,000 litres x 38 = 38,000
#guard (KzGlobal.Y2026.Consumption.excise26.rates[1]!).specific { good := .wine, amount := 0, quantity := 1000000 } == 38000
-- B4 excise statute tests: end
