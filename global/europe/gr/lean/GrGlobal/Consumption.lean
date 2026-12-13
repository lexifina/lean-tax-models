import GrGlobal.Pit
import TaxKernel.Global2
import TaxKernel.WellFormed

/-!
# GR 2025: Φόρος προστιθέμενης αξίας (5111) and selected excise duties (5121)

Source: ν. 5144/2024 Κύρωση Κώδικα ΦΠΑ, ΦΕΚ Α' 162/11.10.2024 (signed gazette PDF as posted by ΑΑΔΕ, Internet Archive 2025-05-18, `gr/law/kodikas_fpa_n5144_wb20250518.pdf`); sha256 in `law/SHA256SUMS`.
* άρθρο 26: "Ο συντελεστής του ΦΠΑ ορίζεται σε είκοσι τέσσερα τοις εκατό (24%) στη φορολογητέα αξία. Για τα αγαθά και τις υπηρεσίες που περιλαμβάνονται στο Παράρτημα III ... ορίζεται σε δεκατρία τοις εκατό (13%). Για τα αγαθά και τις υπηρεσίες για τα οποία υπάρχει ειδική πρόβλεψη στο Παράρτημα III ... σε έξι τοις εκατό (6%) και σε τέσσερα τοις εκατό (4%) κατά περίπτωση"
* Παράρτημα III Α: 1-32 food items ("4. Κρέατα ...", "6. Γάλα ...", "10. Λαχανικά ..."), "33. Η παράδοση νερού", "35. Η ηλεκτρική ενέργεια ... και το φυσικό αέριο ... έξι τοις εκατό (6%)", 36-37 medicines (6 %), "40. Βιβλία ..." (6 %), newspapers (6 %), "51. Μη αλκοολούχα ποτά"; Β: "2. Η μεταφορά προσώπων", "5. Η διαμονή σε ξενοδοχεία", "9. Η εκμετάλλευση καφενείων, ... εστιατορίων"
* άρθρο 44: small undertakings with supplies in the previous year "αξίας μέχρι δέκα χιλιάδες (10.000) ευρώ"

## FT review (2026-11-21, third pass): natural gas
Same ΦΕΚ Α' 162/11.10.2024 (`gr/law/kodikas_fpa_n5144_wb20250518.txt`), Παράρτημα III item **35**: "Η ηλεκτρική
ενέργεια (Δ.Κ. 2716) και το φυσικό αέριο (Δ.Κ. ΕΧ 2711). Ο συντελεστής του φόρου για τα αγαθά της παρούσας περίπτωσης
ορίζεται σε έξι τοις εκατό (6%)." The model had electricity at 6 % and gas at 24 %.


## 5121 Excise duties (alcohol, tobacco, motor and heating fuel) (gap pass, grade B)
Source: European Commission, Taxes in Europe Database (TEDB), GR excise records for the situation on 1 July 2025 (tobacco 4075, alcohol 4073, energy 4074; data supplied by the member state; REST service of the TEDB web application, read 2026-11-21, held as `gr/law/tedb_*.json`).
* TEDB GR manufactured tobacco (1.7.2025): 82.5 EUR per 1 000 cigarettes + 26.0 % of the retail selling price, at least 117.5 EUR per 1 000
* TEDB GR beer (1.7.2025): 5 EUR per hl and degree Plato
* TEDB GR still wine (1.7.2025): 0 EUR per hl of product
* TEDB GR ethyl alcohol (1.7.2025): 2450 EUR per hl of pure alcohol
* TEDB GR energy products (1.7.2025): unleaded petrol 700 EUR per 1 000 l
* TEDB GR energy products (1.7.2025): gas oil used as propellant 410 EUR per 1 000 l
-/

namespace GrGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { proRataStepBp := 100,  -- Κώδικας ΦΠΑ (ν. 5144/2024) άρθρο 36 παρ. 2: "Το δεκαδικό μέρος του ποσοστού που προκύπτει από το κλάσμα της παρ. 1 στρογγυλοποιείται στην αμέσως μεγαλύτερη ακέραια μονάδα." (OWN1, 2026-11-29)
    name := "Φόρος προστιθέμενης αξίας", standard := 2400, reduced := 1300, superReduced := 600, threshold := 10000,
    classOf := fun gd => match gd with
      | .health | .education | .financial | .insurance | .rent => .exempt
      | .food | .nonAlcoholic | .water | .transport | .hotels | .restaurants => .reduced
      | .electricity | .medicines | .books | .newspapers | .gas => .superReduced
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "Κώδικας ΦΠΑ (ν. 5144/2024, ΦΕΚ Α' 162/11.10.2024) άρθρο 26 (24 %, 13 %, 6 %), Παράρτημα III, άρθρο 44 (10.000 ευρώ)"

def excise : Excise :=
  { rates := [
      { good := .cigarettes, name := "Excise duty on cigarettes", perUnitNum := 33, perUnitDen := 400, adValoremBp := 2600, minNum := 47, minDen := 400, statute := "TEDB GR manufactured tobacco (1.7.2025): 82.5 EUR per 1 000 cigarettes + 26.0 % of the retail selling price, at least 117.5 EUR per 1 000" },
      { good := .wine, name := "Excise duty on still wine", statute := "TEDB GR still wine (1.7.2025): 0 EUR per hl of product" },
      { good := .spirits, name := "Excise duty on ethyl alcohol", perUnitNum := 49, perUnitDen := 2, onPureAlcohol := true, statute := "TEDB GR ethyl alcohol (1.7.2025): 2450 EUR per hl of pure alcohol" },
      { good := .petrol, name := "Excise duty on unleaded petrol", perUnitNum := 7, perUnitDen := 10, statute := "TEDB GR energy products (1.7.2025): unleaded petrol 700 EUR per 1 000 l" },
      { good := .diesel, name := "Excise duty on gas oil used as propellant", perUnitNum := 41, perUnitDen := 100, statute := "TEDB GR energy products (1.7.2025): gas oil used as propellant 410 EUR per 1 000 l" }] }

-- provenance: property (well-formedness of the parameter record)
theorem excise_valid : TaxKernel.Global.Excise.wf excise = true := by decide

/-- TEDB GR beer (1.7.2025): 5 EUR per hl and degree Plato (kernel 2.1 `ExciseRule`, line field "platoBp"). -/
def gxBeerRule : ExciseRule :=
  { good := .beer, name := "Excise duty on beer", perPlatoNum := 1, perPlatoDen := 20,   statute := "TEDB GR beer (1.7.2025): 5 EUR per hl and degree Plato" }

/-- Law5222/2025 arts98-99: specific plus maximum-retail components, total minimum.
Official Ministry codification (through5259/2025) read; EC TEDB1July2025 separately
records the same2025parameters. Preserve rates and combine before integer reporting.
Source: https://minfin.gov.gr/kodikopoiisi-forologikis-nomothesias/ethnikos-teloneiakos-kodikas/ -/
def cigaretteCharges2025 (g : CanonGlobal) : List Charge :=
  let lines := g.consumption.filter (fun s => s.good == .cigarettes)
  if g.year != 2025 then excise.charges lines else
  lines.map fun s =>
    let ordinary := divR .down (pos s.quantity * 825 + pos s.amount * 2600000) 10000000
    let minimum := divR .down (pos s.quantity * 1175) 10000000
    charge .excise "Excise duty on cigarettes" s.quantity id
      (fun _ => max ordinary minimum) (event := "cigarettes") (bearer := .consumer)
      (statute := "Law5222/2025arts98-99:82.50EUR/1000+26percent maximumretail,minimum117.50EUR/1000; sameparameters in EC TEDB1July2025; MinistryofFinanceofficialcodification")

/-- Law5222/2025art81(1)-(2):2450EUR/hl anhydrous ethanol; same rate in
EC TEDB1July2025. Multiply volume and ABV before final integer reporting. -/
def spiritCharges2025 (g : CanonGlobal) : List Charge :=
  let lines := g.consumption.filter (fun s => s.good == .spirits)
  if g.year != 2025 then excise.charges lines else
  lines.map fun s => charge .excise "Excise duty on ethyl alcohol" s.quantity id
    (fun q => divR .down (pos q * pos s.abvBp * 49) 20000000)
    (event := "spirits") (bearer := .consumer)
    (statute := "Law5222/2025art81(1)-(2):2450EUR/hl anhydrousethanol at20C; EC TEDB1July2025 samerate; https://minfin.gov.gr/kodikopoiisi-forologikis-nomothesias/ethnikos-teloneiakos-kodikas/")

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5111 Φόρος προστιθέμενης αξίας", covers := [.vat, .excise],
     run := fun args g prev =>
       (if g.consumption.isEmpty then [] else [vat.basketCharge g.consumption vatStatute])
       ++ (if g.entity == .company && !g.company.sales.isEmpty then [vat.businessCharge g.company vatStatute] else [])
       ++ excise.charges (g.consumption.filter (fun s => s.good != .cigarettes && s.good != .spirits)) ++ cigaretteCharges2025 g ++ spiritCharges2025 g
       ++ exciseRuleCharges [gxBeerRule] g }]

def absent : List Absent :=
  []

def notes : List String := ["GR 5111: codification ν. 5144/2024 (in force 2025)", "GR 5121 gap pass: Excise duties (alcohol, tobacco, motor and heating fuel) (B, TEDB situation on 1.7.2025)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => s.good == .health || s.good == .education || s.good == .rent || s.good == .financial || s.good == .insurance) then ["exempt supplies taken from the act's structure (EU/EEA standard exemptions), not quoted item by item"] else [])
  ++ (if !g.consumption.isEmpty then ["island rates reduced by 30 % (άρθρο 26 παρ. 4) not modelled; restaurant alcohol and coffee drinks at 24 % not separated"] else [])
  ++ (if g.entity == .company then ["άρθρο 44 threshold as codified in 2024: a 2025 amendment by ν. 5162/2024 not checked"] else [])
  ++ (if g.consumption.any (fun s => s.good == .beer) then ["5121 Excise duty on beer: charged by the line's \"platoBp\" (degree Plato x 100); a beer line without it bears no beer duty"] else [])
  ++ (if g.consumption.any (fun s => s.good == .heatingOil) then ["5121 GR heating gas oil not charged: seasonal rate (280 EUR 15 October-30 April, 410 otherwise) and the purchase is undated (grade C)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .electricity || s.good == .gas || s.good == .tobaccoOther) then ["5121 GR: excise on electricity, natural gas and tobacco other than cigarettes not modelled (gap pass)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 12400 } == 2400
#guard vat.embedded { good := .food, amount := 11300 } == 1300
#guard vat.embedded { good := .electricity, amount := 10600 } == 600
#guard vat.net { turnover := 10000, sales := [{ good := .other, net := 10000 }] } == 0
#guard vat.embedded { good := .gas, amount := 106 } == 6
#guard gxBeerRule.dutyOn { good := .beer, amount := 300, quantity := 100000 } { platoBp := 1200 } == 60
#guard excise.duty { good := .cigarettes, amount := 5000, quantity := 1000000 } == 1382
#guard excise.duty { good := .wine, amount := 800, quantity := 100000, abvBp := 1200 } == 0
#guard excise.duty { good := .spirits, amount := 2000, quantity := 100000, abvBp := 4000 } == 980
#guard excise.duty { good := .petrol, amount := 1700, quantity := 1000000 } == 700
#guard excise.duty { good := .diesel, amount := 1600, quantity := 1000000 } == 410

end GrGlobal.Consumption

-- B3 statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/fek_n5144_2024_20261211.raw.txt: "κόστος τήρησης των αποθεμάτων ασφαλείας. Άρθρο 26 Συντελεστές - Υπολογισμός του φόρου 1. Ο συντελεστής του ΦΠΑ ορίζεται σε είκοσι τέσσερα τοις εκατό (24%) στη φορολογητέα αξία. Για τα αγαθά", quoted): standard rate 24 % on a round base; a supply not listed for another rate (`.other`) of net 1,000,000 bears 240,000, and a tax-inclusive price of 1,240,000 holds 240,000
#guard GrGlobal.Consumption.vat.outputTax [{ good := .other, net := 1000000 }] == 240000
#guard GrGlobal.Consumption.vat.embedded { good := .other, amount := 1240000 } == 240000
-- B3 statute tests: end
