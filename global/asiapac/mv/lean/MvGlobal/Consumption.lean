import MvGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Maldives 2025: goods and services tax (5111); import duties not modelled

Source: Goods and Services Tax Act (Law 10/2011), official Dhivehi consolidation on mvlaw.gov.mv, consolidation 1258
("with the seventh amendment", in force 4 November 2024; the next, 1323, from 31 August 2026), read 2026-11-21
(`mv/law/mv_gst_10-2011_c1258.json`; Schedule 1 is the embedded PDF `mv/law/mv_gst_sch1_2018.pdf`).
* **s. 16 (c)**: GST on goods and services outside the tourism sector at 8 % from 1 January 2023.
* **s. 15 (a)-(b)**: goods and services of licensed resorts, hotels, guesthouses, picnic and private islands, tourist
  vessels, their shops and diving schools, travel agents and domestic air carriers (to non-Maldivians): 16 % from
  1 January 2023 to 30 June 2025 (b) (5), 17 % from 1 July 2025 (b) (6). Modelled as the `hotels` class (DatedVat, two
  periods); other basket classes are not tourism-sector supplies.
* **s. 20** exempt: (a) electricity, (b) water, (c) post, (d) sewerage, (e) education, (f) health services of providers
  registered with the State, (h) medicines sold by registered pharmacies, (j) financial services prescribed by
  regulation, (k) rent of immovable property, (l) international transport, (o) price-controlled housing, (p) day care.
* **s. 22 (a)** zero rate for the basic goods of **Schedule 1** (22 items: rice, sugar, flour, milk, eggs, tea, potatoes,
  onions, fresh fruit and vegetables and others): the basket's food class is mixed and is modelled at 8 % (flagged).
* **s. 51 (a) (1)-(2)**: registration when supplies in the past or next 12 months exceed MVR 1,000,000 (threshold).
-/

namespace MvGlobal.Consumption
open TaxKernel TaxKernel.Global

def vatH1 : Vat :=
  { name := "Goods and services tax (to 30 June 2025)", standard := 800, reduced := 1600, threshold := 1000000,
    classOf := fun gd => match gd with
      | .hotels => .reduced
      | .electricity | .water | .education | .health | .medicines | .financial | .rent => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vatH1_valid : TaxKernel.Global.Vat.wf vatH1 = true := by decide

def vat : Vat :=
  { name := "Goods and services tax", standard := 800, reduced := 1700, threshold := 1000000,
    classOf := fun gd => match gd with
      | .hotels => .reduced
      | .electricity | .water | .education | .health | .medicines | .financial | .rent => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatuteH1 : String := "GST Act (Law 10/2011) s. 15 (b) (5) (tourism 16 % to 30 June 2025), s. 16 (c) (8 %), s. 20, s. 22, s. 51; consolidation 1258"
def vatStatute : String := "GST Act (Law 10/2011) s. 15 (b) (6) (tourism 17 % from 1 July 2025), s. 16 (c) (8 %), s. 20, s. 22, s. 51; consolidation 1258"

/-- Kernel 2.1 `DatedVat`: tourism-sector rate 16 % to 30 June 2025, 17 % from 1 July 2025 (s. 15 (b) (5)-(6)). Hand-made
(tools/p6/mv_gst.py): do not regenerate from bulk_cons_c.json. -/
def mvVat : DatedVat :=
  { periods := [{ vat := vatH1, statute := vatStatuteH1 }, { start := some (TaxKernel.Global.CalDay.ymd 2025 7 1), vat := vat, statute := vatStatute }] }

private def registeredPeriod (period : VatPeriod) : VatPeriod :=
  { period with
    vat := { period.vat with threshold := (-1) }
    statute := period.statute ++ "; GST Act ss. 12, 51, 52: effective registration supplied; registration threshold does not exempt registered supplies" }

private def registeredVat : DatedVat :=
  { mvVat with periods := mvVat.periods.map registeredPeriod }

private def businessVat (facts : CanonGlobal) : DatedVat :=
  let company := (facts.raw.getObjVal? TaxKernel.K.«company».name).toOption.getD Lean.Json.null
  if TaxKernel.K.«vatRegime».str company == "mvRegistered" then registeredVat else mvVat

def families : List Family :=
  [{ (mvVat.family "Goods and services tax (two periods)") with
      run := fun _ facts _ => mvVat.basketCharges facts ++ (businessVat facts).businessCharges facts }]

def absent : List Absent :=
  []

def notes : List String := ["MV 5111: GST Act (Law 10/2011), mvlaw.gov.mv consolidation 1258 (in force 2024-11-04 to 2026-08-30), read 2026-11-21"]

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => s.good == .food) then ["Schedule 1 basic goods (rice, sugar, flour, milk, eggs, tea, potatoes, onions, fresh fruit and vegetables and others) are zero-rated (GST Act s. 22 (a)): the basket's food class is modelled at 8 %"] else [])
  ++ (if g.consumption.any (fun s => s.good == .financial) then ["financial services are exempt only as prescribed by the GST Regulation (s. 20 (j)): the regulation was not read; the whole class is exempt"] else [])
  ++ (if g.consumption.any (fun s => s.good == .insurance) then ["insurance: whether it is a prescribed financial service (s. 20 (j)) was not read: taxed at 8 %"] else [])
  ++ (if g.consumption.any (fun s => s.good == .transport) then ["only international transport is exempt (s. 20 (l)); domestic transport at 8 % (domestic air carriers selling to non-Maldivians: tourism rate, s. 15 (a) (5), not applied)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .medicines || s.good == .health || s.good == .education) then ["medicines, health and education are exempt when supplied by providers registered with the State (s. 20 (e), (f), (h)): applied to the whole class"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 10800 } == 800
#guard vat.embedded { good := .hotels, amount := 11700 } == 1700
#guard vatH1.embedded { good := .hotels, amount := 11600 } == 1600
#guard vat.embedded { good := .medicines, amount := 10800 } == 0
#guard vat.embedded { good := .rent, amount := 10800 } == 0
#guard (mvVat.vatOn 2025 "2025-03-01").map (·.reduced) == some 1600
#guard (mvVat.vatOn 2025 "2025-09-01").map (·.reduced) == some 1700

-- provenance: statute (GST Act s. 51 registration threshold «1,000,000 (އެއްމިލިއަން) ރުފިޔާއަށްވުރެ އިތުރުވާ»; s. 16 general rate «%8 (އަށެއް އިންސައްތަ)»: turnover 1,000,001, sales 1,234,567 x 8 % = 98,765.36 -> 98,765 (floor); turnover 1,000,000 not above the limit -> 0)
#guard vat.net { turnover := 1000001, sales := [{ good := .clothing, net := 1234567 }] } == 98765
#guard vat.net { turnover := 1000000, sales := [{ good := .clothing, net := 1234567 }] } == 0
-- provenance: statute (GST Act s. 15 tourism rate «%17 (ސަތާރަ އިންސައްތަ)» from 1.7.2025: 1,234,567 x 17 % = 209,876.39 -> 209,876)
#guard vat.net { turnover := 1000001, sales := [{ good := .hotels, net := 1234567 }] } == 209876
-- provenance: statute (GST Act s. 16 «%8» and s. 51 «1,000,000» for the version to 30.6.2025: 1,234,567 x 8 % = 98,765.36 -> 98,765; at 1,000,000 -> 0; s. 15 «%16 (ސޯޅަ އިންސައްތަ)» to 30.6.2025: 1,234,567 x 16 % = 197,530.72 -> 197,530)
#guard vatH1.net { turnover := 1000001, sales := [{ good := .clothing, net := 1234567 }] } == 98765
#guard vatH1.net { turnover := 1000000, sales := [{ good := .clothing, net := 1234567 }] } == 0
#guard vatH1.net { turnover := 1000001, sales := [{ good := .hotels, net := 1234567 }] } == 197530

end MvGlobal.Consumption
