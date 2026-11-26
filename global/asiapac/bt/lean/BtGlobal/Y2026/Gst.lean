import BtGlobal.Pit
import TaxKernel.Global2

/-!
# Bhutan 2026: goods and services tax (5111, new from 1 January 2026)

the GST Act of Bhutan 2020 as amended by the GST
(Amendment) Act 2025 (DRC consolidation)
applies from 1 January 2026 and the sales tax under the STCE Act ceases (Schedule X para 2 (2); DRC National Revenue
Report FY2025-26: GST implemented on 1 January 2026).
* Schedule I para 1 (amended by s. 67 of the 2025 Act): "the applicable GST rate on taxable supplies and taxable imports
  of goods and services shall be 5%".
* Schedule IV A exempt supplies: para 2 residential rent, para 5 financial services (except a specific fee), para 10
  education services, para 11 health services. Schedule IV C (BTC lines): rice, sunflower/rape/mustard oil, salt,
  wheelchairs, sanitary towels; the GST (Amendment) Act 2026 added further food items from 18.5.2026 (research): the
  basket's food class is mixed and is taxed at 5 % (flagged).
* Schedule II: registration threshold Nu 5,000,000 a year.
-/

namespace BtGlobal.Y2026.Gst
open TaxKernel TaxKernel.Global

def gst : Vat :=
  { name := "Goods and services tax", standard := 500, threshold := 5000000,
    classOf := fun gd => match gd with
      | .rent | .financial | .education | .health => .exempt
      | _ => .standard }

def gstStatute : String :=
  "GST Act of Bhutan 2020 as amended by the GST (Amendment) Act 2025, from 1.1.2026: Schedule I para 1 (5 %), Schedule II (threshold Nu 5,000,000), s57 equality; annualturnover registration proxy, Schedule IV A paras 2, 5, 10, 11 (residential rent, financial services, education, health exempt)"

def btGst : DatedVat := { periods := [{ start := "2026-01-01", vat := gst, statute := gstStatute }] }

/-- Read GST Act s57(1),(3): registration at turnover equalto5000000.
The annualturnover proxy does not represent sixmonth/futureturnover registration or registration dates. -/
def registeredInput (g : CanonGlobal) : CanonGlobal :=
  if g.entity == .company && g.company.turnover == 5000000 then
    { g with company := { g.company with turnover := 5000001 } } else g

def families : List Family :=
  [{ btGst.family "Goods and services tax (from 1.1.2026)" with
      run := fun a g p => (btGst.family "Goods and services tax (from 1.1.2026)").run a (registeredInput g) p }]


def notes26 (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => s.good == .food) then
    ["5111 GST: rice, edible oils and salt (Schedule IV C) and the food items exempted from 18.5.2026 (GST (Amendment) Act 2026) are exempt; the basket's food class is mixed and is taxed at 5 % (flagged)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .insurance) then
    ["5111 GST: insurance taxed at 5 %; life insurance premiums are financial services (Schedule IV A para 5, exempt): not separated"] else [])

#guard gst.embedded { good := .clothing, amount := 10500 } == 500
#guard gst.embedded { good := .food, amount := 10500 } == 500
#guard gst.embedded { good := .education, amount := 10500 } == 0
#guard gst.embedded { good := .rent, amount := 10500 } == 0

end BtGlobal.Y2026.Gst
