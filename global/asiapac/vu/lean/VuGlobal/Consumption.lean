import VuGlobal.Pit
import VuGlobal.SupplyTaxConcepts
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
import VuGlobal.Sub

/-!
# Vanuatu 2025: Value Added Tax (5111); excise not modelled

Source: Value Added Tax Act [CAP 247], consolidated edition 2020 (Department of Customs and Inland Revenue,
vanuatucustoms.gov.vu; `global/registry/ap_work/law/vu_vat_cap247_consol2020.txt`, sha256 in `law/SOURCES.tsv`).
The later amending Act No. 13 of 2021 was not read; no 2025 rate change was found (a 2025 Statute Law
(Miscellaneous Provisions) Bill changes record keeping only).
* **s. 11 (1)**: "The rate of value added tax will be 15 % of – (a) except in the case of importation, the value of
  the supply".
* **s. 12 (1) (a)**: registration when supplies in the year have "exceeded four million vatu".
* **Schedule 1** exempt supplies: 1. financial services; 3. "the supply of accommodation in a residential dwelling by
  way of hire"; 6. education by an educational institution.
-/

namespace VuGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { name := "Value Added Tax", standard := 1500, threshold := 4000000,
    classOf := fun gd => match gd with
      | .financial | .rent | .education => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "VAT Act Cap 247 s. 11 (1) (15 %), s. 12 (1) (a) (VT 4 000 000), Sch. 1 items 1, 3, 6"

/-! ## Excise tax (5121; 2025 fix, builder 6, research K vu 1, grade B)
Excise Act Cap. 290 (Consolidated Edition 2015) Schedule items 80-104 (alcohol, VT per litre): beer under 10 % vol 140, beer
of 10 % or more 300, wine 300, spirits under 37 % 420, spirits of 37 % or more 1 200; Excise (Amendment) Act No. 34 of 2021
(in force 1.1.2022): cigarettes (2402.20, 2402.90) 25 VT per stick. Scans via the Internet Archive (OCR); no later amending
Act on the CIR excise page as captured 10.7.2024: grade B. Nicotine products (4 000 VT/kg), electronic cigarettes (18 000 VT
each), chicken and snacks (20 VT/kg) and fuel (rows not transcribed): listed. -/
def exciseRules : List ExciseRule :=
  [{ good := .cigarettes, name := "Excise tax (cigarettes)", perUnitNum := 25,
     statute := "Excise Act Cap. 290 Schedule as amended by Act No. 34 of 2021, 2402.20.00, 2402.90.00: 25 VT per stick" },
   { good := .beer, name := "Excise tax (beer)", perUnitNum := 140, maxAbvBp := 999,
     statute := "Excise Act Cap. 290 (Consolidated Edition 2015) Schedule, 2203.00.10 beer under 10 % vol: 140 VT per litre" },
   { good := .beer, name := "Excise tax (beer)", perUnitNum := 300, minAbvBp := 999,
     statute := "Excise Act Cap. 290 (Consolidated Edition 2015) Schedule, 2203.00.20 beer of 10 % vol or more: 300 VT per litre" },
   { good := .wine, name := "Excise tax (wine)", perUnitNum := 300,
     statute := "Excise Act Cap. 290 (Consolidated Edition 2015) Schedule, 2204: 300 VT per litre" },
   { good := .spirits, name := "Excise tax (spirits)", perUnitNum := 420, maxAbvBp := 3699,
     statute := "Excise Act Cap. 290 (Consolidated Edition 2015) Schedule, 2208 spirits under 37 % vol: 420 VT per litre" },
   { good := .spirits, name := "Excise tax (spirits)", perUnitNum := 1200, minAbvBp := 3699,
     statute := "Excise Act Cap. 290 (Consolidated Edition 2015) Schedule, 2208 spirits of 37 % vol or more: 1 200 VT per litre" },
   { good := .other, sub := VuGlobal.VuSub.«preparedCerealSnack».text, name := "Excise tax (prepared cereal snacks)",
     perKgNum := 20,
     statute := "Excise Act Cap. 290 Schedule item 72 as subdivided by Excise (Amendment) Act No. 34 of 2021 items 72A and 73A: tariff 1904.10.10/1904.20.10 snacks, 20 VT/kg" },
   { good := .other, sub := VuGlobal.VuSub.«preparedCerealOther».text, name := "Excise tax (other prepared cereal products)",
     perKgNum := 20,
     statute := "Excise Act Cap. 290 Schedule item 72 as subdivided by Excise (Amendment) Act No. 34 of 2021 items 72B and 73B: tariff 1904.10.90/1904.20.90 other, 20 VT/kg" }]

def families : List Family :=
  [{ name := "5111 VAT", covers := [.vat],
     run := fun _ g _ =>
       (if g.consumption.isEmpty then [] else [vat.basketCharge g.consumption vatStatute])
       ++ (if g.entity == .company && !g.company.sales.isEmpty then [vat.businessCharge g.company vatStatute] else []) },
   { exciseRuleFamily "Excise tax" exciseRules with run := fun _ g _ => (exciseRuleCharges exciseRules g).filter (0 < ·.due) }]

def absent : List Absent :=
  []

def notes : List String := ["VU 5111: VAT Act Cap 247 (consolidation 2020)"]

def unresolvedInsurance : List Spend → List Lean.Json → Bool
  | spend :: rest, facts :: remaining =>
    (spend.good == .insurance && (SupplyTaxConcepts.classedSpend spend facts).good == .insurance &&
      !["zero", "exempt", "outside"].contains (TaxKernel.K.«consumptionTaxTreatment».str facts)) ||
      unresolvedInsurance rest remaining
  | spends, _ => spends.any (fun spend => spend.good == .insurance)

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => s.good == .tobaccoOther || s.good == .petrol || s.good == .diesel) then ["5121 Excise tax: other tobacco and nicotine products (4 000 VT/kg), electronic cigarettes and fuel (rows not transcribed) not computed (grade C)"] else [])
  ++ (if unresolvedInsurance g.consumption (SupplyTaxConcepts.consumptionJs g) then ["insurance: whether it is a Schedule 1 financial service was not read (standard rate)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .food, amount := 11500 } == 1500
def dx (y : Nat) (s : Spend) (x : SpendX) : List Int := (exciseRules.filter (·.appliesTo y s x)).map (·.duty y s x)
-- 20 cigarettes x 25 VT = 500; 10 l of beer: 9,99 % x 140 = 1400, 10 % x 300 = 3000; 1 l of wine 300
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dx 2025 { good := .cigarettes, amount := 0, quantity := 20000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 9 1)) } == [500]
#guard dx 2025 { good := .beer, amount := 0, quantity := 10000, abvBp := 999 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 9 1)) } == [1400]
#guard dx 2025 { good := .beer, amount := 0, quantity := 10000, abvBp := 1000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 9 1)) } == [3000]
#guard dx 2025 { good := .wine, amount := 0, quantity := 1000, abvBp := 1200 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 9 1)) } == [300]
-- 1 l of spirits: 36,99 % x 420, 37 % x 1 200
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dx 2025 { good := .spirits, amount := 0, quantity := 1000, abvBp := 3699 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 9 1)) } == [420]
#guard dx 2025 { good := .spirits, amount := 0, quantity := 1000, abvBp := 3700 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 9 1)) } == [1200]
#guard dx 2026 { good := .other, amount := 0 } { massG := 1000, sub := "preparedCerealSnack" } == [20]
#guard dx 2026 { good := .other, amount := 0 } { massG := 1000, sub := "preparedCerealOther" } == [20]
#guard vat.embedded { good := .rent, amount := 11500 } == 0
#guard vat.net { turnover := 4000000, sales := [{ good := .other, net := 4000000 }] } == 0
#guard vat.net { turnover := 4000001, sales := [{ good := .other, net := 4000001 }] } == 600000

end VuGlobal.Consumption
