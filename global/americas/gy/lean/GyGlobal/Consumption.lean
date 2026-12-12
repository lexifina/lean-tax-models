import GyGlobal.Pit
import TaxKernel.Global2
import TaxKernel.WellFormed

/-!
# Guyana 2025: Value-Added Tax (5111); excise grade C

Sources: Value-Added Tax Act Cap. 81:05 (Laws of Guyana L.R.O. 1/2012, mola.gov.gy PDF, an archived copy 2022-07-27;
`gy/law/vat_cap81_05.pdf`); VAT (Amendment) Acts 3 of 2017, 2 of 2018 and 2019 (parliament.gov.gy, OCR); Fiscal
Enactments (Amendment) Acts 2022, No. 2 of 2022 and 2 of 2024 (the 1.x builder's copies).
Standard rate, both 2025 and 2026: VAT Act Cap. 81:05 s. 9 (1), VAT Regulations reg. 2 (Reg. 8/2016):
"The tax imposed under section 9(1) of the Act shall be at a rate of fourteen percent (14%)."
Official GRA consolidations, revised 29 January 2025 and 27 March 2026, printed p. 139, fetched 26 November 2026:
https://www.gra.gov.gy/wp-content/uploads/2025/04/VAT-Act-Regul.-Trans.-Reg.-revised-January-29-2025-1.pdf
SHA256 9dbd20785d74f29e12d07ccb4f1855434e375acaacab9db2dfb686d89e1fed89;
https://www.gra.gov.gy/wp-content/uploads/2026/03/VAT-Act-Regul.-Trans.-Reg.-revised-March-27-2026.pdf
SHA256 aabcb953befd7f518af46fc89ae1a5251cc47a9328de60e3aa329cf6e118f2bc.
The consumer basket represents ordinary taxable supplies; the detailed goods classifications below retain
partial schedule coverage. Source copies and conditions: global/owners/GY/REFEREE_NOTES.md.
* **Schedule I (zero rated, L.R.O. 1/2012)**: (o) "a supply of water services" by Guyana Water Incorporated; (p) "a
  supply of electricity" by an authorised person; (q) basic foods (wheat flour, raw white or brown rice ...); (dd)
  "a supply of medical services"; (ee) "a supply of education services and educational materials" (printed books,
  newspapers ...). Act 2 of 2018 restructured ss. 17-18 and the Schedules; Act 2 of 2024 adds zero-rated items.
* **Schedule II (exempt)**: financial services, residential rental and passenger transport read as exempt (flagged:
  the 2018 restructuring of Schedule II was not consolidated).

Pass 6: general sales tax (5112) cited not levied: the Value-Added Tax Act Cap. 81:05 (L.R.O. 1/2012, `gy/law/
vat_cap81_05.txt`) provides for refunds net of "any unpaid amounts under the repealed Consumption Tax Act" (c. 80:02):
the consumption tax, the general tax on goods before VAT, was repealed when VAT began (Act 10 of 2005). Grade A.
-/

namespace GyGlobal.Consumption
open TaxKernel TaxKernel.Global AmerCommon GyGlobal

def vat : Vat :=
  { name := "Value-Added Tax", standard := 1400,
    classOf := fun gd => match gd with
      | .food | .water | .electricity | .health | .education | .books | .newspapers => .zero
      | .financial | .insurance | .rent | .transport => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "VAT Act Cap. 81:05 s. 9 (1); VAT Regulations reg. 2 (Reg. 8/2016), fourteen percent (14%) in the GRA 2025 and 2026 consolidations; goods classes: Sched. I (zero), Sched. II (exempt), with detailed coverage limits noted"

def vatF : Family := vatFamily "Value-Added Tax" vat vatStatute .vat .central

def families : List Family := [vatF]

def absent : List Absent :=
  [{ oecd := .salesTax, why := "the general Consumption Tax Act (Cap. 80:02) was repealed when the VAT Act Cap. 81:05 (Act 10 of 2005) took effect; the VAT Act refers to 'the repealed Consumption Tax Act'" }]

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (true) "VAT: standard rate verified in the GRA 2025 and 2026 consolidated Regulations, reg. 2; detailed goods classifications retain the partial schedule coverage noted in Consumption.lean"
  ++ when (g.consumption.any fun s => s.good == .food) "Food VAT is not determined: the food subtype is missing and the current calculation treats food as zero-rated."
  ++ when (g.consumption.any fun s => s.good == .cigarettes || s.good == .tobaccoOther || s.good == .beer || s.good == .wine || s.good == .spirits || s.good == .petrol || s.good == .diesel) "excise tax not modelled (Excise Tax Act and orders not reached)"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 1140 } == 140
#guard vat.embedded { good := .electricity, amount := 1140 } == 0

/-- Guyana ExciseTaxAct82:03 ss3,4(2); ExciseTaxRegulations reg2 andSchedulepp3-4 (GRArevision10March2025): importedbeer135GYD/L,wine150GYD/L,beveragespirits220GYD/L,cigarettes2500GYD/1000sticks. Explicitordinarytaxableimports; certifiedquantity includesretailcontainerminimum. Fuelnotincludedpendingcurrentrelieforders. https://www.gra.gov.gy/wp-content/uploads/2025/03/Excise-Tax-Regulations-revised-March-10-2025.pdf -/
def declaredExciseDuty2025 (g : CanonGlobal) (s : Spend) (x : SpendX) : Option Int :=
  if g.year != 2025 || !x.imported || x.sub != "gyDeclaredImportBase" ||
     s.amount < 0 || s.quantity <= 0 then none else
  let rate : Int := match s.good with
    | .beer => 1350
    | .wine => 1500
    | .spirits => 2200
    | .cigarettes => 25
    | _ => 0
  if rate == 0 then none else some (divR .down (s.quantity * rate) 10000)

def declaredExcisePresent2025 (g : CanonGlobal) : Bool :=
  (consumptionX g).any (fun (s,x) => (declaredExciseDuty2025 g s x).isSome)

def declaredExciseFamily2025 : Family :=
  { name := "5121 Excise tax on declared imports", covers := [.excise], run := fun _ g _ =>
    (consumptionX g).filterMap fun (s,x) =>
      (declaredExciseDuty2025 g s x).map fun due =>
        charge .excise "Excise tax on declared imports" s.quantity id (fun _ => due)
          (event := "taxable import") (bearer := .consumer)
          (statute := "Guyana ExciseTaxAct82:03 ss3,4(2); ExciseTaxRegulations reg2 andSchedulepp3-4 (GRArevision10March2025): importedbeer135GYD/L,wine150GYD/L,beveragespirits220GYD/L,cigarettes2500GYD/1000sticks. Explicitordinarytaxableimports; certifiedquantity includesretailcontainerminimum. Fuelnotincludedpendingcurrentrelieforders. https://www.gra.gov.gy/wp-content/uploads/2025/03/Excise-Tax-Regulations-revised-March-10-2025.pdf") }

/-- The qualified consumption interface retains the existing model for all other inputs. -/
def withDeclaredExcise2025 (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families ++ [declaredExciseFamily2025]
    unsupported := fun args g =>
      let previous := m.unsupported args g
      if (consumptionX g).all (fun (s,x) => (declaredExciseDuty2025 g s x).isSome) then
        previous.filter (fun n => !n.startsWith "excise tax not modelled (")
      else previous }


/-! The 2026 import quantities use the same ordinary declared-import convention as the 2025
family. GRA Excise Tax Regulations (revised 16 February 2026), reg. 2 and Schedule pp. 3–4:
“Beer $135.00 per litre”; “Other Potable Spirits $220.00 per litre”; cigarettes “$2,500 per
thousand (1,000) sticks”. https://gra.gov.gy/wp-content/uploads/2026/07/Excise-Tax-Regulations-revised-February-16-2026.pdf
SHA256 207ddce846cc031c1ff8c9ef5164c8ea0e1866a4d37b4b372d19db2040e768d6. Reg. 3/2026 adds
vehicle tables only. Imported, taxable, no relief, chargeable quantity including retail-container
minimum: declared by `gyDeclaredImportBase`; Excise Tax Act Cap. 82:03 ss. 3, 4 (2), 8–11.
Wine is not priced because the generic category does not establish the scheduled wine class.
-/
def declaredExciseDuty2026 (g : CanonGlobal) (s : Spend) (x : SpendX) : Option Int :=
  if g.year != 2026 || s.good == .wine then none
  else declaredExciseDuty2025 { g with year := 2025 } s x

def exciseGood2026 (s : Spend) : Bool :=
  s.good == .beer || s.good == .wine || s.good == .spirits || s.good == .cigarettes ||
  s.good == .tobaccoOther || s.good == .petrol || s.good == .diesel

def exciseMentioned2026 (g : CanonGlobal) : Bool := g.consumption.any exciseGood2026

def exciseUnpriced2026 (g : CanonGlobal) : Bool :=
  (consumptionX g).any fun (s, x) =>
    exciseGood2026 s && (declaredExciseDuty2026 g s x).isNone

def declaredExcisePresent2026 (g : CanonGlobal) : Bool :=
  (consumptionX g).any fun (s, x) => (declaredExciseDuty2026 g s x).isSome

def declaredExciseFamily2026 : Family :=
  { name := "5121 Excise tax on declared imports", covers := [.excise], run := fun _ g _ =>
    (consumptionX g).filterMap fun (s, x) =>
      (declaredExciseDuty2026 g s x).map fun due =>
        charge .excise "Excise tax on declared imports" s.quantity id (fun _ => due)
          (event := "taxable import") (bearer := .consumer)
          (statute := "Excise Tax Act Cap. 82:03 ss. 3, 4 (2); Excise Tax Regulations reg. 2 and Schedule (GRA revision 16 February 2026): beer $135/litre, potable spirits $220/litre, cigarettes $2,500/1,000 sticks; ordinary declared taxable imports") }

def withExciseNotes2026 (m : GlobalModel) : GlobalModel :=
  { m with unsupported := fun args g => m.unsupported args g ++
      (if exciseUnpriced2026 g then
        ["2026 excise not computed for unqualified imports, domestic goods, wine or other unmodelled categories"]
       else []) }

def withDeclaredExcise2026 (m : GlobalModel) : GlobalModel :=
  let noted := withExciseNotes2026 m
  { noted with families := noted.families ++ [declaredExciseFamily2026] }

end GyGlobal.Consumption
