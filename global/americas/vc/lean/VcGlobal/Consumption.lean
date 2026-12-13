import VcGlobal.Pit
import TaxKernel.Keys
import TaxKernel.WellFormed

/-!
# Saint Vincent and the Grenadines 2025: Value Added Tax (5111); excises grade C

Sources (`vc/law/`, ARCHIVE_INDEX.tsv):
* Rates: Inland Revenue Department page "Taxes" (ird.gov.vc, an archived copy 25 Apr 2025,
  `ird_taxes_wb20250425.html`): "What is the current rate? Standard Rated - 16% | Accommodation (Rooms) - 11% | Zero
  Rated - 0% | Exempt Rated - No rate"; registration for businesses "grossing in sales of $300,000.00 XCD annually".
* Scope: VAT Act Cap. 445, Revised Edition 2009 (IRD PDF, OCR `vat_act_cap445_live.ocr.txt`): s. 8 (3) (15 % and 10 %
  then; raised to 16 %/11 % from 1 May 2017 by an amendment not held); **Third Schedule** zero-rated: (1) listed staple
  foods (rice, sugar, milk, flour, cooking oil, salt ...), (2) residential electricity, the first 200 kWh a month, (3)
  gasoline, kerosene, diesel and LPG, (5) newspapers, (10) residential water; **Fourth Schedule** exempt: (2) financial
  services and insurance, (6) residential lettings, (10) domestic passenger transport, (11) education, (12) medical and
  dental services, (14) prescription medicines, (27) bakery products, (30) printed matter (books, per the Regulations).
Grade B: the rates come from the official page, not from the amending Act; the VAT (Amendment) Acts No. 4 of 2019 and
No. 8 of 2022 (and the zero-rating changes announced in December 2025, after the 2025 year) were not read.
Mapping: food 16 % (only the listed staples are zero-rated and bakery exempt: upper bound), electricity left unassessed (an uncertain zero, not an exemption), gas/petrol/diesel/water/newspapers zero, books, medicines, health, education,
transport, rent, financial, insurance exempt, hotels 11 %.
Electricity: Third Schedule para. 2(2) of the 2009 edition also covered the fuel-surcharge portion of additional units. VC Customs, SRO 5/2018, Schedule para. 3(a), substituted "150 kilowatt" for "200 kilowatt" from 1 May 2018. Neither historical figure is verified as the current allowance on either model year. See owners/VC/ELECTRICITY.md for the gazetted source, scope and later-law gaps.

Cap. 445 ss. 2, 8(1),(4), 11(2),(5), 27: an already registered supplier accounts for VAT on taxable supplies. Lower turnover does not itself cancel registration. The effective registration input does not determine when a person must apply or the date of cancellation.
-/

namespace VcGlobal.Consumption
open TaxKernel TaxKernel.Global AmerCommon VcGlobal

/-- VAT registration threshold (annual sales, XCD): Inland Revenue Department, Taxes page (fetched 11.12.2026):
"All relevant businesses grossing in sales of $300,000.00 XCD annually." -/
def vatThreshold : Int := 300000

def vat : Vat :=
  { name := "Value Added Tax", standard := 1600, reduced := 1100, threshold := vatThreshold,
    classOf := fun gd => match gd with
      | .hotels => .reduced
      | .electricity | .gas | .petrol | .diesel | .water | .newspapers => .zero
      | .books | .medicines | .health | .education | .transport | .rent | .financial | .insurance => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "VAT Act Cap. 445 s. 8 as amended (IRD page 2025: 16 %, accommodation 11 %); Third Schedule items 1-3, 5, 10 (zero); Fourth Schedule items 2, 6, 10-12, 14, 27, 30 (exempt)"

def vatF : Family := vatFamily "Value Added Tax" vat vatStatute .vat .central

def electricityVatNotes (g : CanonGlobal) : List String :=
  let domesticLine := fun (supply : Supply) => supply.good == .electricity && supply.net > 0 && !supply.exported
  when ((g.consumption.any fun spend => spend.good == .electricity && spend.amount > 0) ||
    (g.entity == .company && (g.company.sales.any domesticLine || g.company.inputs.any domesticLine)))
    "5111 Electricity VAT: the model assigns no VAT to this electricity line. It does not assess supplier eligibility, domestic use, the monthly quantity limit or the fuel surcharge. Zero is not a determination of the tax due. VAT Act Cap. 445, Third Schedule, para. 2(2)."

def registeredVat : Family :=
  { vatF with run := fun args g previous =>
      let entries := vatF.run args g previous
      let status : Except String Bool := do
        let company ← g.raw.getObjVal? TaxKernel.K.«company».name
        let field ← company.getObjVal? TaxKernel.K.«vatRegistered».name
        field.getBool?
      if g.entity == .company && g.company.turnover ≤ vat.threshold && status.toOption == some true then
        let net := vat.outputTax g.company.sales - divR .down (vat.inputTax g.company.inputs * vat.proRataBp g.company.sales) BP
        entries.map fun entry =>
          if entry.isEvent .supplies then
            { entry with gross := net, due := net, statute := vatStatute ++ "; Cap. 445 ss. 2, 8(4), 11(2), 27: effective VAT registration; net of modelled input credits, not a cash refund determination" }
          else entry
      else entries }

def families : List Family := [registeredVat]

def absent : List Absent :=
  [{ oecd := .salesTax, why := "Not levied (convention R2-P13-CARIB (no tax-legality clause in the constitution: revenue authority's list of the taxes it administers + consolidated index of revenue Acts), pass 13): the Inland Revenue Department (ird.gov.vc) list of the taxes it administers, `vc/law/ird_taxes_20250425024416.*` ('List of Taxes: The following taxes are administered by the Inland Revenue Department', an archived copy 2025-04-25), names: Corporate Income Tax, Value Added Tax, Personal Income Tax, Withholding Taxes, Excise Tax, Climate Resiliency Levy, PAYE, Travel Tax, Insurance Business Tax, Property Tax; consolidated index of revenue Acts not held; none of them is a general sales or turnover tax beside the VAT of the 5111 row." }]

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String := 
  when (g.consumption.any fun s => s.good == .food) "food taxed at 16 % (only the listed staples are zero-rated and bakery products exempt): upper bound"
  ++ electricityVatNotes g
  ++ when (g.consumption.any fun s => s.good == .cigarettes || s.good == .tobaccoOther || s.good == .beer || s.good == .wine || s.good == .spirits) "excise tax on alcohol and tobacco not modelled"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 1160 } == 160
#guard vat.embedded { good := .hotels, amount := 1110 } == 110
#guard vat.embedded { good := .rent, amount := 1160 } == 0
#guard vat.embedded { good := .petrol, amount := 1160 } == 0

end VcGlobal.Consumption

-- B3 statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/ird_taxes_20250425024416.txt: "led and taxes paid? On or before the 15th of the month following the tax period in which it was collected. What is the current rate? Standard Rated - 16% Accommodation (Rooms) - 11% Zero Rat", quoted): standard rate 16 % on a round base; a supply not listed for another rate (`.other`) of net 1,000,000 bears 160,000, and a tax-inclusive price of 1,160,000 holds 160,000
#guard VcGlobal.Consumption.vat.outputTax [{ good := .other, net := 1000000 }] == 160000
#guard VcGlobal.Consumption.vat.embedded { good := .other, amount := 1160000 } == 160000
-- provenance: statute (law/ird_taxes_20250425024416.txt: "Accommodation (Rooms) - 11%", quoted): the 11 % class on a net base of 1,000,000 = 110,000
#guard VcGlobal.Consumption.vat.rate .reduced * 1000000 / 10000 == 110000
-- B3 statute tests: end
