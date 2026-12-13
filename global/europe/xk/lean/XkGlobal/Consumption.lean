import XkGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# XK 2025: Tatimi mbi vlerën e shtuar (5111); excises not modelled in this pass

Source: PwC Worldwide Tax Summaries, Kosovo, Corporate - Other taxes, accessed 2025-06-24 (an archived copy; `xk/law/pwc_other_wb2025.html`); sha256 in `law/SHA256SUMS`.
* law: Ligji Nr. 05/L-037 për TVSH; registration: turnover > EUR 30 000 in a calendar year
* VAT 18 %; 8 %: water (not bottled), electricity, grains and grain products, dairy, textbooks and serials, library book lending, ... (PwC page reviewed 22 January 2025)


## 5111 TVSH: neni 26 rates and printed-newspaper exemption
Source: Gazeta Zyrtare e Republikës së Kosovës: Ligji nr. 06/L-105 për tatimin në të ardhurat e korporatave neni 7 and the withholding articles (commit 94aeb29291); Ligji nr. 05/L-037 për TVSH neni 26 (commit e9e51ada36, in force 1.9.2015), acts as enacted read from lexifina/kosovo-law.
* neni 26.1: standard rate 18 %; 26.2: 8 % on water (2.1), electricity and central heating (2.2), cereals, flour, bread, edible oils, dairy, salt and eggs (2.3-2.8), school books and serial publications (2.9), library books and printed matter (2.10), IT equipment (2.11), medicines and medical devices (2.12-2.13)
* Correction: medicines are charged at 8 %; printed newspapers are exempt (neni 27.1.18; UA MF 03/2015 neni 41.2.1)
-/

namespace XkGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { name := "Tatimi mbi vlerën e shtuar", standard := 1800, reduced := 800, threshold := 30000,
    classOf := fun gd => match gd with
      | .health | .education | .financial | .insurance | .rent | .newspapers => .exempt
      | .water | .electricity | .books | .medicines => .reduced
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "Ligji Nr. 05/L-037 për TVSH (18 %, 8 %; registration above EUR 30 000)"

def companyCharge (g : CanonGlobal) : Charge :=
  let company := g.company
  if company.turnover ≤ vat.threshold && !(TaxKernel.K.«consumptionTaxRegistered».bool (g.raw.getObjValD TaxKernel.K.«company».name)) then
    vat.businessCharge company vatStatute
  else
    let deductiblePercent := divR .up (vat.proRataBp company.sales) 100
    let statute := if company.turnover ≤ vat.threshold then "Ligji Nr. 05/L-037, nenet 8, 9 dhe 26" else vatStatute
    charge .vat vat.name (isum (company.sales.map (·.net))) id
      (fun _ => vat.outputTax company.sales - divR .down (vat.inputTax company.inputs * deductiblePercent) 100)
      (eventTag := some .supplies) (bearer := .consumer) (statute := statute)

def companyCreditNotes (g : CanonGlobal) : List String :=
  if g.entity == .company && !g.company.sales.isEmpty && (companyCharge g).due < 0 then
    ["5111 XK: the annual company VAT credit does not establish a cash refund; carry-forward and refund claims by tax period are not computed (Law 05/L-037 art. 40)"]
  else []

def exciseBasketNotes (g : CanonGlobal) : List String :=
  if g.consumption.any (fun spend => match spend.good with
      | .petrol | .diesel | .cigarettes | .tobaccoOther | .beer | .wine | .spirits => true
      | _ => false) then
    ["5121 XK: basket excise is not computed; tariff classification and release for consumption are not determined (Code 08/L-247 arts. 198 and 201)"]
  else []

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5111 Tatimi mbi vlerën e shtuar", covers := [.vat],
     run := fun args g prev =>
       (if g.consumption.isEmpty then [] else [vat.basketCharge g.consumption vatStatute])
       ++ (if g.entity == .company && !g.company.sales.isEmpty then [companyCharge g] else []) }]

def absent : List Absent :=
  []

def notes : List String := ["XK 5111: PwC, last reviewed 22 January 2025", "XK 5111: Law 05/L-037 arts. 26 and 27.1.18; printed newspapers exempt under MF AI 03/2015 art. 41"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  companyCreditNotes g
  ++ (if g.consumption.any (fun s => s.good == .health || s.good == .education || s.good == .rent || s.good == .financial || s.good == .insurance) then ["exempt supplies taken from the EU-style structure the source describes (health, education, finance, insurance, residential rent), not quoted item by item"] else [])
  ++ (if g.consumption.any (fun s => s.good == .food) then ["food at the standard rate: the reduced rate covers only grain products, oils, dairy, salt and eggs (8 %) (not separable in the basket's food line)"] else [])
  ++ (if g.consumption.any (·.good == .newspapers) then ["newspapers represents printed newspapers (05/L-037 neni 27.1.18; UA MF 03/2015 neni 41); digital publications and excluded materials are not covered by this category"] else [])
  ++ exciseBasketNotes g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 11800 } == 1800
#guard vat.embedded { good := .water, amount := 10800 } == 800
#guard vat.net { turnover := 30000, sales := [{ good := .other, net := 30000 }] } == 0
#guard vat.embedded { good := .medicines, amount := 10800 } == 800

end XkGlobal.Consumption
