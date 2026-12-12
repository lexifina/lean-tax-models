import NzGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# New Zealand 2025: goods and services tax (5111); excise duty (5121)

Source: Goods and Services Tax Act 1985, legislation.govt.nz "latest" whole act as archived by the Internet Archive on
2025-02-03 ("Version as at 1 April 2024", i.e. no amendment in force between April 2024 and February 2025;
`nz/law/wb/gst_whole_wb20250203.html`, timestamp and sha256 in `ARCHIVE_INDEX.tsv`).
* **s. 8 (1)**: goods and services tax "shall be charged … at the rate of 15 % on the supply (but not including an
  exempt supply)".
* **s. 14 (1)**: exempt (a) financial services; (c) "the supply of accommodation in any dwelling by way of— (i) hire".
* **s. 51 (1) (a)**: registration when supplies in 12 months have "exceeded $60,000".

**Excise duty (session 8, grade A)**: Customs and Excise Act 2018 Schedule 3 cl. 1 (Part A, goods manufactured in New
Zealand) and cl. 14 (Part B, excise-equivalent duty on imports at the same rates): the Excise and Excise-equivalent
Duties Table as amended by Orders in Council, in the Customs Working Tariff Document replacement pages of January 2025
(last amendment: Tobacco Products Indexation and Reduction Amendment Order 2024) and July 2025 (adds the Alcoholic
Beverages Indexation Amendment Order 2025, from 1 July 2025). Part A items:
* **99.75.23D / 99.75.37D** motor spirit 70.024 c per litre (all 2025; the lead charge of 8 c per g is not applied);
  **99.75.49H** automotive diesel Free (diesel vehicles pay road user charges, not modelled).
* **99.10** beer: more than 1.15 % to 2.5 % 55.351 c / 56.747 c per litre; above 2.5 % $36.905 / $37.836 per litre of
  alcohol (to 30 June / from 1 July 2025).
* **99.20.20L** wine (other) $3.6905 / $3.7836 per litre; **99.20.11A** above 14 % fortified $67.220 / $68.915 per l al.
* **99.45** spirits: brandy, whisky, rum, gin, vodka, other $67.220 / $68.915 per litre of alcohol; spirit-based beverages
  by strength (99.45.72F-99.45.90D): 1.15-2.5 % 55.351 c / 56.747 c per l; 2.5-6 % $36.905 / $37.836 per l al; 6-9 %
  $2.9524 / $3.0268 per l; 9-14 % $3.6905 / $3.7836 per l; above 14 % $67.220 / $68.915 per l al.
* **99.60.29F** cigarettes not over 0.8 g of tobacco: $1,272.01 per 1,000 (all 2025); **99.65.21B** smoking tobacco
  $1,812.61 per kg of tobacco content (needs the line's `"massG"`).
-/

namespace NzGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { name := "Goods and services tax", standard := 1500, threshold := 60000,
    classOf := fun gd => match gd with
      | .financial | .insurance | .rent => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "GST Act 1985 s. 8 (1) (15 %), s. 14 (1) (a), (c), s. 51 (1) (a) ($60,000)"

/-- One alcohol period of the Table (rates in cents/1000 per litre, or per litre of alcohol), `firstOnly` order. -/
def nzAlcohol (fr to : String) (low ral l69 l914 hi : Int) : List ExciseRule :=
  let st (it r : String) := s!"Customs and Excise Act 2018 Sch. 3 cl. 1, Excise and Excise-equivalent Duties Table Part A item {it}: {r}"
  let pl (g : Good) (it : String) (lo hi n d : Int) : ExciseRule :=
    { good := g, name := "Excise duty (alcohol)", perUnitNum := n, perUnitDen := d, minAbvBp := lo, maxAbvBp := hi,
      validFrom := fr, validTo := to, statute := st it s!"{n}/{d} dollars per litre" }
  let pa (g : Good) (it : String) (lo hi n : Int) : ExciseRule :=
    { good := g, name := "Excise duty (alcohol)", perUnitNum := n, perUnitDen := 1000, onPureAlcohol := true,
      minAbvBp := lo, maxAbvBp := hi, validFrom := fr, validTo := to, statute := st it s!"{n}/1000 dollars per litre of alcohol" }
  [pl .beer "99.10.25F" 115 250 low 100000, pa .beer "99.10.50G" 250 100000 ral,
   { (pl .wine "99.20.20L" (-1) 100000 l914 10000) with sub := "unfortified" },
   pa .wine "99.20.11A" 1400 100000 hi, pl .wine "99.20.20L" (-1) 1400 l914 10000,
   pl .spirits "99.45.72F" 115 250 low 100000, pa .spirits "99.45.76J" 250 600 ral,
   pl .spirits "99.45.78E" 600 900 l69 10000, pl .spirits "99.45.80G" 900 1400 l914 10000,
   pa .spirits "99.45.10F-99.45.45J, 99.45.86F, 99.45.90D" 1400 100000 hi]

def nzOther : List ExciseRule :=
  [{ good := .petrol, name := "Excise duty (motor spirit)", perUnitNum := 70024, perUnitDen := 100000,
     statute := "Customs and Excise Act 2018 Sch. 3 cl. 1, Excise and Excise-equivalent Duties Table Part A item 99.75.23D / 99.75.37D: 70.024 c per litre" },
   { good := .cigarettes, name := "Excise duty (cigarettes)", perUnitNum := 127201, perUnitDen := 100000,
     statute := "Customs and Excise Act 2018 Sch. 3 cl. 1, Excise and Excise-equivalent Duties Table Part A item 99.60.29F: $1,272.01 per 1,000 cigarettes" },
   { good := .tobaccoOther, name := "Excise duty (smoking tobacco)", perKgNum := 181261, perKgDen := 100,
     statute := "Customs and Excise Act 2018 Sch. 3 cl. 1, Excise and Excise-equivalent Duties Table Part A item 99.65.21B: $1,812.61 per kg of tobacco content" }]

/-- Alcoholic Beverages Indexation Amendment Order 2026 clauses 2 and 4(1):
1 July 2026 commencement and five rate substitutions. Official statutory order:
https://www.customs.govt.nz/media/hghdwtzg/ccs260403-oic-alcoholic-beverage-excise-2026-fa.pdf -/
def nzPeriods : List (List ExciseRule) :=
  [nzAlcohol "" "2025-07-01" 55351 36905 29524 36905 67220,
   nzAlcohol "2025-07-01" "2026-07-01" 56747 37836 30268 37836 68915,
   nzAlcohol "2026-07-01" "" 58492 38999 31199 38999 71034, nzOther]

def nzExciseCharges (g : CanonGlobal) : List Charge :=
  nzPeriods.flatMap fun rs => exciseRuleCharges rs g (firstOnly := true)

/-- GSTAct1985ss8(1),51(1),51B,52: established registration survives low
turnover until effective cancellation. Held official text version1April2024,
archived3February2025; government MBIE guide reviewed8July2025 confirms the
same 15% rate,60000 threshold and continued registered liability.
https://www.legislation.govt.nz/act/public/1985/0141/latest/whole.html
https://www.business.govt.nz/tax-and-money/guide-to-business-tax/gst
Only ordinary nonexempt domestic output supplies, without input credits.
Unregistered status needs complete actual/expected12month taxable supplies,
no earlier liability and no deemed registration under51B. No cancellation,
Commissioner exception or mid-period threshold allocation is inferred. -/
def nzStatusDate (date : String) : Bool :=
  match date.splitOn "-" with
  | [ys,ms,ds] =>
    let month := ms.toNat?.getD 0
    let day := ds.toNat?.getD 0
    let days : List Nat := [31,28,31,30,31,30,31,31,30,31,30,31]
    ys == "2025" && ms.length == 2 && ds.length == 2 && month >= 1 && month <= 12
    && day >= 1 && day <= (days[month-1]?).getD 0
  | _ => false

def nzRegime (g : CanonGlobal) : String := TaxKernel.K.«vatRegime».str (g.raw.getObjValD TaxKernel.K.«company».name)
def nzStatusActive (g : CanonGlobal) : Bool := (nzRegime g).startsWith "nz"
def nzStatusReady (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  let net := isum (g.company.sales.map (·.net))
  let prior := TaxKernel.K.«vatPrevious12MonthTaxableSupplies».int co (-1)
  let future := TaxKernel.K.«vatExpected12MonthTaxableSupplies».int co (-1)
  let status := nzRegime g == "nzRegistered2025" ||
    (nzRegime g == "nzUnregistered2025" && prior >= net && future >= net
      && prior >= 0 && prior <= 60000 && future >= 0 && future <= 60000
      && TaxKernel.K.«vatNoPriorRegistrationLiability».bool co false
      && TaxKernel.K.«vatNoDeemedRegistration».bool co false)
  g.year == 2025 && nzStatusDate (TaxKernel.K.«date».str g.raw) && status
  && TaxKernel.K.«vatDomesticResident».bool co false
  && g.company.inputs.isEmpty && TaxKernel.K.«inputVat».int co 0 == 0
  && g.company.sales.all (fun s => s.good == .other && s.net >= 0 && !s.exported)
  && (TaxKernel.K.«sales».arr co).all (fun line =>
      let date := TaxKernel.K.«date».str line
      date == "" || nzStatusDate date)

def nzStatusBusiness (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.sales.isEmpty then [] else
  if !nzStatusActive g then [vat.businessCharge g.company vatStatute] else
  if !nzStatusReady g then [] else
  [charge .vat vat.name (isum (g.company.sales.map (·.net))) id
    (fun net => if nzRegime g == "nzUnregistered2025" then 0 else divR .down (net*15) 100)
    (event := "supplies") (bearer := .consumer)
    (statute := "GSTAct1985ss8(1)/51(1)/51B/52;2025residentordinarysupplies/establishedregistration; https://www.legislation.govt.nz/act/public/1985/0141/latest/whole.html ; https://www.business.govt.nz/tax-and-money/guide-to-business-tax/gst")]

/-- GST Act 1985 ss 8(1), 10(2), 14(1)(c)-(cb): ordinary commercial
business-property leasing is not dwelling accommodation. Held Act version
1 April 2024 (archived 3 February 2025); IRD IR375 March 2026 pp 4-7 confirms
15% and the private-home rent exemption. The existing domestic/registration
and value contracts still apply. Preserve explicit statutory treatments,
taxable-base determinations and exported facts. Both dated models use this
family; only its VAT calculation sees this country-specific classification.
https://www.ird.govt.nz/property/commercial-residential/tax-difference
IR375 original URL and SHA256: owners/NZ/GST_SOURCES_0226_CHECKS.json. -/
/- GST Act 1985 ss 3(1)(i), 3(2), 14(1)(a), 8(1): life insurance is
the exempt financial-service class. Ordinary private health premiums are
non-life insurance, taxable at the existing 15% rate. IS26/14 Example 2
pp15-16 (20 November 2026) expressly identifies private health cover as
non-life; IR375 March 2026 p41 confirms general premiums taxable.
Existing category identifies the health premium or separately valued health
component; explicit statutory treatment/base and exported facts prevail.
Both 2025 and 2026 use this family. Sources, original English, hashes,
year limits and conditions: owners/NZ/health_gst_cycle/LAW_REVIEW.md.
https://www.legislation.govt.nz/act/public/1985/0141/latest/whole.html -/
def nzOrdinaryStandardSupply (j : Lean.Json) : Bool :=
  (TaxKernel.K.«supplyCategory».str j == "commercialLease"
    || TaxKernel.K.«supplyCategory».str j == "healthInsurance"
    -- general (non-life) insurance, warranty cover included: only life insurance is a financial service (s. 3 (1) (i))
    || TaxKernel.K.«supplyCategory».str j == "generalInsurance")
  && TaxKernel.K.«consumptionTaxTreatment».str j == ""
  && !TaxKernel.K.«exported».bool j false

def nzLeaseSales : List Supply -> List Lean.Json -> List Supply
  | s :: ss, j :: js =>
    (if nzOrdinaryStandardSupply j then { s with good := .other } else s)
      :: nzLeaseSales ss js
  | ss, _ => ss

def nzLeaseSpend : List Spend -> List Lean.Json -> List Spend
  | s :: ss, j :: js =>
    (if nzOrdinaryStandardSupply j then { s with good := .other } else s)
      :: nzLeaseSpend ss js
  | ss, _ => ss

def nzLeaseAdjusted (g : CanonGlobal) : CanonGlobal :=
  let sales := nzLeaseSales g.company.sales (TaxKernel.K.«sales».arr (g.raw.getObjValD TaxKernel.K.«company».name)).toList
  let consumption := nzLeaseSpend g.consumption (TaxKernel.K.«consumption».arr g.raw).toList
  { g with company := { g.company with sales := sales }, consumption := consumption }

def families : List Family :=
  [{ name := "5111 GST; 5121 excise duty", covers := [.vat, .excise],
     run := fun _ g _ =>
       let v := nzLeaseAdjusted g
       (if v.consumption.isEmpty then [] else [vat.basketCharge v.consumption vatStatute])
       ++ nzStatusBusiness v
       ++ nzExciseCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["NZ 5111: GST Act 1985, version as at 1 April 2024 (archived 2025-02-03)", "NZ 5121: Excise and Excise-equivalent Duties Table (Customs and Excise Act 2018 Sch. 3), WTD replacement pages Jan and Jul 2025; Alcoholic Beverages Indexation Amendment Order 2026 cls. 2 and 4(1), from 1 July 2026"]

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if nzStatusActive g && g.entity == .company && !g.company.sales.isEmpty && !nzStatusReady (nzLeaseAdjusted g) then
    ["5111 grade C: explicit2025residentGSTstatus and ordinarydomesticsupplies required; unknown/contradictoryturnover,otherproducts,inputcredits,exports,dates ordeemedregistration requireadditionalfacts"] else []) ++
  (if g.consumption.any (fun s => s.good == .insurance) then ["insurance taken as a financial service (life insurance is; general insurance is taxable in NZ)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .diesel) then ["automotive diesel is Free of excise (item 99.75.49H); road user charges (Road User Charges Act 2012) are not modelled"] else [])
  ++ (if g.consumption.any (fun s => s.good == .tobaccoOther) then ["smoking tobacco (item 99.65.21B) needs the line's \"massG\"; a line without it is charged 0"] else [])
  ++ (if g.consumption.any (fun s => s.good == .beer || s.good == .wine || s.good == .spirits) then ["alcohol lines need a strength (\"abvBp\"): beer and spirits at 1.15 % or less are not dutiable; wine above 14 % without an explicit unfortified subtype is taken as fortified (99.20.11A)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .food, amount := 1150 } == 150
#guard vat.embedded { good := .rent, amount := 1150 } == 0
#guard vat.net { turnover := 60000, sales := [{ good := .other, net := 60000 }] } == 0
#guard nzPeriods.length == 4
#guard (nzOther.find? (fun e => e.good == .petrol)).map (fun e => e.dutyOn { good := .petrol, amount := 300, quantity := 100000 } {}) == some 70
#guard (nzOther.find? (fun e => e.good == .cigarettes)).map (fun e => e.dutyOn { good := .cigarettes, amount := 50, quantity := 20000 } {}) == some 25
#guard ((nzPeriods.getD 1 []).find? (fun e => e.good == .beer && e.onPureAlcohol)).map (fun e => e.dutyOn { good := .beer, amount := 60, quantity := 9000, abvBp := 500 } {}) == some 17
#guard ((nzPeriods.getD 0 []).find? (fun e => e.good == .wine && e.maxAbvBp == 1400)).map (fun e => e.dutyOn { good := .wine, amount := 20, quantity := 750, abvBp := 1300 } {}) == some 2

end NzGlobal.Consumption
