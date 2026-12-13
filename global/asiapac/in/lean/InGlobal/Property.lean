import InGlobal.Place
import InGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# India 2025/2026 (Maharashtra, Mumbai): stamp duty on conveyances (4400); Mumbai assessed residential property behind complete-fact interface
(B.) Maharashtra Stamp Act (Bom. LX of 1958) Schedule I art. 25 (b): 5 % of the market value, plus 1 % metro cess in Mumbai
(Maharashtra Stamp (Amendment) Act 2021-22): 6 %. Registration fee (1 %, max Rs 30,000) is a fee. BMC property tax (capital
value system, MMC Act 1888 ss. 139A, 140, 140A, 141, 142, 154, 169, 170): C.
-/

namespace InGlobal.Property
open TaxKernel TaxKernel.Global

def duty0 : TransferDuty :=
  { name := "Stamp duty + metro cess (Mumbai 6 %)", sched := Schedule.flat 600, higherOfAssessed := true, kinds := [.home, .realEstate, .land] }

-- provenance: property (well-formedness of the parameter record)
theorem duty0_valid : TaxKernel.Global.TransferDuty.wf duty0 = true := by decide

def fam0 : Family :=
  { name := "4400 transfer duties on property", covers := [.transactions],
    run := fun _ g _ => 
      duty0.charges g.purchases "Maharashtra Stamp Act Sch. I art. 25 (b); metro cess" (level := .state) }

/- Mumbai residential property, complete assessed facts, 2025 and 2026.
MMC Act 1888 (Bom. III of 1888) ss. 139A/140/140A/141/142/154/169/170;
Maharashtra Act 25 of 2022 ss. 2/3/4: from 2022-01-01 no property-tax component,
State education cess or tree cess on a residential building/tenement with carpet
area <= 46.45 m2.
Maharashtra Education and Employment Guarantee (Cess) Act, 1962 (Mah. XXVII of 1962,
consolidated text as on 2025-01-22) ss. 6B(a) & 6C(1) and Sch. A Expl. 1:
Maharashtra Education and Employment Guarantee (Cess) (Amendment) Ordinance
2012 (Mah. Ord. XI of 2012) amended s.6B(a) to include sub-clause (ii), empowering
the Collector to notify rates for residential use. Collector Mumbai Suburban District
notification No.LRR/EDN/EGS/Cess/311/07/2012 dated 6 December 2012 (effective
1 April 2010) Schedule Sr.No.1 sets Employment Guarantee Cess at 0.010% for
residential buildings (Bungalow/flat/apartment/tenement etc.).
MMC Act 1888 ss. 169(1)(ii)/(2) and 170(1)(ii)/(2): a person charged for water
supply or sewerage services by measurement (metered supply, BMC calculator
ptasdMetertype = "M") is not liable for water-tax (0.253%) or sewerage tax
(0.163%), while remaining liable for water benefit tax (0.069%) and sewerage
benefit tax (0.043%) under ss. 141(2) and 142(4).
Official BMC rates w.e.f. 2015-04-01 Table 1 (validated continuously into 2026
by Maharashtra Act 21 of 2026):
general 0.110%, water benefit 0.069%, sewerage benefit 0.043%, municipal
education 0.040%, State education 0.035%, Employment Guarantee 0.010%,
tree 0.002%, street 0.050% (metered residential aggregate 0.359%);
unmetered connected residential adds water 0.253% and sewerage 0.163% (aggregate 0.775%).
Complete ordinary first final assessment only; no historic revision/provisional
assessment, vacancy or personal/entity concessions. Supplied assessed capital
is not a market valuation. Whole-INR output rounds the aggregate half up;
no statutory rounding rule or calculator convention is asserted.
Sources:
- BMC 2015 Table 1: https://ptaxportal.mcgm.gov.in/CitizenPortal/taxdocument/pdf/english/RulesForFixationOfCapitalValue/Rates%20of%20Taxation%20on%20Capital%20Value%20w.e.f.1.4.2015-English.pdf
- Mah. Act XXVII of 1962 (as on 2025-01-22): https://indiacode.gov.in/server/api/core/bitstreams/bce51eee-e42d-4a02-97d2-00a6fb2288f4/content
- Collector Mumbai Suburban District notification No.LRR/EDN/EGS/Cess/311/07/2012
  dated 2012-12-06, held at global/othertax/ot3/sources/in_resume/education_scan-2.ocr.txt
  (SHA-256 of Education scan file; OCR text of official gazette notification)
- Held MMC Act 1888, Mah. Act 25 of 2022, Mah. Act 21 of 2026 under
  global/othertax/ot3/sources/in_resume/.
This family is selected per entity by PropertyRun, after existing concept
layers. No new static coverage or notes are added to income-only output. -/
def meteredWaterSewer (g : CanonGlobal) : Bool :=
  TaxKernel.K.«inMumbaiMeteredWaterSewer».bool g.raw ||
    match g.raw.getObjVal? TaxKernel.K.«inBmcCalculatorInput».name with
    | .ok bmc => TaxKernel.K.«ptasdMetertype».str bmc == "M"
    | .error _ => false

def statedResidential (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) && g.entity == .household && g.assets.length == 1 &&
    g.assets.all (fun a => a.kind == .home && InGlobal.InPlace.ofText a.region == InGlobal.InPlace.mumbai && 0 <= a.assessed) &&
    TaxKernel.K.«inMumbaiPropertyCompleteFacts».bool g.raw &&
    0 < TaxKernel.K.«inMumbaiCarpetAreaHundredths».int g.raw &&
    (TaxKernel.K.«inMumbaiCarpetAreaHundredths».int g.raw <= 4645 ||
      ((TaxKernel.K.«inMumbaiFinalFirstAssessment2025».bool g.raw ||
          TaxKernel.K.«inMumbaiFinalFirstAssessment».bool g.raw) &&
        (TaxKernel.K.«inMumbaiConnectedWaterSewerTax».bool g.raw || meteredWaterSewer g)))

def statedResidential25 (g : CanonGlobal) : Bool :=
  g.year == 2025 && statedResidential g

/-- Mah. Cess Act 1962 s.6B(a)/6C: "used ... for a non-residential purpose".
The 2012 residential extension's notification No.LRR/EDN/EGS/Cess/311/07/2012
says "within the jurisdiction of Collector, Mumbai Suburban District";
Schedule Sr.No.1: Employment Guarantee Cess "0.010%". It does not impose
that residential component in Mumbai City (Colaba/A ward). Applies in both
model years 2025 and 2026; the charge is not an annually indexed amount.
Official Act (consolidated 2025-01-22):
https://indiacode.gov.in/server/api/core/bitstreams/bce51eee-e42d-4a02-97d2-00a6fb2288f4/content
SHA256 af82e445adb2ee343d8568996cf0c6ed124aac607f460409b3e27a2c85b2291b.
Notification dated 2012-12-06, official BMC held copy:
https://ptaxportal.mcgm.gov.in/CitizenPortal/taxdocument/pdf/english/RatesOfStateEducationCess/Rates%20of%20State%20Education%20Cess.pdf
SHA256 675c14956e1c4ebe632ef59cb135b72822394068ae896b5964052e2ac87518a3. -/
def mumbaiCityResidential (g : CanonGlobal) : Bool :=
  TaxKernel.K.«inMumbaiCityProperty».bool g.raw ||
    match g.raw.getObjVal? TaxKernel.K.«inBmcCalculatorInput».name with
    -- Mumbai City District is wards A to G/N (BMC ward ids 1 to 9); the 2012 residential Employment Guarantee Cess
    -- notification covers only the Collector, Mumbai Suburban District
    | .ok bmc => ["1", "2", "3", "4", "5", "6", "7", "8", "9"].contains (TaxKernel.K.«ptashWardid».str bmc)
    | .error _ => false

def residentialAmount (capital carpetHundredths : Int) (metered : Bool)
    (cityResidential : Bool := false) : Int :=
  if carpetHundredths <= 4645 then 0
  else
    let rate := (if metered then 359 else 775) - (if cityResidential then 10 else 0)
    divR .halfUp (pos capital * rate) 100000

def residentialAmount25 (capital carpetHundredths : Int) : Int :=
  residentialAmount capital carpetHundredths false

def residentialFamily : Family :=
  { name := "4100 Mumbai assessed residential property", covers := [.propertyRecurrent],
    run := fun _ g _ => if statedResidential g then
      let metered := meteredWaterSewer g
      g.assets.map (fun a => charge .propertyRecurrent "Mumbai residential property taxes and cesses"
        a.assessed id (fun b => residentialAmount b (TaxKernel.K.«inMumbaiCarpetAreaHundredths».int g.raw)
          metered (mumbaiCityResidential g))
        (level := .local)
        (statute := "MMC139A/140A/141/142/154/169/170; MahCessAct1962 s6B; BMC2015 Table1; Maharashtra Act25of2022 ss2/3/4; MahAct21of2026"))
      else [] }

def residentialFamily25 : Family := residentialFamily

def families : List Family := [fam0]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (_ : CanonGlobal) : List String := []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard duty0.amount { kind := .home, price := 10000000 } == 600000
#guard residentialAmount 6895360 4645 true == 0
#guard residentialAmount 6895360 4645 false == 0
#guard residentialAmount 6895360 4646 true == 24754
#guard residentialAmount 6895360 4646 false == 53439

end InGlobal.Property
