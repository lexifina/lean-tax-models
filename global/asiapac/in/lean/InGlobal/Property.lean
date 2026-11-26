import InGlobal.Pit

/-!
# India 2025 (Maharashtra, Mumbai): stamp duty on conveyances (4400); Mumbai assessed residential property behind complete-fact interface
(B.) Maharashtra Stamp Act (Bom. LX of 1958) Schedule I art. 25 (b): 5 % of the market value, plus 1 % metro cess in Mumbai
(Maharashtra Stamp (Amendment) Act 2021-22): 6 %. Registration fee (1 %, max Rs 30,000) is a fee. BMC property tax (capital
value system, MMC Act 1888 s. 154): C.
-/

namespace InGlobal.Property
open TaxKernel TaxKernel.Global

def duty0 : TransferDuty :=
  { name := "Stamp duty + metro cess (Mumbai 6 %)", sched := Schedule.flat 600, higherOfAssessed := true, kinds := [.home, .realEstate, .land] }

def fam0 : Family :=
  { name := "4400 transfer duties on property", covers := [.transactions],
    run := fun _ g _ => 
      duty0.charges g.purchases "Maharashtra Stamp Act Sch. I art. 25 (b); metro cess" (level := .state) }

/- Mumbai residential property, complete assessed facts, 2025 only.
MMC Act1888 ss139A/140A/141/142/154; Maharashtra Act25of2022 ss2/3/4:
from2022-01-01 no property-tax component, State education cess or tree cess
on a residential building/tenement with carpet area <=46.45m2.
Official BMC rates w.e.f.2015-04-01 Table1: general .110%, water .253%,
waterbenefit .069%, sewage .163%, sewagebenefit .043%, municipaleducation
.040%, Stateeducation .035%, employmentguarantee .010%, tree .002%, street
.050%; aggregate .775%. Complete ordinary first final assessment only;
water/sewer taxes payable, no charges in lieu, historic revision/provisional
assessment, vacancy or personal/entity concessions. Supplied assessed capital
is not a market valuation. Whole-INR output rounds the aggregate half up;
no statutory rounding rule or calculator convention is asserted.
https://ptaxportal.mcgm.gov.in/CitizenPortal/taxdocument/pdf/english/RulesForFixationOfCapitalValue/Rates%20of%20Taxation%20on%20Capital%20Value%20w.e.f.1.4.2015-English.pdf
Official held Act25/2022 and base Act provenance recorded under
global/othertax/ot3/sources/in_resume/held_manifest.jsonl.
This family is selected per entity by PropertyRun, after existing concept
layers. No new static coverage or notes are added to income-only output. -/
def statedResidential25 (g : CanonGlobal) : Bool :=
  g.year == 2025 && g.entity == .household && g.assets.length == 1 &&
    g.assets.all (fun a => a.kind == .home && a.region == "Mumbai" && 0 <= a.assessed) &&
    boolField g.raw "inMumbaiPropertyCompleteFacts" &&
    0 < intField g.raw "inMumbaiCarpetAreaHundredths" &&
    (intField g.raw "inMumbaiCarpetAreaHundredths" <= 4645 ||
      (boolField g.raw "inMumbaiFinalFirstAssessment2025" &&
        boolField g.raw "inMumbaiConnectedWaterSewerTax"))

def residentialAmount25 (capital carpetHundredths : Int) : Int :=
  if carpetHundredths <= 4645 then 0 else divR .halfUp (pos capital * 775) 100000

def residentialFamily25 : Family :=
  { name := "4100 Mumbai assessed residential property", covers := [.propertyRecurrent],
    run := fun _ g _ => if statedResidential25 g then
      g.assets.map (fun a => charge .propertyRecurrent "Mumbai residential property taxes and cesses"
        a.assessed id (fun b => residentialAmount25 b (intField g.raw "inMumbaiCarpetAreaHundredths"))
        (level := .local)
        (statute := "MMC139A/140A/141/142/154; BMC2015 Table1; Maharashtra Act25of2022 ss2/3/4; whole-INR aggregate presentation"))
      else [] }

def families : List Family := [fam0]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (_ : CanonGlobal) : List String := []

#guard duty0.amount { kind := .home, price := 10000000 } == 600000

end InGlobal.Property
