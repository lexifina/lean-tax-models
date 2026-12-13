import GhGlobal.Consumption
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-! # Ghana 2026: VAT with the NHIL and GETFund levies (5111)

Value Added Tax Act, 2025 (Act 1151), read (GRA upload 2026/01 directofficialGRA2026/01download, scanned, OCR;
R4/gh/law/ARCHIVE_INDEX.tsv): s. 3 "the rate of the Tax is fifteen per cent and is calculated on the value of the
(a) taxable supply of the goods or services; or (b) import" (grade A for the 15 % component); s. 73 repeals Act 870
and its amending Acts; s. 75 in force 1 January 2026; assent 9 December 2025. The NHIL 2.5 % and GETFund levy 2.5 %
on the same value and the abolition of the COVID-19 Health Recovery Levy (1 %) and of the VAT Flat Rate Scheme rest on
the GRA "Notice to all VAT-registered taxpayers" (official secondary; levy Acts not read: grade B): "The VAT rate
remains at 15% while the NHIL and GETFund levies stay at 2.5% each, bringing the total effective VAT rate to 20%".
The 2026 family charges the three as one rate of 20 % on the value of the supply (the 2025 model charged the 15 % VAT
only, the levies not modelled). FirstScheduleactuallyread26November2026fromdirectofficialGRAActPDF; supportedcategoriesandexplicitqualificationfactsimplemented. Remainingcategoryqualificationsoftheschedulearelistedbelow. Builder3; y26b2026followup. -/

namespace GhGlobal.Y2026
open TaxKernel TaxKernel.Global

/-- Act1151FirstSchedule9,11,15,17: education, medical services, listed fuels,
financial services excludingnonlifeinsurance. Levy treatment follows the GRA2026
VATpage:allthree rates applyunless exemptedinAct1151. Specificwater, dwelling,
domesticrawfood, drug/import qualifications require additionalfacts. -/
def vatX26 : Vat :=
  { GhGlobal.vatX with
    standard := 2000
    classOf := fun gd => match gd with
      | .education | .health | .petrol | .diesel | .gas | .financial => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vatX26_valid : TaxKernel.Global.Vat.wf vatX26 = true := by decide

/-- Act1151s6: compulsorygoodsregistration onlyabove750000GHS; services have
no turnoverthreshold. ExplicitgoodsOnly/vatRegistered facts preserve voluntary
registration. Unspecifiedactivity retains the previousregistered-business proxy. -/
def companyVat26 (g : CanonGlobal) : Vat :=
  { vatX26 with threshold := if g.company.flags.contains "goodsOnly" &&
      !(g.company.flags.contains "vatRegistered") then 750000 else 0 }

/-- FirstSchedule6/7/2and12 special qualifications, on explicitconsumptionfacts.
Genericfood/water/medicine labels alone do notestablish the statutoryconditions. -/
def qualifiedSpend26 (j : Lean.Json) : Bool :=
  let gd := TaxKernel.K.«good».str j
  let sub := TaxKernel.K.«sub».str j
  (gd == "water" && sub == "pipedWater") ||
  (gd == "electricity" && sub == "dwelling") ||
  (gd == "food" && sub == "domesticRawAgriculturalFood" && !(TaxKernel.K.«imported».bool j)) ||
  (gd == "medicines" && !(TaxKernel.K.«imported».bool j))
def qualifiedBasket26 (g : CanonGlobal) : Int :=
  let raw := (TaxKernel.K.«consumption».arr g.raw).toList
  (g.consumption.zipIdx).foldl (fun due pair =>
    if qualifiedSpend26 (raw[pair.2]?.getD Lean.Json.null) then due
    else due + vatX26.embedded pair.1) 0

def statute26 : String := "VATAct1151s3rate15%,s75from1Jan2026,FirstSchedule9/11/15/17exemptions;s6goods750000registration/servicesnothreshold. NHIL2.5%+GETFund2.5%on samevalue,creditableandVATexemptionsapply:currentofficialGRA2026VATpageandnotice; levyActsnotseparatelyread"
def vat26 : Family :=
  { name := s!"5111 {vatX26.name}", covers := [.vat], run := fun _ g _ =>
    (if g.consumption.isEmpty then [] else
      [charge .vat vatX26.name ((g.consumption.map (·.amount)).foldl (· + ·) 0) id
        (fun _ => qualifiedBasket26 g) (eventTag := some .basket) (bearer := .consumer) (statute := statute26)])
    ++ (if g.entity == .company && !g.company.sales.isEmpty then
      [(companyVat26 g).businessCharge g.company statute26] else []) }

def consumptionFamilies26 : List Family := [vat26]

def consumptionNotes26 (g : CanonGlobal) : List String :=
  if g.consumption.isEmpty then [] else
  ["Ghana 2026: VAT, NHIL and GETFund charged together at 20 % (Act 1151 per the GRA notice); read exemptions: education/health/listedfuels/financial; explicitpipedWater/dwellingelectricity/domesticRawAgriculturalFood/domesticmedicines. Otherqualifiedexemptions/zerorating notcomputed; companygoodsOnly/vatRegistered flags determine threshold, unspecifiedactivity assumesregistration; excises not modelled"]

/- 120 including 20 % carries 20; the 2025 rule: 115 including 15 % carries 15. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vatX26.embedded { good := .other, amount := 12000 } == 2000
#guard GhGlobal.vatX.embedded { good := .other, amount := 11500 } == 1500
#guard vat26.name == GhGlobal.vat.name
/- The Act 1151 s. 3 component alone (15 % of 100 = 15) and the two levies (2.5 % each) make up the 20 %. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard 1500 + 250 + 250 == vatX26.standard

end GhGlobal.Y2026
