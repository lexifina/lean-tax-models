import TaxKernel.Global
import R5Common
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Azerbaijan 2025: VAT (ƏDV, 5111) and excise (aksiz, 5121), Tax Code (Vergi Məcəlləsi, 2000)

Source: Global law `azerbaijan/national/acts/mecelle/2000/46948`, as in force on 2025-07-01
(`law/gl_vat_excise_2025-07-01.txt`; official text e-qanun.az).
* art. 173.1 (unchanged since 2001): "ƏDV-nin dərəcəsi hər vergi tutulan əməliyyatın … dəyərinin 18 faizidir".
* art. 155.1 (last changed Qanun 1033-VIQD, in force 2024-01-01): registration when taxable operations in any
  consecutive 12 months exceed "200.000 manatdan artıq".
* art. 164.1 (last changed Qanun 192-VIIQD, in force 2025-06-17) exemptions used for the basket: 164.1.2 financial
  services ("maliyyə … xidmətlərinin göstərilməsi"); 164.1.8 media products and books. Partial exemptions not applied
  to whole basket classes: 164.1.12 metro, 164.1.13 pre-school education, 164.1.27 wheat flour and bread,
  164.1.51-1 medical services in teaching hospitals.
* art. 175.4: input VAT in proportion to taxable turnover in total turnover (pro rata).
* art. 190.3 (last changed Qanun 1033-VIQD, in force 2024-01-01): 190.3.1-190.3.3 spirits 4,8 manat per litre;
  190.3.4-190.3.5 wine and sparkling wine 0,2; 190.3.6 beer 0,4; 190.3.8 cigarettes 45,5 manat per 1 000.
  190.3-1: the excise is the rate times the actual volume (quantity).
-/

namespace AzGlobal
open TaxKernel TaxKernel.Global R5Common

def vatStd : Int := 1800
def vatThreshold : Int := 200000

def edv : Vat :=
  { name := "Əlavə dəyər vergisi (ƏDV)", standard := vatStd, threshold := vatThreshold,
    classOf := fun g => match g with
      | .financial | .books | .newspapers => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem edv_valid : TaxKernel.Global.Vat.wf edv = true := by decide

def aksiz : Excise :=
  { rates := [
      perUnit .spirits "Aksiz" 48 10 "Tax Code art. 190.3.1-190.3.3 (4,8 manat per litre)",
      perUnit .wine "Aksiz" 2 10 "Tax Code art. 190.3.5 (0,2 manat per litre)",
      perUnit .beer "Aksiz" 4 10 "Tax Code art. 190.3.6 (0,4 manat per litre)",
      perUnit .cigarettes "Aksiz" 455 10000 "Tax Code art. 190.3.8 (45,5 manat per 1 000)"] }

-- provenance: property (well-formedness of the parameter record)
theorem aksiz_valid : TaxKernel.Global.Excise.wf aksiz = true := by decide

/-- TaxCode173/164,heldofficial1July2025,qualifieddomesticcategories. Source: https://e-qanun.az/framework/46948
Only explicitly qualified domestic categories; credits/imports unpriced. -/
def azDate (date : String) : Bool :=
  match date.splitOn "-" with
  | [ys, ms, ds] =>
    let month := ms.toNat?.getD 0
    let day := ds.toNat?.getD 0
    let days : List Nat := [31,28,31,30,31,30,31,31,30,31,30,31]
    ys == "2025" && ms.length == 2 && ds.length == 2 && month >= 1 && month <= 12
    && day >= 1 && day <= (days[month-1]?).getD 0 && date == "2025-07-01"
  | _ => false

def azLineDate (line : Lean.Json) (g : CanonGlobal) : String :=
  let date := TaxKernel.K.«date».str line
  if date == "" then TaxKernel.K.«date».str g.raw else date

def azRate (good : Good) (sub : String) : Option Int :=
  match good, sub with
  | .other, "azOrdinaryDomestic" => some 1800 -- 173.1
  | .financial, "azQualifiedFinancialService" => some 0 -- 164.1.2
  | .books, "azApprovedListPrintedBook" => some 0 -- 164.1.7
  | .other, "azBookEditorialPublishingService" => some 0 -- 164.1.8
  | .other, "azAdvertisingService" => some 1800 -- 164.1.8exclusion/173.1
  | .transport, "azMetroPassengerFare" => some 0 -- 164.1.12
  | .transport, "azNonMetroOrdinaryFare" => some 1800 -- 173.1
  | .education, "azPaidPreschoolEducation" => some 0 -- 164.1.13
  | .education, "azOtherNonexemptEducation" => some 1800 -- 173.1
  | .food, "azWheatFlourBread" => some 0 -- 164.1.27
  | .food, "azProcessedConfectionery" => some 1800 -- 173.1
  | .health, "azTeachingBaseMedicalInstitutionCare" => some 0 -- 164.1.51-1
  | .health, "azOtherNonexemptHealthcare" => some 1800 -- 173.1
  | .other, "azFuneralCemeteryCeremony" => some 0 -- 164.1.9
  | .other, "azSeedsSeedlings" => some 0 -- 164.1.30
  | _, _ => none

def azBasketActive (g : CanonGlobal) : Bool :=
  (TaxKernel.K.«consumption».arr g.raw).any (fun line => (TaxKernel.K.«sub».str line).startsWith "az")

def azBasketAmounts (g : CanonGlobal) : List (Option Int) :=
  let raw := TaxKernel.K.«consumption».arr g.raw
  g.consumption.zipIdx.map fun (s,i) => do
    let line := (raw[i]?).getD Lean.Json.null
    let rate ← azRate s.good (TaxKernel.K.«sub».str line)
    if !azDate (azLineDate line g) || s.amount < 0 || TaxKernel.K.«imported».bool line false then none
    else some (divR .down (s.amount * rate) (10000 + rate))

def azBasketReady (g : CanonGlobal) : Bool :=
  g.year == 2025 && azDate (TaxKernel.K.«date».str g.raw) && (azBasketAmounts g).all (·.isSome)

def azBusinessActive (g : CanonGlobal) : Bool :=
  TaxKernel.K.«vatRegime».str (g.raw.getObjValD TaxKernel.K.«company».name) == "azRegistered2025"

def azBusinessAmounts (g : CanonGlobal) : List (Option Int) :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  let raw := TaxKernel.K.«sales».arr co
  g.company.sales.zipIdx.map fun (s,i) => do
    let line := (raw[i]?).getD Lean.Json.null
    let rate ← azRate s.good (TaxKernel.K.«sub».str line)
    if s.exported || s.net < 0 || !azDate (azLineDate line g) then none
    else some (divR .down (s.net * rate) 10000)

def azBusinessReady (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  g.year == 2025 && azDate (TaxKernel.K.«date».str g.raw)
  && TaxKernel.K.«vatDomesticResident».bool co false && TaxKernel.K.«vatLiabilityEstablished».bool co false
  && g.company.inputs.isEmpty && TaxKernel.K.«inputVat».int co 0 == 0
  && (azBusinessAmounts g).all (·.isSome)

def azStatute : String := "TaxCode173/164,heldofficial1July2025,qualifieddomesticcategories https://e-qanun.az/framework/46948"

def azCharges (g : CanonGlobal) : List Charge :=
  (if azBasketReady g && !g.consumption.isEmpty then
    [charge .vat edv.name (isum (g.consumption.map (·.amount))) id
      (fun _ => isum ((azBasketAmounts g).map (·.getD 0)))
      (eventTag := some .basket) (bearer := .consumer) (statute := azStatute)] else []) ++
  (if g.entity == .company && azBusinessReady g && !g.company.sales.isEmpty then
    [charge .vat edv.name (isum (g.company.sales.map (·.net))) id
      (fun _ => isum ((azBusinessAmounts g).map (·.getD 0)))
      (eventTag := some .supplies) (bearer := .consumer) (statute := azStatute)] else [])

def consumptionLegacy : Family :=
  { name := "5111 ƏDV, 5121 aksiz", covers := [.vat, .excise],
    run := fun _ g _ =>
      (if g.consumption.isEmpty then [] else
        [edv.basketCharge g.consumption "Tax Code art. 173.1 (18 %), art. 164.1.2, 164.1.8"])
      ++ (if g.entity == .company && !g.company.sales.isEmpty then
            [edv.businessCharge g.company "Tax Code art. 155.1 (200 000 manat), art. 173.1, art. 175.4 (pro rata)"] else [])
      ++ aksiz.charges g.consumption }

def consumption : Family :=
  { name := consumptionLegacy.name, covers := consumptionLegacy.covers, run := fun es g rs =>
      let old := consumptionLegacy.run es g rs
      (old.filter (fun c => c.oecd != .vat ||
        (c.isEvent .basket && !azBasketActive g) ||
        (c.isEvent .supplies && !azBusinessActive g))) ++
      ((azCharges g).filter (fun c => (c.isEvent .basket && azBasketActive g) ||
        (c.isEvent .supplies && azBusinessActive g))) }

def consumptionUnsupportedLegacy (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => s.good == .petrol || s.good == .diesel || s.good == .heatingOil) then
    ["excise on petroleum products (art. 190.1.6): rates not printed in art. 190.3 (set by the executive); not computed"] else [])
  ++ (if g.consumption.any (·.good == .tobaccoOther) then ["excise on cigars, e-liquids, heated tobacco (art. 190.3.7, 190.3.11-190.3.16): units not in the basket"] else [])
  ++ (if g.consumption.any (fun s => s.good == .food || s.good == .education || s.good == .health || s.good == .transport) then
    ["partial VAT exemptions not applied to whole basket classes: bread and wheat flour (164.1.27), pre-school education (164.1.13), metro (164.1.12), teaching-hospital care (164.1.51-1)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard edv.embedded { good := .food, amount := 11800 } == 1800
#guard edv.embedded { good := .financial, amount := 11800 } == 0
#guard edv.net { turnover := 200000, sales := [{ good := .other, net := 200000 }] } == 0
#guard edv.net { turnover := 200001, sales := [{ good := .other, net := 200001 }] } == 36000
#guard aksiz.duty { good := .spirits, amount := 0, quantity := 500 } == 2
#guard aksiz.duty { good := .cigarettes, amount := 0, quantity := 20000 } == 0
#guard aksiz.duty { good := .cigarettes, amount := 0, quantity := 2000000 } == 91

def consumptionUnsupported (g : CanonGlobal) : List String :=
  (if (azBasketActive g && !azBasketReady g) ||
      (azBusinessActive g && !g.company.sales.isEmpty && !azBusinessReady g) then
    ["5111 grade C: explicit qualified domestic categories as of 1July2025 and registered liability required; credits/imports/registration timing unpriced"] else []) ++
  (consumptionUnsupportedLegacy g).filter (fun n => !(azBasketActive g && azBasketReady g && n.startsWith "partial VAT exemptions"))

end AzGlobal
