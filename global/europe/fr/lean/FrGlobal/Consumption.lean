import FrGlobal.Sub
import FrGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
import FrGlobal.FamilyIds

/-!
# France 2025: taxe sur la valeur ajoutée (5111) and selected excises (5121)

Sources: the CGI article copies kept by the French 1.x model (`fr/law/y2025/<article>.md`, each with a `.md.src`
naming the version's start date and the amending act; Légifrance itself is blocked from the build server and the laptop).
* **CGI art. 278**: "Le taux normal de la taxe sur la valeur ajoutée est fixé à 20 %" (version from 2014-01-01).
* **art. 278-0 bis**: 5,5 % "A. – Les livraisons portant sur : 1° Les denrées alimentaires destinées à la consommation
  humaine" (except confectionery, chocolate, margarine, caviar, "Les boissons alcooliques"); books.
* **art. 279**: 10 %: "a. ... la fourniture d'un hébergement dans le cadre du secteur hôtelier", restaurant meals
  (m), passenger transport (b quater).
* **CGI art. 298 septies**, annex III arts. 72-73: qualifying mainland press 2,1 %. Statutory text read in the held DILA LEGI mirror (gitlaw/git/france-law.git, codes/code-general-des-impots-cgi/298-septies.md). Dated official application: BOI-TVA-SECT-40-10-20-20240724, section I, https://bofip.impots.gouv.fr/bofip/995-PGP.html/identifiant=BOI-TVA-SECT-40-10-20-20240724 (in force from 24 July 2024). The canonical newspapers category denotes qualifying ordinary press; publication eligibility and overseas rates are not inferred.
* **art. 281 octies**: "2,10 % pour les livraisons portant sur les préparations magistrales, médicaments ... " (version
  2022-01-01); **art. 278 quater**: other medicines 10 %.
* **art. 293 B I** (version 2025-03-01, Loi n° 2025-127): franchise when the prior-year turnover does not exceed
  "85 000" (services: "37 500"), current year "93 500" / "41 250".
* Exemptions: art. 261 (medical care 4 1°, education 4 4°), 261 C (financial and insurance), 261 D (unfurnished
  residential letting).
Dating (pass 16): art. 279 read in its version of 31.12.2023 (in force to 28.2.2026; `fr/law/cgi279_v20231231.md`) and art. 278-0 bis
in its versions of 1.3.2025 (Légifrance capture 2025-04-04) and 1.10.2025 (`fr/law/cgi278-0bis_v20251001.md`); January-February 2025 not read. Their rates (5,5 % and 10 %) are the 2025 rates but the item lists are read in the 2026
wording: grade B.


## 5121 Excise duties (alcohol, tobacco, motor and heating fuel) (gap pass, grade B)
Source: European Commission, Taxes in Europe Database (TEDB), FR excise records for the situation on 1 July 2025 (tobacco 4081, alcohol 4079, energy 4080 (situation 1.2.2025); data supplied by the member state; REST service of the TEDB web application, read 2026-11-21, held as `fr/law/tedb_*.json`).
* TEDB FR manufactured tobacco (1.7.2025): 72.7 EUR per 1 000 cigarettes + 55.0 % of the retail selling price, at least 378.8 EUR per 1 000
* TEDB FR beer (1.7.2025): 8.1 EUR per hl and % vol (= per litre of pure alcohol)
* TEDB FR still wine (1.7.2025): 4.12 EUR per hl of product
* TEDB FR ethyl alcohol (1.7.2025): 2508.98 EUR per hl of pure alcohol
* TEDB FR ethyl alcohol: 1 899.18 EUR per hl of pure alcohol (accise) and 609.80 EUR per hl of pure alcohol (cotisation sécurité sociale, CSS art. L. 245-9): 2 508.98 together
-/

namespace FrGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { name := "Taxe sur la valeur ajoutée", standard := 2000, reduced := 1000, reduced2 := 550, superReduced := 210, threshold := 85000,
    classOf := fun gd => match gd with
      | .food | .nonAlcoholic | .water | .books => .reduced2
      | .hotels | .restaurants | .transport => .reduced
      | .medicines | .newspapers => .superReduced
      | .health | .education | .financial | .insurance | .rent => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "CGI art. 278 (20 %), 279 (10 %), 278-0 bis (5,5 %), 281 octies (2,1 %), 293 B (franchise 85 000 €); art. 261, 261 C, 261 D (exonérations)"

/-- Complete dates for the2025 qualified-product input boundary. -/
def productDate2025 (date : String) : Bool :=
  match date.splitOn "-" with
  | [ys, ms, ds] =>
    let month := ms.toNat?.getD 0
    let day := ds.toNat?.getD 0
    let days : List Nat := [31,28,31,30,31,30,31,31,30,31,30,31]
    ys == "2025" && ms.length == 2 && ds.length == 2 && month >= 1 && month <= 12
    && day >= 1 && day <= (days[month-1]?).getD 0
  | _ => false

/-- Metropolitan2025 energy subscriptions: CGI278-0bisB (held official4April2025
text) and CGI278; Loi2025-127art20XI(A/B), effective for subscription periods
starting1August2025. https://www.legifrance.gouv.fr/jorf/id/JORFTEXT000051168007
vatSubscriptionPeriodStart is the billed period start, distinct from invoice date.
Electricity<=36kVA means total subscribed maximum power at the same site.
January-February prior subscription wording and non-domestic supplies unpriced. -/
def energyProductRoute (g : CanonGlobal) : Bool :=
  (consumptionX g).any (fun (s,x) => (s.good == .electricity || s.good == .gas) && FrGlobal.FrSub.ofText x.sub != FrGlobal.FrSub.unstated)

def energyProductRate (s : Spend) (x : SpendX) (j : Lean.Json) : Option Int :=
  if x.imported || s.amount < 0 || (x.date != TaxKernel.Global.DateIn.absent && !productDate2025 x.date.text) then none else
  if FrGlobal.FrSub.ofText x.sub == FrGlobal.FrSub.unstated then some (vat.rateOf s.good) else
  if (s.good == .electricity || s.good == .gas) && FrGlobal.FrSub.ofText x.sub == FrGlobal.FrSub.«energyUsage» then some 2000 else
  let qualifies := (s.good == .electricity && FrGlobal.FrSub.ofText x.sub == FrGlobal.FrSub.«electricitySubscriptionAtMost36kVA»)
    || (s.good == .gas && FrGlobal.FrSub.ofText x.sub == FrGlobal.FrSub.«networkNaturalGasSubscription»)
  let otherSubscription := s.good == .electricity && FrGlobal.FrSub.ofText x.sub == FrGlobal.FrSub.«electricitySubscriptionOver36kVA»
  if !qualifies && !otherSubscription then none else
  let start := TaxKernel.K.«vatSubscriptionPeriodStart».str j ""
  if !productDate2025 start || start < "2025-03-01" then none else
  some (if qualifies && start < "2025-08-01" then 550 else 2000)

def energyProductRates (g : CanonGlobal) : List (Option Int) :=
  let raw := (g.raw.getObjValD TaxKernel.K.«consumption».name).getArr?.toOption.getD #[]
  (consumptionX g).zipIdx.map fun ((s,x),i) => energyProductRate s x ((raw[i]?).getD Lean.Json.null)

def energyProductsReady (g : CanonGlobal) : Bool :=
  g.year == 2025 && (consumptionC g).all (fun (_,_,c) => c.origin == TaxKernel.Global.OriginIn.absent)
    && (energyProductRates g).all (·.isSome)

def qualifiedEnergyBasket (g : CanonGlobal) : List Charge :=
  if g.consumption.isEmpty then [] else
  if !energyProductRoute g then [vat.basketCharge g.consumption (vatStatute ++ (if g.consumption.any (fun s => s.good == .newspapers) then "; CGI art. 298 septies (qualifying press, mainland 2,1 %)" else ""))]
  else if !energyProductsReady g then [] else
  let due := isum ((g.consumption.zip (energyProductRates g)).map fun (s,r) =>
    let bp := r.getD 0
    divR .down (s.amount * bp) (BP+bp))
  [charge .vat vat.name (isum (g.consumption.map (·.amount))) id (fun _ => due)
    (eventTag := some .basket) (bearer := .consumer)
    (statute := "CGI278,278-0bisB; Loi2025-127art20XI(A/B): qualifying network subscription5.5% for periods starting before1August2025,20% thereafter; usage20%; https://www.legifrance.gouv.fr/jorf/id/JORFTEXT000051168007")]

def excise : Excise :=
  { rates := [
      { good := .cigarettes, name := "Excise duty on cigarettes", perUnitNum := 727, perUnitDen := 10000, adValoremBp := 5500, minNum := 947, minDen := 2500, statute := "TEDB FR manufactured tobacco (1.7.2025): 72.7 EUR per 1 000 cigarettes + 55.0 % of the retail selling price, at least 378.8 EUR per 1 000" },
      { good := .beer, name := "Excise duty on beer", perUnitNum := 81, perUnitDen := 10, onPureAlcohol := true, statute := "TEDB FR beer (1.7.2025): 8.1 EUR per hl and % vol (= per litre of pure alcohol)" },
      { good := .wine, name := "Excise duty on still wine", perUnitNum := 103, perUnitDen := 2500, statute := "TEDB FR still wine (1.7.2025): 4.12 EUR per hl of product" },
      { good := .spirits, name := "Accise sur les alcools + cotisation sécurité sociale", perUnitNum := 125449, perUnitDen := 5000, onPureAlcohol := true, statute := "TEDB FR ethyl alcohol (1.7.2025): 2508.98 EUR per hl of pure alcohol" }] }

-- provenance: property (well-formedness of the parameter record)
theorem excise_valid : TaxKernel.Global.Excise.wf excise = true := by decide

/-- CIBS L314-19, L314-21 and L314-22: metropolitan cigarette duty is
the larger of the sum of the specific and retail components and the minimum.
Read official held January2025 CIBS text; indexed2025 rates from official TEDB.
https://www.legifrance.gouv.fr/codes/section_lc/LEGITEXT000044595989/LEGISCTA000044598185/
Retain fractions until reporting the final whole-EUR amount. -/
def cigaretteDue2025 (s : Spend) : Int :=
  let ordinary := divR .down (pos s.quantity * 727 + pos s.amount * 5500000) 10000000
  let minimum := divR .down (pos s.quantity * 947) 2500000
  max ordinary minimum

def cigaretteCharges (g : CanonGlobal) : List Charge :=
  let lines := g.consumption.filter (fun s => s.good == .cigarettes)
  if g.year != 2025 then excise.charges lines else
  lines.map fun s => charge .excise "Excise duty on cigarettes" s.quantity id
    (fun _ => cigaretteDue2025 s) (event := "cigarettes") (bearer := .consumer)
    (statute := "CIBS L314-19,21,22; metropolitan2025:72.7EUR/1000+55%retail,minimum378.8EUR/1000; sum before final wholeEUR reporting; https://www.legifrance.gouv.fr/codes/section_lc/LEGITEXT000044595989/LEGISCTA000044598185/")

/-- CIBSL313-20 expresses ordinary alcohol duty per hectolitre of purealcohol;
CSS L245-7,8,9 adds the health contribution only for strength above18%.
Published2025 tariff:1899.18EUR/hLpure plus609.80EUR/hLpure where applicable.
Keep volume and ABV fractions until final whole-EUR reporting.
https://www.legifrance.gouv.fr/codes/section_lc/LEGITEXT000044595989/LEGISCTA000044598185/ -/
def spiritDue2025 (s : Spend) : Int :=
  let rate := 189918 + if s.abvBp > 1800 then 60980 else 0
  divR .down (pos s.quantity * pos s.abvBp * rate) 100000000000

def spiritCharges (g : CanonGlobal) : List Charge :=
  let lines := g.consumption.filter (fun s => s.good == .spirits)
  if g.year != 2025 then excise.charges lines else
  lines.map fun s => charge .excise "Accise sur les alcools + cotisation sécurité sociale" s.quantity id
    (fun _ => spiritDue2025 s) (event := "spirits") (bearer := .consumer)
    (statute := "CIBSL313-20; CSSL245-7,8,9; ordinary2025alcohol1899.18EUR/hLpure and CSS609.80above18%ABV; https://www.legifrance.gouv.fr/codes/section_lc/LEGITEXT000044595989/LEGISCTA000044598185/")

/-- 2025 fix (builder 5, research reviewer I c2025/y2026 fr.json entry 3): accise sur les énergies on motor fuel and
heating oil. CIBS L. 312-35 (LOI 2023-1322 art. 94, effect 1.1.2025, in force to 28.2.2026): gazoles 59,40 €/MWh,
essences 76,826 €/MWh; L. 312-36 (LOI 2023-1322 art. 92): fiouls domestiques 15,62 €/MWh, all of 2025 (Légifrance
capture 26.1.2025, `fr/law/cibs_livre3_wb20250126.txt`; no amending text in force during 2025). Per litre with the
conversion of the joint arrêtés (L. 312-25, L. 312-27; not read) as the TEDB states it on 1.1.2025: gazole 594 €,
SP95-E5 682,9 €, fioul domestique 156,2 € per 1 000 l (grade B for the conversion). Regional majorations
(L. 312-39, L. 312-40) are set by deliberation: not charged. -/
def fuelRules : List ExciseRule :=
  [{ good := .diesel, name := "Accise sur les énergies (gazole)", perUnitNum := 594, perUnitDen := 1000, statute := "CIBS L. 312-35 (LOI 2023-1322 art. 94, from 1.1.2025): gazoles 59,40 €/MWh = 594 € per 1 000 l (conversion as TEDB FR 1.1.2025)" },
   { good := .petrol, name := "Accise sur les énergies (essence)", perUnitNum := 6829, perUnitDen := 10000, statute := "CIBS L. 312-35 (LOI 2023-1322 art. 94, from 1.1.2025): essences 76,826 €/MWh = 682,9 € per 1 000 l of SP95-E5 (conversion as TEDB FR 1.1.2025)" },
   { good := .heatingOil, name := "Accise sur les énergies (fioul domestique)", perUnitNum := 1562, perUnitDen := 10000, statute := "CIBS L. 312-36 (LOI 2023-1322 art. 92): fiouls domestiques 15,62 €/MWh = 156,2 € per 1 000 l (conversion as TEDB FR 1.1.2025)" }]

def fuelF : Family :=
  { name := "5121 accise sur les énergies (carburants, fioul domestique)", covers := [.excise],
    run := fun _ g _ => exciseRuleCharges fuelRules g }

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5111 TVA", id := some FrGlobal.FamilyIds.fam5111Tva, covers := [.vat, .excise],
     run := fun args g prev =>
       qualifiedEnergyBasket g
       ++ (if g.entity == .company && !g.company.sales.isEmpty then [vat.businessCharge g.company (vatStatute ++ (if g.company.sales.any (fun s => s.good == .newspapers) then "; CGI art. 298 septies (qualifying press, mainland 2,1 %)" else ""))] else [])
       ++ excise.charges (g.consumption.filter (fun s => s.good != .cigarettes && s.good != .spirits))
       ++ cigaretteCharges g
       ++ spiritCharges g },
   fuelF]

def absent : List Absent :=
  []

def notes : List String := ["FR 5111: CGI copies of the 1.x model (fr/law/y2025)", "FR 5121 gap pass: Excise duties (alcohol, tobacco, motor and heating fuel) (B, TEDB situation on 1.7.2025)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if energyProductRoute g && !energyProductsReady g then ["5111 grade C: qualified domestic2025 energy sub and valid subscription period start required; prior January-February subscription wording, imports and unknown facts unpriced"] else []) ++
  (if g.consumption.any (fun s => s.good == .medicines) then ["medicines at 2,1 % (reimbursable, art. 281 octies); non-reimbursable medicines are 10 % (art. 278 quater)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .newspapers) then ["5111: newspapers are qualifying press in mainland France (CGI art. 298 septies; annex III arts. 72-73); nonqualifying publications and overseas rates require their own classification"] else [])
  ++ (if g.consumption.any (fun s => s.good == .cigarettes || s.good == .tobaccoOther || s.good == .beer || s.good == .wine || s.good == .spirits || s.good == .electricity || s.good == .gas) then ["5121: metropolitan cigarettes use read CIBS L314-19,21,22 and dated TEDB2025 rates; Corsica, overseas and other product-specific reliefs require separate facts and review"] else [])
  ++ (if !energyProductRoute g && g.consumption.any (fun s => s.good == .electricity || s.good == .gas) then ["5111: electricity and gas taken at 20 %; the subscription part (abonnements, ≤ 36 kVA) was 5,5 % until 31.7.2025 (CGI art. 278-0 bis B, version from 1.3.2025), not separated"] else [])
  ++ (if g.consumption.any (fun s => s.good == .petrol || s.good == .diesel || s.good == .heatingOil) then ["5121 FR: accise sur les énergies at the national tariff; regional majorations (CIBS L. 312-39 up to 1,35 / 0,821 €/MWh, Île-de-France L. 312-40 up to 1,89 / 1,148 €/MWh) and the SP95-E10 / E85 tariffs not charged; per-litre conversion as the TEDB (arrêtés not read, B)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .electricity || s.good == .gas || s.good == .tobaccoOther) then ["5121 FR: excise on electricity, natural gas and tobacco other than cigarettes not modelled (gap pass)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 120 } == 20
#guard vat.embedded { good := .food, amount := 1055 } == 55
#guard vat.embedded { good := .restaurants, amount := 110 } == 10
#guard vat.embedded { good := .medicines, amount := 1021 } == 21
#guard vat.embedded { good := .newspapers, amount := 10210 } == 210
#guard vat.outputTax [{ good := .newspapers, net := 10000 }] == 210
#guard vat.net { turnover := 85000, sales := [{ good := .other, net := 85000 }] } == 0
#guard vat.net { turnover := 85001, sales := [{ good := .other, net := 85001 }] } == 17000
#guard excise.duty { good := .cigarettes, amount := 5000, quantity := 1000000 } == 2822
#guard excise.duty { good := .beer, amount := 300, quantity := 100000, abvBp := 500 } == 40
#guard excise.duty { good := .wine, amount := 800, quantity := 100000, abvBp := 1200 } == 4
#guard excise.duty { good := .spirits, amount := 2000, quantity := 100000, abvBp := 4000 } == 1003
-- 2025 fix guards (builder 5): 59,40 €/MWh x 10 MWh per 1 000 l; 76,826 €/MWh = 682,9 € per 1 000 l; 15,62 €/MWh
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard fuelRules.map (·.perUnitNum) == [594, 6829, 1562]
#guard 5940 * 10 / 100 == 594 * 1
#guard (76826 * 88889 + 500000) / 1000000 == 6829
#guard fuelRules.all (fun r : ExciseRule => r.validFrom == none && r.validTo == none)
def fuelG (good : String) (q : Int) (date : String := "2025-07-01") : CanonGlobal :=
  match parseGlobal ((Lean.Json.parse s!"\{\"id\":\"f\",\"schema\":\"global/2.0\",\"year\":{date.take 4},\"household\":\{\"id\":\"f\",\"year\":{date.take 4},\"adults\":[\{\"age\":40}]},\"consumption\":[\{\"good\":\"{good}\",\"amount\":{q * 2},\"quantity\":{q},\"date\":\"{date}\"}]}").toOption.getD Lean.Json.null) with
  | .ok g => g | .error _ => default
def fuelDue (fs : List Family) (g : CanonGlobal) : Int := ((fs.flatMap fun f => f.run [] g []).map (·.due)).foldl (· + ·) 0
-- 1 000 l (quantity in ml; the kernel rounds down): diesel 594, petrol 682,9, heating oil 156,2
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard fuelDue [fuelF] (fuelG "diesel" 1000000) == 594
#guard fuelDue [fuelF] (fuelG "petrol" 1000000) == 682
#guard fuelDue [fuelF] (fuelG "heatingOil" 1000000) == 156

end FrGlobal.Consumption
