import IdGlobal.Sub
import IdGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
import IdGlobal.FamilyIds

/-!
# Indonesia 2025: value added tax, PPN (5111); cukai on alcoholic drinks (5121); tobacco cukai (5121)

Source: UU 7/2021 (Harmonisasi Peraturan Perpajakan), official text on the build server (`world/B02-g20/id/law/uu_7_2021.txt`,
OCR of the JDIH PDF; sha256 in `law/SOURCES.tsv`), amending UU 8/1983 (PPN):
* **Pasal 7 (1)**: "Tarif Pajak Pertambahan Nilai yaitu: a. sebesar 11% … mulai berlaku pada tanggal 1 April 2022;
  b. sebesar 12% (dua belas persen) yang mulai berlaku paling lambat pada tanggal 1 Januari 2025"; (2) 0 % on exports.
* **Pasal 4A (2) c, (3) l**: food and drink served by hotels, restaurants and caterers, and hotel rooms, are not subject to
  PPN (they are regional taxes): restaurants and hotels outside PPN.
* **Pasal 16B (1a) j**: facilities (PPN not collected or exempted) for 1. basic necessities, 2. medical services in the
  national health insurance, 4. financial services, 5. insurance, 6. education, 7. public land and water transport. The
  implementing PP 49/2022 was not read: these classes are taken as exempt.
* **PMK 131/2024** (not read; value flagged): goods other than luxury goods are taxed on "DPP nilai lain" of 11/12 of the
  price, so 12 % × 11/12 = 11 % effective; the basket uses the effective 11 % on standard goods, the statutory 12 % on
  `recreation` (luxury goods proxy: not distinguished).

**Cukai MMEA (session 6, grade A)**: PMK 160 Tahun 2023 tentang Tarif Cukai Etil Alkohol, Minuman yang Mengandung Etil
Alkohol, dan Konsentrat yang Mengandung Etil Alkohol (in force 1 January 2024, art. on commencement; JDIH Kemenkeu
status "Berlaku" when read 2026-11-21), art. 3 (5) groups and Lampiran II, rupiah per litre, domestic production:
group A (up to 5 %) 16 500; group B (above 5 % to 20 %) 42 500 (imports 53 000); group C (above 20 % to 55 %) 101 000
(imports 152 000). Applied by the line's strength to beer, wine and spirits; domestic rates (the basket carries no
origin). Tobacco cukai (PMK 97/2024, not read) not modelled.

**Cukai hasil tembakau (session 8, grade A)**: PMK 97 Tahun 2024 (third amendment of PMK 192/PMK.010/2021; signed
4 December 2024), Lampiran I (domestic products) "mulai berlaku pada tanggal 1 Januari 2025", rupiah per stick by type
and producer class (golongan, set by the producer's annual output, not by price; the line field `"sub"` names it):
SKM I 1 231 (default for a line without `"sub"`: machine-made kretek of the largest producers), SKM II 746, SPM I 1 336,
SPM II 794, SKT/SPT I 483 when the retail price per stick is above Rp2 170 and 378 from Rp1 555 to Rp2 170 (2.4.0 price
tier on the stick price), SKT II 223, SKT III 122. The minimum retail prices (Batasan Harga Jual Eceran "paling rendah")
are floors, not tiers. Imports (Lampiran II) are not distinguished.
-/

namespace IdGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { name := "Pajak Pertambahan Nilai", standard := 1100, reduced := 1200,
    classOf := fun gd => match gd with
      | .restaurants | .hotels | .food | .health | .financial | .insurance | .education | .transport => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "UU 8/1983 Pasal 7 (1) b as amended by UU 7/2021 (12 %), PMK 131/2024 (DPP 11/12: 11 % effective), Pasal 4A, Pasal 16B (1a) j"

/-- 2025 domestic VAT with supplied product and registration qualifications.
PMK 131/2024 arts 2-6: https://www.pajak.go.id/id/peraturan/ob1jjz41VB-131-tahun-2024
PP 49/2022 arts 6(2)(l)/(r), 10/11/14/15/16:
https://www.pajak.go.id/id/peraturan/eml9oLb1qK-49-tahun-2022
PMK 68/2010 arts 1-3/7 as amended by 197/2013; PMK 164/2023 arts 17-21/24:
https://www.pajak.go.id/id/peraturan/Ar1Pv04leX-197-pmk-03-2013
https://www.pajak.go.id/id/peraturan/G61yoqXlRD-164-tahun-2023
The ordinary classifications exclude separately regulated bases/amounts under
PMK131 art4. Luxury classification is supplied, never inferred from a coarse good.
Only VAT is computed; PPnBM, input-credit eligibility and imports remain unpriced.
An established PKP remains registered below the threshold until valid withdrawal. -/
def idDate (date : String) : Bool :=
  match date.splitOn "-" with
  | [ys, ms, ds] =>
    let month := ms.toNat?.getD 0
    let day := ds.toNat?.getD 0
    let days : List Nat := [31,28,31,30,31,30,31,31,30,31,30,31]
    ys == "2025" && ms.length == 2 && ds.length == 2 && month >= 1 && month <= 12
    && day >= 1 && day <= (days[month-1]?).getD 0
  | _ => false

def idRate (good : Good) (raw : Lean.Json) (date : String) : Option Int :=
  let sub := TaxKernel.K.«sub».str raw
  match good, sub with
  | .other, "idOrdinaryNonLuxury" | .food, "idOrdinaryProcessedFood" => some 1100
  | .other, "idLuxuryFinalConsumer" => some (if date < "2025-02-01" then 1100 else 1200)
  | .other, "idLuxuryNonFinalBuyer" => some 1200
  | .electricity, "idResidentialElectricity" =>
    let power := TaxKernel.K.«powerVA».int raw (-1)
    if power <= 0 then none else some (if power <= 6600 then 0 else 1100)
  | .food, "idWhiteCaneSugar" | .financial, "idDepositService"
  | .insurance, "idInsuranceUnderwriting" | .health, "idLicensedMedicalService"
  | .education, "idLicensedStandaloneFormalEducation" => some 0
  | _, _ => none

def idScopedStatute : String := "PMK131/2024arts2-6;PP49/2022arts6(2)(l)/(r),10/11/14/15/16;PMK68/2010arts1-3/7as197/2013;PMK164/2023arts17-21/24; https://www.pajak.go.id/id/peraturan/ob1jjz41VB-131-tahun-2024"

def idLineDate (raw : Lean.Json) (g : CanonGlobal) : String :=
  let date := TaxKernel.K.«date».str raw
  if date == "" then TaxKernel.K.«date».str g.raw else date

def idBasketActive (g : CanonGlobal) : Bool :=
  (consumptionX g).any fun (_,x) => IdGlobal.IdScope.ofText x.sub == .scoped

def idBasketRates (g : CanonGlobal) : List (Option Int) :=
  let raw := TaxKernel.K.«consumption».arr g.raw
  g.consumption.zipIdx.map fun (s,i) =>
    let line := (raw[i]?).getD Lean.Json.null
    if idDate (idLineDate line g) then idRate s.good line (idLineDate line g) else none

def idBasketReady (g : CanonGlobal) : Bool :=
  g.year == 2025 && idDate (TaxKernel.K.«date».str g.raw)
  && (consumptionX g).all (fun (s,x) => s.amount >= 0 && !x.imported)
  && (idBasketRates g).all (·.isSome)

def idBasket (g : CanonGlobal) : List Charge :=
  if g.consumption.isEmpty then [] else
  if !idBasketActive g then [vat.basketCharge g.consumption vatStatute] else
  if !idBasketReady g then [] else
  let due := isum ((g.consumption.zip (idBasketRates g)).map fun (s,r) =>
    let bp := r.getD 0
    divR .down (s.amount*bp) (BP+bp))
  [charge .vat vat.name (isum (g.consumption.map (·.amount))) id (fun _ => due)
    (eventTag := some .basket) (bearer := .consumer) (statute := idScopedStatute)]

def idRegime (g : CanonGlobal) : String := TaxKernel.K.«vatRegime».str (g.raw.getObjValD TaxKernel.K.«company».name)
def idBusinessActive (g : CanonGlobal) : Bool := (idRegime g).startsWith "id"

def idBusinessRates (g : CanonGlobal) : List (Option Int) :=
  let raw := TaxKernel.K.«sales».arr (g.raw.getObjValD TaxKernel.K.«company».name)
  g.company.sales.zipIdx.map fun (s,i) =>
    let line := (raw[i]?).getD Lean.Json.null
    if idDate (idLineDate line g) then idRate s.good line (idLineDate line g) else none

def idBusinessReady (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  let annual := TaxKernel.K.«vatBookYearTaxableTurnover».int co (-1)
  let previous := TaxKernel.K.«vatPreviousBookYearTaxableTurnover».int co (-1)
  g.year == 2025 && idDate (TaxKernel.K.«date».str g.raw)
  && g.company.inputs.isEmpty && TaxKernel.K.«inputVat».int co 0 == 0
  && g.company.sales.all (fun s => s.net >= 0 && !s.exported)
  && (idBusinessRates g).all (·.isSome)
  && (if idRegime g == "idSmallUnregistered2025" then
      annual >= 0 && annual <= 4800000000 && annual >= isum (g.company.sales.map (·.net))
      && previous >= 0 && previous <= 4800000000
      && TaxKernel.K.«vatNoPriorRegistrationLiability».bool co false
      && (idBusinessRates g).all (· == some 1100)
    else idRegime g == "idRegistered2025")

def idBusiness (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.sales.isEmpty then [] else
  if !idBusinessActive g then
    -- clf2 (2026-12-01), both year keys: PMK 197/PMK.03/2013 art. 3(1) "Pengusaha kecil merupakan pengusaha yang selama
    -- 1 (satu) tahun buku melakukan penyerahan ... dengan jumlah peredaran bruto dan/atau penerimaan bruto tidak lebih dari
    -- Rp4.800.000.000,00"; PMK 164/2023 art. 17(1),(3) (registration "paling lambat akhir tahun buku") and art. 18(1)
    -- ("wajib memungut ... mulai Masa Pajak pertama tahun buku berikutnya"): VAT is collected from the book year after the one
    -- in which gross turnover exceeded Rp4.8 bn. Input `vatPreviousBookYearTaxableTurnover` (previous book year): at most
    -- Rp4.8 bn and not `consumptionTaxRegistered` (registration on request or earlier notification, art. 18(2)) -> no VAT due.
    -- Absent input: the earlier path (VAT charged). Conditions: previous-year turnover (input), election (input flag),
    -- an earlier PKP status kept below the limit (input flag consumptionTaxRegistered); turnover aggregation rules not modelled.
    let cj := g.raw.getObjValD TaxKernel.K.«company».name
    let prev := TaxKernel.K.«vatPreviousBookYearTaxableTurnover».int cj (-1)
    if prev ≥ 0 && prev ≤ 4800000000 && !TaxKernel.K.«consumptionTaxRegistered».bool cj false then
      [charge .vat vat.name (isum (g.company.sales.map (·.net))) id (fun _ => 0) (eventTag := some .supplies) (bearer := .consumer)
        (statute := vatStatute ++ "; PMK 197/PMK.03/2013 art. 3(1), PMK 164/2023 art. 17-18 (pengusaha kecil: previous book year turnover not above Rp4.8 bn)")]
    else [vat.businessCharge g.company vatStatute]
  else
  if !idBusinessReady g then [] else
  let due := if idRegime g == "idSmallUnregistered2025" then 0 else
    isum ((g.company.sales.zip (idBusinessRates g)).map fun (s,r) => divR .down (s.net*r.getD 0) BP)
  [charge .vat vat.name (isum (g.company.sales.map (·.net))) id (fun _ => due)
    (eventTag := some .supplies) (bearer := .consumer) (statute := idScopedStatute)]

/-- PMK 160/2023 Lampiran II (MMEA, domestic production), rupiah per litre by strength group: A ≤ 5 %, B 5-20 %, C 20-55 %. -/
def idMmea : List ExciseRule :=
  let r (g : Good) (lo hi rate : Int) (grp : String) : ExciseRule :=
    { good := g, name := s!"Cukai MMEA golongan {grp}", perUnitNum := rate, minAbvBp := lo, maxAbvBp := hi,
      statute := s!"PMK 160 Tahun 2023 Pasal 3 ayat (5), Lampiran II: golongan {grp}, Rp{rate} per liter (produksi dalam negeri)" }
  [.beer, .wine, .spirits].flatMap fun g => [r g (-1) 500 16500 "A", r g 500 2000 42500 "B", r g 2000 5500 101000 "C"]

/-- PMK 97/2024 Lampiran I (domestic), rupiah per stick; `firstOnly` order (named classes first, SKM I last as default). -/
def idTobacco : List ExciseRule :=
  let st (k : String) (r : Int) := s!"UU 11/1995 as amended; PMK 192/PMK.010/2021 as amended by PMK 97 Tahun 2024, Lampiran I: {k}, Rp{r} per batang (from 1 January 2025)"
  let r (sub k : String) (rate : Int) : ExciseRule :=
    { good := .cigarettes, sub := sub, name := s!"Cukai hasil tembakau ({k})", perUnitNum := rate, statute := st k rate }
  [r "SKM-II" "SKM golongan II" 746, r "SPM-I" "SPM golongan I" 1336, r "SPM-II" "SPM golongan II" 794,
   { r "SKT" "SKT/SPT golongan I, HJE above Rp2 170" 483 with minUnitPrice := 2170 },
   { r "SKT" "SKT/SPT golongan I, HJE Rp1 555 to Rp2 170" 378 with minUnitPrice := 1554, maxUnitPrice := 2170 },
   r "SKT-II" "SKT/SPT golongan II" 223, r "SKT-III" "SKT/SPT golongan III" 122,
   r "" "SKM golongan I" 1231]

def families : List Family :=
  [{ name := "5111 PPN; 5121 cukai MMEA and tobacco", id := some IdGlobal.FamilyIds.fam5111Ppn5121CukaiMmeaAndTobacco, covers := [.vat, .excise],
     run := fun _ g _ =>
       idBasket g
       ++ idBusiness g
       ++ exciseRuleCharges idMmea g
       ++ exciseRuleCharges idTobacco g (firstOnly := true) }]

def absent : List Absent :=
  []

def notes : List String := ["ID 5111: UU 7/2021 Pasal 7, 4A, 16B; effective 11 % per PMK 131/2024 (not read)", "ID 5121: PMK 160/2023 Lampiran II (cukai MMEA, domestic rates); tobacco not modelled", "ID 5121: PMK 97/2024 Lampiran I (cukai hasil tembakau, domestic, from 1 Jan 2025)"]

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if idBasketActive g && !g.consumption.isEmpty && !idBasketReady g then
    ["5111 grade C: explicit2025domestic product qualification and valid date required; imports, unknown/mixed qualification unpriced"] else []) ++
  (if idBusinessActive g && g.entity == .company && !g.company.sales.isEmpty && !idBusinessReady g then
    ["5111 grade C: established2025PKP or qualifiedunregistered status, bookyear totals and no earlierregistrationliability required; inputs,exports,unknownstatus and invaliddates unpriced"] else []) ++
  (if idBasketActive g || idBusinessActive g then
    ["5111 explicit domestic VAT only: PMK131art4 special bases/amounts excluded; PPnBM and input-credit eligibility not computed"] else []) ++
  (if g.consumption.any (fun s => s.good == .petrol || s.good == .diesel) then ["PBBKB (regional fuel tax, UU 1/2022) not modelled"] else [])
  ++ (if g.consumption.any (fun s => s.good == .restaurants || s.good == .hotels) then ["PBJT (regional tax on restaurants and hotels, UU 1/2022; DKI Jakarta) not modelled"] else [])
  ++ (if !idBasketActive g && g.consumption.any (fun s => s.good == .food) then ["food taken as basic necessities (PPN facility); processed food is taxable"] else [])
  ++ (if g.consumption.any (fun s => s.good == .beer || s.good == .wine || s.good == .spirits) then ["cukai MMEA at the domestic rates (imports: group B Rp53 000, group C Rp152 000 per litre); a line without a strength falls in group A"] else [])
  ++ (if g.consumption.any (fun s => s.good == .cigarettes) then ["cukai hasil tembakau by producer class: a line without \"sub\" is taken as SKM golongan I; PPN on tobacco products (PPN hasil tembakau) and the regional cigarette tax (pajak rokok, UU 1/2022) are not modelled"] else [])
  ++ (if g.consumption.any (fun s => s.good == .tobaccoOther) then ["cukai on cigars, klobot and cut tobacco (TIS, KLB, CRT per stick or gram) not modelled"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 11100 } == 1100
#guard vat.embedded { good := .restaurants, amount := 11100 } == 0
#guard idMmea.length == 9
#guard (idMmea.find? (fun e => e.good == .spirits && e.minAbvBp < 4000 && 4000 <= e.maxAbvBp)).map (·.perUnitNum) == some 101000
#guard (idMmea.find? (fun e => e.good == .beer && e.minAbvBp < 480 && 480 <= e.maxAbvBp)).map (·.perUnitNum) == some 16500
#guard idTobacco.length == 8
#guard (idTobacco.find? (fun e => e.sub == "")).map (fun e => e.dutyOn { good := .cigarettes, amount := 60000, quantity := 20000 } {}) == some 24620
#guard ((idTobacco.filter (fun e => e.sub == "SKT")).getD 1 default).perUnitNum == 378

end IdGlobal.Consumption


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: Gregorian calendar, 2025 is not a leap year; month lengths 31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31; dates are YYYY-MM-DD as the input schema documents)
#guard (IdGlobal.Consumption.idDate "2025-01-31") && !(IdGlobal.Consumption.idDate "2025-01-32")
#guard (IdGlobal.Consumption.idDate "2025-02-28") && !(IdGlobal.Consumption.idDate "2025-02-29")
#guard (IdGlobal.Consumption.idDate "2025-03-31") && !(IdGlobal.Consumption.idDate "2025-03-32")
#guard (IdGlobal.Consumption.idDate "2025-04-30") && !(IdGlobal.Consumption.idDate "2025-04-31")
#guard (IdGlobal.Consumption.idDate "2025-05-31") && !(IdGlobal.Consumption.idDate "2025-05-32")
#guard (IdGlobal.Consumption.idDate "2025-06-30") && !(IdGlobal.Consumption.idDate "2025-06-31")
#guard (IdGlobal.Consumption.idDate "2025-07-31") && !(IdGlobal.Consumption.idDate "2025-07-32")
#guard (IdGlobal.Consumption.idDate "2025-08-31") && !(IdGlobal.Consumption.idDate "2025-08-32")
#guard (IdGlobal.Consumption.idDate "2025-09-30") && !(IdGlobal.Consumption.idDate "2025-09-31")
#guard (IdGlobal.Consumption.idDate "2025-10-31") && !(IdGlobal.Consumption.idDate "2025-10-32")
#guard (IdGlobal.Consumption.idDate "2025-11-30") && !(IdGlobal.Consumption.idDate "2025-11-31")
#guard (IdGlobal.Consumption.idDate "2025-12-31") && !(IdGlobal.Consumption.idDate "2025-12-32")
-- provenance: property (independent expected value: calendar, there is no month 13 and no day 0)
#guard !(IdGlobal.Consumption.idDate "2025-13-01") && !(IdGlobal.Consumption.idDate "2025-01-00")
-- B1 helper tests: end
