import RsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# RS 2025 & 2026: 4100 Porez na imovinu (Grad Beograd) & 4400 Porez na prenos apsolutnih prava

## 4100 Porez na imovinu (2025 & 2026, national framework + City of Belgrade municipal rates)
Sources:
* National act: *Zakon o porezima na imovinu* ("Službeni glasnik RS", br. 26/2001 ... 94/2024; official Ministry of Finance
  consolidated DOCX `https://www.mfin.gov.rs/upload/media/bxqPJF_675ab24783517.docx`, SHA-256
  `33faa12af1ea9b1ec02e46eec0018118470337c37651de51d9118bc4d3823a0d`, held in `owners/RS/law/mfin_zpi_94_2024.docx.gz`;
  unchanged in 2025 and 2026):
  - čl. 11 st. 1: statutory ceiling rates: (1) book-keeping taxpayers (companies) up to 0,40 %; (2) non-book-keeping
    taxpayers on land up to 0,30 %; (3) non-book-keeping taxpayers on non-land real estate: up to 0,40 % to 10.000.000 RSD,
    + up to 0,60 % on 10.000.000–25.000.000 RSD, + up to 1,00 % on 25.000.000–50.000.000 RSD, + up to 2,00 % over 50.000.000 RSD.
  - čl. 12 st. 2: exempt when total base of all real estate in the municipality does not exceed 400.000 RSD
    ("kad ukupna osnovica za sve njegove nepokretnosti na toj teritoriji ne prelazi iznos od 400.000 dinara").
  - čl. 13 st. 1: 50 % tax credit, capped at 20.000 RSD, on the dwelling where the taxpayer resides and has registered
    residence ("umanjuje se za 50%, a najviše 20.000 dinara").
* Municipal decision (sub-national level: City of Belgrade / Grad Beograd): *Odluka o visini stope poreza na imovinu*
  ("Službeni list grada Beograda", br. 56/2013 of 29.11.2013, SHA-256 `7e8ebcf1...`; amended 87/2014, 69/2015, 113/2016,
  78/2017, 95/2017 SHA-256 `3eebeb4f...`, 108/2018, 110/2021 SHA-256 `471c5c5f...`, 96/2022 SHA-256 `0a6ee517...`;
  verified on `sllistbeograd.rs` through issue 96/2026 of 23.11.2026 — Član 1 rates unchanged for 2025 and 2026):
  - Član 1 sets the Belgrade rates equal to the statutory ceilings: 0,40 % book-keeping; 0,30 % non-book-keeping land;
    0,40 % / 0,60 % / 1,00 % / 2,00 % progressive for non-book-keeping buildings.
  - Other municipalities: not modelled (emit no charge and an `unsupported` line).

## 4400 Porez na prenos apsolutnih prava (2025 & 2026)
Source: *Zakon o porezima na imovinu* (SG RS 26/2001 ... 94/2024; `mfin_zpi_94_2024.docx.gz`, `rs/law/zpi.txt`).
* čl. 25 st. 1: "Obveznik poreza na prenos apsolutnih prava je prodavac, odnosno prenosilac prava"
* čl. 27 st. 1: "Osnovica poreza na prenos apsolutnih prava je ugovorena cena u trenutku nastanka poreske obaveze, ukoliko nije niža od tržišne vrednosti"
* čl. 30: "Stopa poreza na prenos apsolutnih prava iznosi 2,5%."
-/

namespace RsGlobal.Property
open TaxKernel TaxKernel.Global

/-- Zakon o porezima na imovinu čl. 25 st. 1 (the seller pays), čl. 27 (contract price, not below market value), čl. 30 (2,5 %) -/
def p7prenos (d : Disposal) : Int := if d.kind.isRealEstate then divR .down (250 * pos d.proceeds) 10000 else 0
def p7prenosCharges (ds : List Disposal) : List Charge :=
  (ds.zipIdx.filter fun (d, _) => d.kind.isRealEstate).map fun (d, i) =>
    charge .transactions "Porez na prenos apsolutnih prava" d.proceeds (fun v => v) (fun _ => p7prenos d)
      (event := s!"disposal {i + 1}") (onDisposal := true) (statute := "Zakon o porezima na imovinu čl. 25 st. 1 (the seller pays), čl. 27 (contract price, not below market value), čl. 30 (2,5 %)")

/-- Resolve municipality/region of an asset (asset.region -> company.region -> raw region/municipality). -/
def assetRegion (g : CanonGlobal) (a : Asset) : String :=
  let r1 := a.region.trimAscii.toString
  if r1 != "" then r1
  else
    let r2 := g.company.region.trimAscii.toString
    if r2 != "" then r2
    else
      let r3 := (TaxKernel.K.«region».str g.raw).trimAscii.toString
      if r3 != "" then r3 else (TaxKernel.K.«municipality».str g.raw).trimAscii.toString

/-- City of Belgrade (Grad Beograd) is the modelled reference municipality; empty region defaults to Belgrade. -/
def isBelgrade (r : String) : Bool :=
  let s := r.trimAscii.toString.toLower
  s == "" || s == "belgrade" || s == "beograd" || s == "grad beograd" || s == "rs-00" || s == "rs-bg" || s == "bg"

/-- Assessed value where provided, else market value as proxy (ZPI arts. 5-7). -/
def propBase (a : Asset) : Int :=
  if a.assessed ≥ 0 then pos a.assessed else pos a.value

/-- Progressive schedule for non-book-keeping buildings in Belgrade (ZPI art. 11(1)(3); Sl. list grada Beograda 56/2013 čl. 1). -/
def nonBookBuildingTax (b : Int) : Int :=
  let t1 := min (pos b) 10000000
  let t2 := min (pos (b - 10000000)) 15000000
  let t3 := min (pos (b - 25000000)) 25000000
  let t4 := pos (b - 50000000)
  divR .halfUp (t1 * 40 + t2 * 60 + t3 * 100 + t4 * 200) 10000

/-- Gross property tax on one real-estate asset in City of Belgrade before art. 13(1) home credit. -/
def belgradeGross (isCompany : Bool) (a : Asset) (b : Int) : Int :=
  if isCompany then divR .halfUp (b * 40) 10000
  else if a.kind == .land then divR .halfUp (b * 30) 10000
  else nonBookBuildingTax b

/-- Primary-residence credit (ZPI art. 13(1)): 50 % of assessed tax on `.home`, max 20 000 RSD (non-book-keeping only). -/
def homeCredit (isCompany : Bool) (a : Asset) (gross : Int) : Int :=
  if !isCompany && a.kind == .home then min (divR .down (pos gross) 2) 20000 else 0

def propStatute : String :=
  "Zakon o porezima na imovinu (SG RS 26/2001–94/2024, unchanged 2025–2026) čl. 11, čl. 12 st. 2 (exempt <= 400 000 RSD), čl. 13 st. 1 (50 % home credit, max 20 000 RSD); City of Belgrade Odluka o visini stope poreza na imovinu (Sl. list grada Beograda 56/2013–96/2022, čl. 1)"

/-- 4100 Recurrent property tax charges for City of Belgrade real-estate assets; other municipalities emit no charge. -/
def prop4100Charges (g : CanonGlobal) : List Charge :=
  let indexed := g.assets.zipIdx.filter fun (a, _) => a.kind.isRealEstate && isBelgrade (assetRegion g a)
  if indexed.isEmpty then []
  else
    let totalBase := indexed.foldl (fun acc (a, _) => acc + propBase a) 0
    let smallExempt := totalBase ≤ 400000
    let isCo := g.entity == .company
    -- ZPI art. 13(1): registered primary residence (prebivalište) credit applies to at most one dwelling
    let firstHomeIdx := (indexed.find? fun (a, _) => a.kind == .home).map (·.2)
    indexed.map fun (a, i) =>
      let b := propBase a
      let gross := if smallExempt then 0 else belgradeGross isCo a b
      let cr := if smallExempt || firstHomeIdx != some i then 0 else homeCredit isCo a gross
      charge .propertyRecurrent "Porez na imovinu (Grad Beograd)" b (fun v => if smallExempt then 0 else v)
        (fun _ => gross) (credit := cr) (event := s!"asset {i + 1}") (level := .local) (statute := propStatute)

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "4400 Porez na prenos apsolutnih prava (seller)", covers := [.transactions],
     run := fun args g prev =>
       p7prenosCharges g.disposals },
   { name := "4100 Porez na imovinu (Grad Beograd)", covers := [.propertyRecurrent],
     run := fun args g prev =>
       prop4100Charges g }]

def absent : List Absent :=
  []

def notes : List String :=
  ["RS 4400: Zakon o porezima na imovinu čl. 25, 27, 30, consolidated to Sl. glasnik 94/2024 (A)",
   "RS 4100: Zakon o porezima na imovinu čl. 11–13 (mfin.gov.rs 94/2024, unchanged 2025–2026) + City of Belgrade Odluka o visini stope poreza na imovinu (Sl. list grada Beograda 56/2013–96/2022, čl. 1) (A)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  let reAssets := g.assets.filter (·.kind.isRealEstate)
  let otherRegions := (reAssets.map (assetRegion g)).filter (fun r => !isBelgrade r)
  let unmodelledPlace := otherRegions.map fun r =>
    s!"4100 Porez na imovinu: municipality '{r}' is not modelled (only City of Belgrade, Sl. list grada Beograda 56/2013–96/2022, is modelled); no charge computed"
  let bgAssets := reAssets.filter (fun a => isBelgrade (assetRegion g a))
  let proxyNote :=
    if bgAssets.any (fun a => a.assessed < 0) then
      ["4100 Porez na imovinu (Grad Beograd): assessed municipal base not given; market value used as proxy (ZPI arts. 5–6 zone average price per m² and 0,8 %/yr Belgrade depreciation up to 40 % not independently derived)"]
    else []
  let bgTotal := bgAssets.foldl (fun acc a => acc + propBase a) 0
  let exemptNote :=
    if !bgAssets.isEmpty && bgTotal ≤ 400000 then
      ["4100 Porez na imovinu: art. 12(2) small-base exemption (<= 400 000 RSD) applied; art. 12(4) permanent-rental exclusion (>183 days/yr) not modelled"]
    else []
  let creditNote :=
    if g.entity == .household && bgAssets.any (fun a => a.kind == .home) then
      ["4100 Porez na imovinu: art. 13(1) 50 % primary-residence credit (max 20 000 RSD) applied to home; art. 13(3) 75 % rural >65 credit (<=60 m²) and art. 12(1) special exemptions not modelled"]
    else []
  unmodelledPlace ++ proxyNote ++ exemptNote ++ creditNote
  ++ (if g.disposals.any (·.kind.isRealEstate) then ["4400 prenos: the base is the contract price unless below market value (čl. 27: proceeds stand in); exemptions of čl. 31 (contribution to capital, life-maintenance contracts) and the first-home buyer refund not modelled"] else [])
  ++ (if !g.purchases.isEmpty then ["4400 prenos: the buyer pays nothing (čl. 25 st. 1: the seller is the taxpayer, charged on the household's disposals); used motor vehicles (čl. 23 st. 1 tač. 4a, buyer) not modelled"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard p7prenos { kind := .realEstate, proceeds := 200000, cost := 0 } == 5000
#guard p7prenos { kind := .home, proceeds := 1000000, cost := 900000 } == 25000
#guard p7prenos { kind := .listedShares, proceeds := 200000, cost := 0 } == 0
-- 4100 City of Belgrade guards (ZPI arts. 11–13; Sl. list grada Beograda 56/2013–96/2022)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard nonBookBuildingTax 10000000 == 40000
#guard nonBookBuildingTax 25000000 == 130000
#guard nonBookBuildingTax 50000000 == 380000
#guard nonBookBuildingTax 60000000 == 580000
-- Home credit 50 % capped at 20 000 RSD
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (prop4100Charges { id := "p1", household := { id := "p1" }, assets := [{ kind := .home, value := 5000000, assessed := 5000000 }] }).map (·.due) == [10000]
#guard (prop4100Charges { id := "p2", household := { id := "p2" }, assets := [{ kind := .home, value := 20000000, assessed := 20000000 }] }).map (·.due) == [80000]
-- Non-home real estate, land, company, small-base exemption <= 400 000, unmodelled municipality
#guard (prop4100Charges { id := "p3", household := { id := "p3" }, assets := [{ kind := .realEstate, value := 10000000, assessed := 10000000 }] }).map (·.due) == [40000]
#guard (prop4100Charges { id := "p4", household := { id := "p4" }, assets := [{ kind := .land, value := 2000000, assessed := 2000000 }] }).map (·.due) == [6000]
#guard (prop4100Charges { id := "p5", entity := .company, household := { id := "p5" }, assets := [{ kind := .realEstate, value := 20000000, assessed := 20000000 }] }).map (·.due) == [80000]
#guard (prop4100Charges { id := "p6", household := { id := "p6" }, assets := [{ kind := .home, value := 400000, assessed := 400000 }] }).map (·.due) == [0]
#guard (prop4100Charges { id := "p7", household := { id := "p7" }, assets := [{ kind := .home, value := 5000000, assessed := 5000000, region := "Novi Sad" }] }).map (·.due) == []

-- Multi-home guard (ZPI art. 13(1)): only the first home receives the 50 % (max 20 000 RSD) primary-residence credit
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (prop4100Charges { id := "p8", household := { id := "p8" }, assets := [{ kind := .home, value := 5000000, assessed := 5000000 }, { kind := .home, value := 5000000, assessed := 5000000 }] }).map (·.due) == [10000, 20000]

end RsGlobal.Property
