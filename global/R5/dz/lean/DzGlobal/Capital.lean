import TaxKernel.Global
import R5Common
import DzTax.Basic
import TaxKernel.Keys
import TaxKernel.KeyRead
import DzGlobal.ChargeIds

/-!
# Algeria 2025: IRG on capital gains of individuals (1100: real property and company shares)

Source: DGI CIDTA 2025 Arabic edition pp. 23-24 and 32 (`law/dgi_cidta_2025_ar.pdf`; Arabic OCR
`law/dz_cidta25_ar_gains_ocr.txt`, rates checked on the page image), wording from the 2023 French edition:
* art. 77: gains realised outside a business on sales of built or unbuilt immovables and real rights (gifts to
  relatives beyond the second degree and to non-relatives count as sales); art. 77 bis: gains on shares, company
  interests and similar securities sold outside a business;
* art. 78: the gain is the sale price (less duties, taxes and justified costs of the sale) minus the acquisition price
  or construction value, raised by justified costs of acquisition, upkeep and improvement up to 30 % of that price;
  an asset received by gift or inheritance takes its market value at that date;
* art. 79: **5 % a year from the third year of possession, at most 50 %** off the taxable gain;
* art. 79 bis: shares: sale price (or fair value) less acquisition or subscription price;
* art. 80 bis 1 (LF 2022, LF 2025): exempt: sales to end an inherited co-ownership, Mourabaha / Ijara contracts;
* art. 104-5 (last changed by LF 2025 art. 8): (a) property gains **15 %**, final; **50 % less** for the sale of a
  dwelling in a collective or individual building that is the seller's only property and main home; (b) share gains
  **15 %**, final, **5 %** if the gain is reinvested by 31 December of the next year.
Model (households): per disposal of a home, real estate or land: gain = proceeds − cost − costs (costs taken as the
sale and acquisition costs, the latter within 30 % of the cost); abatement 5 % per full year held beyond two, at most
50 %; 15 %; halved for a disposal flagged `mainHome` when the household holds no other home or real estate.
Resident private sales of domestic listed or unlisted equity: art. 104 II.5(b), LF 2025 art. 8, unchanged by
LF 2026 art. 11: « imposition au taux de 15%, libératoire »; « Un taux réduit fixé à 5% est applicable si le
contribuable prend l’engagement de réinvestir ». `qualifiedReinvestmentCommitment` means the prescribed undertaking
is attached to the art. 80(2) return, for full qualifying reinvestment by the statutory deadline. LF 2019 art. 44
(LF 2003 art. 63), renewed by LF 2024 art. 67: « les produits des actions et titres assimilés cotés en bourse »;
« les produits et les plus-values de cession des obligations » is a separate paragraph on qualifying debt.
-/

namespace DzGlobal
open TaxKernel TaxKernel.Global R5Common Lean

/-- art. 79: 5 % per full year from the third year, at most 50 % (bp) -/
def dzAbatementBp (heldMonths : Nat) : Int := min 5000 (500 * max 0 (((heldMonths / 12 : Nat) : Int) - 2))

def dzPropertyGain (d : Disposal) : Int := pos (d.proceeds - d.cost - min d.costs (d.cost * 3 / 10))

def dzSoleHome (g : CanonGlobal) (d : Disposal) : Bool :=
  d.mainHome && !(g.assets.any fun a => a.kind.isRealEstate)

def dzPropertyTax (g : CanonGlobal) (d : Disposal) (b : Int) : Int :=
  let t := b * 1500 / 10000
  if dzSoleHome g d then t / 2 else t

private def dzOptBool (j : Json) (k : String) : Option Bool :=
  match j.getObjVal? k with
  | .ok (.bool b) => some b
  | _ => none

/-- Non-resident household line (`resident: false` on line/household, or every adult `taxResident: false`). -/
def dzNonResidentHousehold (g : CanonGlobal) : Bool :=
  let topRes := dzOptBool g.raw "resident"
  let hhRes := dzOptBool g.household.raw "resident"
  let as := (TaxKernel.K.«adults».arr g.household.raw).toList
  let allAdultsNR := !as.isEmpty && as.all (fun a => dzOptBool a "taxResident" == some false)
  topRes == some false || hhRes == some false || allAdultsNR

private def dzDomesticResidentSale (g : CanonGlobal) (disposal : Disposal) (facts : Json) : Bool :=
  let holder := ((TaxKernel.K.«adults».arr g.household.raw)[disposal.person]?).getD Json.null
  let issuer := TaxKernel.K.«issuerCountry».str facts (TaxKernel.K.«sourceCountry».str facts (TaxKernel.K.«country».str facts "DZ"))
  !dzNonResidentHousehold g && dzOptBool holder "taxResident" != some false && issuer.toUpper == "DZ"

def capital : Family :=
  { name := "1100 الضريبة على الدخل الإجمالي: فوائض القيمة", covers := [.pit],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      g.disposals.zipIdx.filterMap fun (d, i) =>
        let facts := ((TaxKernel.K.«disposals».arr g.raw)[i]?).getD Json.null
        if d.kind.isRealEstate then
          some (charge .pit "IRG: plus-value de cession immobilière" (dzPropertyGain d)
            (fun v => v - v * dzAbatementBp d.heldMonths / 10000) (fun b => dzPropertyTax g d b)
            (event := s!"disposal {i + 1}") (onDisposal := true)
            (statute := "CIDTA art. 77, 78, 79 (5 % a year from the 3rd year, at most 50 %), 104-5-a (15 % final; 50 % less for the only home; LF 2025 art. 8)"))
        else if d.kind.isShares && !TaxKernel.K.«businessAsset».bool facts &&
            (dzDomesticResidentSale g d facts || (d.kind == .unlistedShares && !d.listed)) then
          let qualified := dzDomesticResidentSale g d facts && TaxKernel.K.«qualifiedReinvestmentCommitment».bool facts
          some (charge .pit "IRG: plus-value de cession d'actions" (pos (d.proceeds - d.cost - d.costs)) pos
            (DzTax.shareGainIRG qualified) (event := s!"disposal {i + 1}") (onDisposal := true)
            (statute := "CIDTA arts. 77 bis, 79 bis, 104 II.5(b): 15 % final; 5 % avec engagement de réinvestir (LF 2025 art. 8; LF 2026 art. 11)"))
        else none }

private def dzDisposalUnsupported (g : CanonGlobal) : List String :=
  if g.entity == .company then [] else
  (if g.disposals.zipIdx.any (fun (disposal, index) =>
      let facts := ((TaxKernel.K.«disposals».arr g.raw)[index]?).getD Json.null
      disposal.kind.isShares && (TaxKernel.K.«businessAsset».bool facts ||
        ((disposal.kind == .listedShares || disposal.listed) && !dzDomesticResidentSale g disposal facts))) then
    ["IRG: professional share sales and listed sales outside the domestic resident rule are not assessed by the private share-sale rule"] else []) ++
  (if g.disposals.any (·.kind.isRealEstate) then
    ["IRG on property gains: costs taken within 30 % of the cost (art. 78 caps acquisition and upkeep costs only); 'from the third year' read as 5 % per full year beyond two; a gift or inheritance value replacing the cost must be given as cost; Mourabaha/Ijara and co-ownership exits (art. 80 bis 1) not identified"] else []) ++
  (if g.disposals.zipIdx.any (fun (disposal, index) => disposal.kind.isShares &&
      boolField (((TaxKernel.K.«disposals».arr g.raw)[index]?).getD Json.null) "qualifiedReinvestmentCommitment") then
    ["CIDTA art. 104 II.5(b): subsequent verification of reinvestment and assessment on non-performance are not modelled"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dzAbatementBp 36 == 500 && dzAbatementBp 24 == 0 && dzAbatementBp 240 == 5000

/-!
## Household investment income (dividends and interest, 2025 & 2026)

* **Dividends (`CIDTA arts. 45-48, 104-II-4-a, 104-III, 121`)**:
  - Resident individuals receiving domestic corporate distributions (`arts. 45-48`): `15 % libératoire` in 2025
    (`dgi_cidta_2023_fr.pdf` p. 43; restated *sans changement* by LF 2025 *Loi n° 24-08* art. 8, `F2024084.pdf`),
    reduced to **`10 % libératoire` in 2026** by **LF 2026 (*Loi n° 25-17 du 14 décembre 2025*) art. 11**
    (`F2025088.pdf` p. 28).
  - Non-resident individuals (`art. 104-III`): `15 %` in both 2025 and 2026 (restated *sans changement* in LF 2026 art. 11).
  - Foreign-source dividends received by resident individuals (`arts. 3-1, 85, 87-4, 87-7, 104-I`): included in
    annual global net income at their actual amount and taxed under the progressive `art. 104-I` scale.
* **Interest (`CIDTA arts. 55, 56 bis, 58, 59, 60, 85, 87-4, 87-7, 104-I, 104-II-4-b, 106, 107`)** (unchanged across
  2025 and 2026 by LF 2025 art. 8 and LF 2026 art. 11):
  - **General rule (ordinary `créances, dépôts et cautionnements`, including shareholder/owner loans, bonds, term and
    sight deposits, `art. 55`)**: `10 %` withholding at source when paid in Algeria (`arts. 60, 104-II-4-b` al. 1),
    constituting a tax credit imputed once against the annual IRG assessment *par voie de rôle*
    (`art. 106` al. 1), while the full gross interest enters annual global net income (`arts. 55, 85, 87-4`) under
    the `art. 104-I` progressive scale (`art. 107` preserves the salary abatement via the fictitious pre-abatement
    salary IRG credit).
  - **Qualifying household savings-account exception (`livrets ou comptes d'épargne des particuliers`, `arts. 58,
    104-II-4-b` al. 3, `106` al. 2)**: when stated on the case (`household.savingsAccountInterest` or
    `incomes[i].savingsAccount`), `1 % libératoire` up to `50 000 DA` per taxpayer (excluded from global income under
    `arts. 58, 85` and not creditable under `art. 106` al. 2); any excess above `50 000 DA` bears the `10 %` domestic
    withholding and enters annual global net income under `art. 104-I` with that `10 %` withholding credited once.
-/

private def dzAggPayerNonRes (g : CanonGlobal) (key : String) : Bool :=
  match g.raw.getObjVal? TaxKernel.K.«incomePayers».name with
  | .ok o =>
    match o.getObjVal? key with
    | .ok f => dzOptBool f "payerResident" == some false
    | _ => false
  | _ => false

private def dzAdultShare (n k : Nat) (x : Int) : Int :=
  let v := pos x
  if n >= 2 then (if k == 0 then half1 v else if k == 1 then half2 v else 0)
  else if k == 0 then v else 0

/-- Pre-capital-income annual global net income of adult `k` under CIDTA arts. 66, 73, 85, 87, 104-I, 107. -/
private def dzAdultBaseGlobal (g : CanonGlobal) (n k : Nat) (a : Adult) : Int :=
  let h := g.household
  let w5 := (h.bool? "w5Contrib").getD true
  let taxW := if w5 then pos a.wages - DzTax.cnasWorker a.wages else pos a.wages
  let rentTot := h.rentalIncome + isum ((g.incomes.filter (fun x => x.kind == IncomeKind.rent)).map (·.amount))
  let rShare := dzAdultShare n k rentTot
  let globRent := if rShare > 1800000 then pos rShare - pos rShare * 25 / 100 else 0
  let ordinaryProfit := if g.entity == .household && !dzNonResidentHousehold g && (DzTax.standardIFU h k).isSome then 0 else pos a.selfEmployment
  taxW + pos a.pension + ordinaryProfit + globRent

private def dzForeignDivPerAdult (g : CanonGlobal) (n : Nat) : List Int :=
  let h := g.household
  let js := (TaxKernel.K.«incomes».arr g.raw).toList
  let aggForeign := if dzAggPayerNonRes g "dividends" then pos h.dividends else 0
  (List.range n).map fun k =>
    let recF := isum (g.incomes.zipIdx.filterMap fun ((x, i) : Income × Nat) =>
      if x.kind != IncomeKind.dividend || x.amount <= 0 then none else
      let j := js.getD i Json.null
      if (x.foreign || dzOptBool j "payerResident" == some false) && min x.person (n - 1) == k then some (pos x.amount)
      else none)
    dzAdultShare n k aggForeign + recF

/-- LF 2003 art. 63, LF 2019 art. 44, renewed by LF 2024 art. 67: « les produits des actions et
titres assimilés cotés en bourse », « pour une durée de cinq (5) ans, à compter du 1er janvier 2024 ».
The distribution's assetId identifies its paying security; merely owning a listed share is insufficient. -/
private def dzListedDividend (year : String) (g : CanonGlobal) (person : Nat) (facts : Json) : Bool := Id.run do
  if !(year == "2025" || year == "2026") || g.entity != .household || dzNonResidentHousehold g then return false
  let some holder := (TaxKernel.K.«adults».arr g.household.raw)[person]? | return false
  if dzOptBool holder "taxResident" == some false then return false
  let assetId := TaxKernel.K.«assetId».str facts
  if assetId.isEmpty then return false
  let paidDate := TaxKernel.K.«date».str facts (TaxKernel.K.«date».str g.raw (toString g.year))
  let paidYear := ((paidDate.take 4).toString.toNat?).getD 0
  if paidYear < 2024 || paidYear > 2028 then return false
  let [asset] := (TaxKernel.K.«assets».arr g.raw).toList.filter (fun item => TaxKernel.K.«id».str item == assetId) | return false
  return TaxKernel.K.«kind».str asset == "listedShares" && (TaxKernel.K.«listingCountry».str asset).toUpper == "DZ" &&
    TaxKernel.K.«person».int asset == (person : Int)

/-- Household dividend charges for 2025 (15 % libératoire) and 2026 (10 % libératoire, LF 2026 art. 11). -/
def dzDividendCharges (year : String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let h := g.household
  let n := max 1 h.adults.length
  let js := (TaxKernel.K.«incomes».arr g.raw).toList
  let aggFor := dzAggPayerNonRes g "dividends"
  let aggDom := if aggFor then 0 else pos h.dividends
  let aggFacts := ((g.raw.getObjVal? TaxKernel.K.«incomePayers».name).bind (·.getObjVal? TaxKernel.K.«dividends».name)).toOption.getD Json.null
  let aggExempt := if aggDom > 0 && h.adults.length == 1 && dzListedDividend year g 0 aggFacts then aggDom else 0
  let recDom : List (Int × Int × Int) := g.incomes.zipIdx.filterMap fun ((x, i) : Income × Nat) =>
    if x.kind != IncomeKind.dividend || x.amount <= 0 then none else
    let j := js.getD i Json.null
    if x.foreign || dzOptBool j "payerResident" == some false then none
    else if dzListedDividend year g x.person j then some (0, 0, pos x.amount)
    else some (pos x.amount, pos x.withheld, 0)
  let domBase := aggDom - aggExempt + isum (recDom.map Prod.fst)
  let domExtWht := isum (recDom.map (·.2.1))
  let exemptBase := aggExempt + isum (recDom.map (·.2.2))
  let exemptCh := if exemptBase > 0 then
    [charge .pit "Dividendes d'actions cotées en Algérie (exonérés)" exemptBase (fun _ => 0) id
      (event := "household listed dividends") (statute := "LF 2003 art. 63, LF 2024 art. 67: produits des actions cotées en bourse")]
    else []
  let nr := dzNonResidentHousehold g
  let rateBp : Int := if !nr && year == "2026" then 1000 else 1500
  let domTaxName :=
    if nr then "IRG retenue à la source sur les dividendes (non-résidents, 15 %)"
    else if year == "2026" then "IRG retenue libératoire sur les dividendes (10 %)"
    else "IRG retenue libératoire sur les dividendes (15 %)"
  let domStatute :=
    if nr then "CIDTA art. 104-III (15 %, non-résidents; sans changement LF 2025 art. 8 et LF 2026 art. 11)"
    else if year == "2026" then "CIDTA arts. 45-48, 104-II-4-a (modifié par LF 2026 Loi n° 25-17 art. 11: 10 %, libératoire)"
    else "CIDTA arts. 45-48, 104-II-4-a (15 %, libératoire; LF 2025 Loi n° 24-08 art. 8)"
  let domCh : List Charge :=
    if domBase > 0 then
      let gross := divR .down (domBase * rateBp) 10000
      [charge .pit domTaxName domBase pos (fun _ => gross) (credit := min gross domExtWht) (refundable := false)
        (event := "household dividends") (statute := domStatute)
        (chargeId := if nr then none else some DzGlobal.ChargeIds.DividendFinalWhtResident)]
    else []
  let forCh : List Charge :=
    if nr then [] else
    let adults := if h.adults.isEmpty then [({} : Adult)] else h.adults
    let perAdultFor := dzForeignDivPerAdult g n
    let totFor := isum perAdultFor
    if totFor <= 0 then [] else
    let grossFor := isum ((adults.zipIdx).map fun ((a, k) : Adult × Nat) =>
      let fk := perAdultFor.getD k 0
      if fk <= 0 then 0 else
      let g0 := dzAdultBaseGlobal g n k a
      DzTax.sched.tax Rule.unitDown (g0 + fk) - DzTax.sched.tax Rule.unitDown g0)
    if grossFor > 0 then
      [charge .pit "IRG barème annuel sur dividendes de source étrangère" totFor pos (fun _ => grossFor)
        (event := "household foreign dividends")
        (statute := "CIDTA arts. 3-1, 85, 87-4, 87-7, 104-I (barème annuel IRG)")]
    else []
  domCh ++ exemptCh ++ forCh

private structure DzRecInt where
  amt : Int
  wht : Int
  isFor : Bool
  isSav : Bool

private structure DzIntRow where
  savLib : Int
  tSav1 : Int
  savExt1 : Int
  dom10Base : Int
  wht10Stat : Int
  ext10 : Int
  globInt : Int
  grossRole : Int
  cr10 : Int

private def dzAdultIntRow (g : CanonGlobal) (js : List Json) (n : Nat) (savAggDom ordAggDom ordAggFor : Int)
    (forDivs : List Int) (a : Adult) (k : Nat) : DzIntRow :=
  let recItems : List DzRecInt := g.incomes.zipIdx.filterMap fun ((x, i) : Income × Nat) =>
    if x.kind != IncomeKind.interest || x.amount <= 0 || min x.person (n - 1) != k then none else
    let j := js.getD i Json.null
    let isFor := x.foreign || dzOptBool j "payerResident" == some false
    let isSav := !isFor && TaxKernel.K.«savingsAccount».bool j
    some { amt := pos x.amount, wht := pos x.withheld, isFor, isSav }
  let savK := dzAdultShare n k savAggDom + isum ((recItems.filter (fun r => r.isSav)).map (·.amt))
  let savExtK := isum ((recItems.filter (fun r => r.isSav)).map (·.wht))
  let ordDomK := dzAdultShare n k ordAggDom + isum ((recItems.filter (fun r => !r.isFor && !r.isSav)).map (·.amt))
  let ordExtK := isum ((recItems.filter (fun r => !r.isFor && !r.isSav)).map (·.wht))
  let ordForK := dzAdultShare n k ordAggFor + isum ((recItems.filter (fun r => r.isFor)).map (·.amt))
  let savLib := min 50000 savK
  let savExc := pos (savK - 50000)
  let tSav1 := divR .down (savLib * 100) 10000
  let savExt1 := min tSav1 savExtK
  let savExtRem := pos (savExtK - savExt1)
  let dom10Base := ordDomK + savExc
  let wht10Stat := divR .down (dom10Base * 1000) 10000
  let ext10 := min wht10Stat (ordExtK + savExtRem)
  let globInt := ordDomK + ordForK + savExc
  let g0 := dzAdultBaseGlobal g n k a + forDivs.getD k 0
  let grossRole := if globInt <= 0 then 0 else
    DzTax.sched.tax Rule.unitDown (g0 + globInt) - DzTax.sched.tax Rule.unitDown g0
  let cr10 := min grossRole wht10Stat
  { savLib, tSav1, savExt1, dom10Base, wht10Stat, ext10, globInt, grossRole, cr10 }

/-- Household interest charges (2025 & 2026): ordinary interest assessed under annual IRG (CIDTA arts. 55, 60, 85,
    104-I, 104-II-4-b, 106, 107) crediting 10 % domestic withholding once; confirmed qualifying savings interest
    (`savingsAccountInterest` / `savingsAccount`) taxed 1 % libératoire up to 50,000 DA and assessed above 50,000 DA. -/
private def dzInterestAssessment (g : CanonGlobal) : List Charge × Int :=
  if g.companyOnly then ([], 0) else
  let h := g.household
  let savAggRaw := pos (TaxKernel.K.«savingsAccountInterest».int h.raw (TaxKernel.K.«savingsAccountInterest».int g.raw 0))
  if h.interest <= 0 && savAggRaw == 0 && !(g.incomes.any (fun receipt => receipt.kind == .interest && receipt.amount > 0)) then ([], 0) else
  let n := max 1 h.adults.length
  let adults := if h.adults.isEmpty then [({} : Adult)] else h.adults
  let js := (TaxKernel.K.«incomes».arr g.raw).toList
  let aggFor := dzAggPayerNonRes g "interest"
  let savAggDom := if aggFor then 0 else savAggRaw
  let ordAgg := pos (pos h.interest - savAggRaw)
  let ordAggDom := if aggFor then 0 else ordAgg
  let ordAggFor := if aggFor then pos h.interest else 0
  if dzNonResidentHousehold g then
    let recDomPairs : List (Int × Int) := g.incomes.zipIdx.filterMap fun ((x, i) : Income × Nat) =>
      if x.kind != IncomeKind.interest || x.amount <= 0 then none else
      let j := js.getD i Json.null
      if x.foreign || dzOptBool j "payerResident" == some false then none
      else some (pos x.amount, pos x.withheld)
    let domBase := savAggDom + ordAggDom + isum (recDomPairs.map Prod.fst)
    let domExt := isum (recDomPairs.map Prod.snd)
    if domBase <= 0 then ([], 0) else
    let gross := divR .down (domBase * 1000) 10000
    ([charge .pit "IRG retenue à la source sur revenus des créances et dépôts (non-résidents, 10 %)"
      domBase pos (fun _ => gross) (credit := min gross domExt) (refundable := false)
      (event := "household interest")
      (statute := "CIDTA arts. 55, 60, 104-II-4-b (10 %)")], 0)
  else
    let forDivs := dzForeignDivPerAdult g n
    let rows : List DzIntRow := (adults.zipIdx).map fun ((a, k) : Adult × Nat) =>
      dzAdultIntRow g js n savAggDom ordAggDom ordAggFor forDivs a k
    let savLibTot := isum (rows.map (·.savLib))
    let tSav1Tot := isum (rows.map (·.tSav1))
    let savExt1Tot := isum (rows.map (·.savExt1))
    let dom10BaseTot := isum (rows.map (·.dom10Base))
    let wht10StatTot := isum (rows.map (·.wht10Stat))
    let ext10Tot := isum (rows.map (·.ext10))
    let globIntTot := isum (rows.map (·.globInt))
    let grossRoleTot := isum (rows.map (·.grossRole))
    let cr10Tot := isum (rows.map (·.cr10))
    let chSav :=
      if savLibTot > 0 then
        [charge .pit "IRG retenue libératoire sur les intérêts d'épargne (1 %, ≤ 50 000 DA)"
          savLibTot pos (fun _ => tSav1Tot) (credit := savExt1Tot) (refundable := false)
          (event := "household savings interest")
          (statute := "CIDTA arts. 58, 104-II-4-b (1 %, libératoire sur la fraction ≤ 50 000 DA)")]
      else []
    let chWht10 :=
      if dom10BaseTot > 0 then
        [charge .pit "IRG retenue à la source sur revenus des créances, dépôts et cautionnements (10 %)"
          dom10BaseTot pos (fun _ => wht10StatTot) (credit := ext10Tot) (refundable := false)
          (event := "household interest")
          (statute := "CIDTA arts. 55, 60, 104-II-4-b, 106 (10 %, crédit d'impôt imputable sur l'IRG émis par voie de rôle)")]
      else []
    let chRole :=
      if grossRoleTot > 0 then
        [charge .pit "IRG barème annuel sur revenus des créances et dépôts (sous déduction du crédit d'impôt)"
          globIntTot pos (fun _ => grossRoleTot) (credit := cr10Tot) (refundable := false)
          (event := "household interest")
          (statute := "CIDTA arts. 55, 58, 85, 87-4, 104-I, 106, 107 (barème annuel IRG sous imputation de la retenue de 10 %)")]
      else []
    -- CIDTA art. 106: « un crédit d’impôt d’un montant égal à cette retenue »; only the amount imputed reduces this assessment.
    (chSav ++ chWht10 ++ chRole, wht10StatTot - cr10Tot)

/-- CIDTA art. 55 (1°) (income from claims includes the products of bonds and other negotiable debt securities) and
art. 60 al. 2: « En ce qui concerne les placements à intérêts précomptés, le vendeur est tenu de verser ... un précompte
calculé sur la différence entre le prix de vente et le prix d'achat, au taux de la retenue à la source ». The gain on
a bond disposal stated with `preDiscountedPlacement` true is income from claims: it joins the household's ordinary
interest (10 % withholding credited against the annual scale, arts. 104 II.4.b and 106). Other bond disposals are not
charged here. -/
def dzPrecompte (g : CanonGlobal) : CanonGlobal :=
  let raws := (TaxKernel.K.«disposals».arr g.raw).toList
  let extra := isum (g.disposals.zipIdx.map fun (d, i) =>
    if d.kind == .bonds && TaxKernel.K.«preDiscountedPlacement».bool (raws.getD i Json.null) then pos (d.proceeds - d.cost) else 0)
  if extra <= 0 then g else { g with household := { g.household with interest := pos g.household.interest + extra } }

def dzInterestCharges (_year : String) (g : CanonGlobal) : List Charge :=
  (dzInterestAssessment (dzPrecompte g)).1

def capitalUnsupported (g : CanonGlobal) : List String :=
  let unusedCredit := (dzInterestAssessment (dzPrecompte g)).2
  dzDisposalUnsupported g ++ (if unusedCredit > 0 then
    [s!"CIDTA art. 106 : crédit sur la retenue d'intérêts non imputé dans ce calcul : {unusedCredit} DZD ; remboursement ou report non modélisé."] else [])

private def dzHhProbe (yr : Nat) (wages interest div sav : Int) : CanonGlobal :=
  let base := Json.mkObj [
    ("id", toJson "h"), ("year", toJson yr),
    ("adults", Json.arr #[Json.mkObj [("age", toJson (45 : Int)), ("wages", toJson wages)]]),
    ("married", toJson false), ("children", Json.arr #[]),
    ("interest", toJson interest), ("dividends", toJson div)
  ]
  let hh := if sav > 0 then base.setObjVal! TaxKernel.K.«savingsAccountInterest».name (toJson sav) else base
  let j := Json.mkObj [("id", toJson "h"), ("schema", toJson "global/2.0"), ("entity", toJson "household"), ("year", toJson yr), ("household", hh)]
  match parseGlobal j with | .ok g => g | .error _ => default

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (dzInterestAssessment (dzHhProbe 2025 0 100000 0 0)).2 == 10000
#guard (dzInterestAssessment (dzHhProbe 2026 0 700000 0 0)).2 == 0
#guard (dzInterestAssessment (dzHhProbe 2025 0 50000 0 50000)).2 == 0

-- Dividends: 15 % in 2025 (CIDTA art. 104-II-4-a), 10 % in 2026 (LF 2026 art. 11)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard isum ((dzDividendCharges "2025" (dzHhProbe 2025 0 0 13320000 0)).map (·.due)) == 1998000
#guard isum ((dzDividendCharges "2026" (dzHhProbe 2026 0 0 13320000 0)).map (·.due)) == 1332000
-- Owner-loan / ordinary interest 5,400,000 DA: 540,000 WHT + (1,652,400 role - 540,000 credit) = 1,652,400 DA
#guard (dzInterestCharges "2025" (dzHhProbe 2025 0 5400000 0 0)).map (·.due) == [540000, 1112400]
#guard (dzInterestCharges "2026" (dzHhProbe 2026 0 5400000 0 0)).map (·.due) == [540000, 1112400]
-- Boundary 49,999 / 50,000 / 50,001+ ordinary vs savings with 1,200,000 DA wages (taxableWages 1,092,000 DA, 30 % bracket)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard isum ((dzInterestCharges "2025" (dzHhProbe 2025 1200000 49999 0 0)).map (·.due)) == 14999
#guard isum ((dzInterestCharges "2025" (dzHhProbe 2025 1200000 50000 0 0)).map (·.due)) == 15000
#guard isum ((dzInterestCharges "2025" (dzHhProbe 2025 1200000 50010 0 0)).map (·.due)) == 15003
#guard isum ((dzInterestCharges "2025" (dzHhProbe 2025 1200000 49999 0 49999)).map (·.due)) == 499
#guard isum ((dzInterestCharges "2025" (dzHhProbe 2025 1200000 50000 0 50000)).map (·.due)) == 500
#guard isum ((dzInterestCharges "2025" (dzHhProbe 2025 1200000 50010 0 50010)).map (·.due)) == 503

end DzGlobal
