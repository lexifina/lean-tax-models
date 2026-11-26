import JpGlobal.Pit

/-!
# Japan 2025: inheritance and gift tax (4300)
e-Gov asof 2025-07-01 (`sozokuzei_2025-07-01.xml`).
* 相続税法 art. 15: basic exemption 3,000万 + 600万 × statutory heirs; art. 16 table: ≤ 1,000万 10 %, ≤ 3,000万 15 %, ≤ 5,000万
  20 %, ≤ 1億 30 %, ≤ 2億 40 %, ≤ 3億 45 %, ≤ 6億 50 %, above 55 %. Modelled for one acquirer who is the sole statutory heir
  (exemption 3,600万; the statutory-share computation for several heirs is not modelled).
* art. 21-7 table (gifts, general): ≤ 200万 10 %, ≤ 300万 15 %, ≤ 400万 20 %, ≤ 600万 30 %, ≤ 1,000万 40 %, ≤ 1,500万 45 %,
  ≤ 3,000万 50 %, above 55 %; art. 21-5 basic exemption 60万, 110万 under 租特 art. 70-2-4. The special table for lineal
  descendants aged 18+ (租特 70-2-5): below (FT review).
* **租特 art. 70-2-5 (1)** (e-Gov asof 2025-07-01, `sozeitokubetsu_2025-07-01.xml`, the table read from the XML):
  "平成二十七年一月一日以後に直系尊属からの贈与により財産を取得した者（その年一月一日において十八歳以上の者に限る。）
  のその年中の当該財産に係る贈与税の額は、相続税法第二十一条の七の規定にかかわらず、前条の規定による控除後の課税価格を
  次の表 ...": 二百万円以下 百分の十; 四百万円以下 百分の十五; 六百万円以下 百分の二十; 千万円以下 百分の三十; 千五百万円以下
  百分の四十; 三千万円以下 百分の四十五; 四千五百万円以下 百分の五十; 超 百分の五十五. A gift to a `child` or `grandchild`
  (the donor a lineal ascendant) whose `recipientAge` is 18 or more takes this table after the 110万 of art. 70-2-4;
  the recipient's age is read as the age on 1 January. FT review 2026-11-21.
-/

namespace JpGlobal.Transfers
open TaxKernel TaxKernel.Global

def inh : InheritanceTax :=
  { name := "相続税", classOf := fun _ => 0, exemptRelations := [.charity],
    classes := [{ allowance := 36000000, sched := Schedule.ofList [(0, 1000), (10000000, 1500), (30000000, 2000), (50000000, 3000), (100000000, 4000), (200000000, 4500), (300000000, 5000), (600000000, 5500)] }] }
def gift : InheritanceTax :=
  { name := "贈与税", classOf := fun _ => 0, exemptRelations := [.charity],
    classes := [{ allowance := 1100000, sched := Schedule.ofList [(0, 1000), (2000000, 1500), (3000000, 2000), (4000000, 3000), (6000000, 4000), (10000000, 4500), (15000000, 5000), (30000000, 5500)] }] }
def inhF : Family :=
  { name := "4300 相続税・贈与税", covers := [.estate],
    run := fun _ g _ => inh.charges (g.transfers.filter (·.kind == .inheritance)) "相続税法 arts. 15-16 (sole statutory heir)"
      ++ gift.charges (g.transfers.filter (·.kind == .gift)) "相続税法 arts. 21-5, 21-7; 租特 70-2-4 (一般税率)" }
/-- 租特 art. 70-2-5 (1): gifts from a lineal ascendant to a recipient aged 18+ on 1 January (特例税率). -/
def giftSp : InheritanceTax :=
  { name := "贈与税 (特例税率)", classOf := fun _ => 0, exemptRelations := [.charity],
    classes := [{ allowance := 1100000, sched := Schedule.ofList [(0, 1000), (2000000, 1500), (4000000, 2000), (6000000, 3000), (10000000, 4000), (15000000, 4500), (30000000, 5000), (45000000, 5500)] }] }
def isSpecialGift (t : Transfer) : Bool :=
  t.kind == .gift && (t.relation == .child || t.relation == .grandchild) && decide (18 ≤ t.recipientAge)
/- 2025: art. 18 adds 20 % for siblings, nephews/nieces and other non-first-degree recipients.
Art. 19-2: a sole spouse heir's actual acquisition equals the whole statutory share, so the credit eliminates tax.
Read 2025-07-01 e-Gov text: https://laws.e-gov.go.jp/api/2/law_data/325AC0000000073?asof=2025-07-01&law_full_text_format=xml
NTA Nos. 4157 and 4158 confirm the calculation. One inheritance is read as a sole heir, as in art. 16 above;
the spouse credit assumes the required return/documentation. Grandchild representation/adoption facts are absent:
its art. 18 treatment remains unsupported. Multiple heirs retain the existing statutory-share limitation. -/
/-- Art18, dated2025-07-01 eGovXML; NTA4157 corroborates representation exception:
https://www.nta.go.jp/taxes/shiraberu/taxanswer/sozoku/4157.htm
Explicit complete net estate, one statutory heir and one acquirer are required. A grandchild
may be the representative heir, or a nonrepresentative legatee while the sole child statutory
heir acquires nothing. The latter has the20%addition. Adoption and multiple heirs are not inferred. -/
def statedGrandchild25 (t : Transfer) (raw : Lean.Json) : Bool :=
  t.relation == .grandchild && intField raw "inheritanceStatutoryHeirCount" (-1) == 1 &&
    intField raw "inheritanceWholeEstateValue" (-1) == pos t.statutoryValue &&
    boolField raw "inheritanceSoleAcquirer" &&
    (strField raw "inheritanceGrandchildStatus" == "representation" ||
     strField raw "inheritanceGrandchildStatus" == "bequest_nonrepresentative")

/-- National Tax General Rules Act118(1),119(1), dated2025-07-01 text:
https://laws.e-gov.go.jp/api/2/law_data/337AC0000000066?asof=2025-07-01&law_full_text_format=xml
The NTA inheritance estimator independently confirms1000yen taxable-base and100yen
final-tax truncation for an adult child acquiring the complete cash estate. Other heirs,
prior gifts, valuation relief and additional credits retain the existing limited interface. -/
def statedChildCash25 (t : Transfer) (raw : Lean.Json) : Bool :=
  t.relation == .child && decide (20 ≤ t.recipientAge) &&
    strField raw "assetKind" == "deposits" &&
    intField raw "inheritanceStatutoryHeirCount" (-1) == 1 &&
    intField raw "inheritanceWholeEstateValue" (-1) == pos t.statutoryValue &&
    boolField raw "inheritanceSoleAcquirer" &&
    (arrField raw "prior").isEmpty && intField raw "debts" 0 == 0

/- InheritanceAct15/16/17, dated2025-07-01 officialtext:
https://laws.e-gov.go.jp/api/2/law_data/325AC0000000073?asof=2025-07-01&law_full_text_format=xml
Explicittwo/three/fourstatutorychildheirs, withoneadultchildactuallyacquiringtheentirecashestate,
no debts/priors/othercredits. Art15 givesonewholeestateallowance30000000+6000000perlegalheir;
Art16 usesstatutoryequalchildshares; Art17 assigns100%ofaggregatetax tosoleactualacquirer.
NTA independently suppliesliteralsozokuzeiSogaku, notsumofroundedindividualestimatetaxes.
GeneralAct118/119 truncation. Otheractualacquisitionpatterns andheirs remainunsupported. -/
def statedChildHeirs25 (t : Transfer) (raw : Lean.Json) : Bool :=
  let n := intField raw "inheritanceStatutoryHeirCount" (-1)
  t.relation == .child && decide (20 ≤ t.recipientAge) &&
    (n == 2 || n == 3 || n == 4) &&
    intField raw "inheritanceStatutoryChildHeirCount" (-1) == n &&
    strField raw "assetKind" == "deposits" && t.prior.isEmpty &&
    intField raw "debts" 0 == 0 &&
    intField raw "inheritanceWholeEstateValue" (-1) == pos t.statutoryValue &&
    boolField raw "inheritanceSoleAcquirer" && boolField raw "inheritanceNoAdditionalCredits"

def childHeirsBase25 (whole n : Int) : Int :=
  (pos (whole - 30000000 - 6000000 * n) / 1000) * 1000

def childHeirsTax25 (t : Transfer) (raw : Lean.Json) : Int :=
  let n := intField raw "inheritanceStatutoryHeirCount"
  let base := childHeirsBase25 t.statutoryValue n
  let legalShare := ((base / n) / 1000) * 1000
  let amount := divR .down ((inh.classFor t).ticks legalShare * n) BP
  (amount / 100) * 100

def soleInheritanceTax25 (t : Transfer) (raw : Lean.Json := Lean.Json.null) : Int :=
  if t.relation == .spouse || t.relation == .charity then 0 else
  if statedChildHeirs25 t raw then childHeirsTax25 t raw else
  let statedCash := statedChildCash25 t raw
  let rawBase := inh.taxableOf t t.statutoryValue
  let base := if statedCash then (rawBase / 1000) * 1000 else rawBase
  let ticks := (inh.classFor t).ticks base
  let add := if statedGrandchild25 t raw then
    strField raw "inheritanceGrandchildStatus" == "bequest_nonrepresentative"
    else !(t.relation == .child || t.relation == .parent || t.relation == .grandchild)
  let amount := divR .down (ticks * (if add then 12000 else 10000)) (BP * BP)
  if statedCash then (amount / 100) * 100 else amount

def inheritanceCharges (g : CanonGlobal) : List Charge :=
  let indexed := g.transfers.zipIdx.filter (fun (t, _) => t.kind == .inheritance)
  let ts := indexed.map (·.1)
  -- f29 parity correction (2026-11-26): the 2025 rule (ot3) was not on the 2026 key. 相続税法 15条 ("三千万円と六百万円に
  -- 当該被相続人の相続人の数を乗じて算出した金額との合計額"), 16条 (the rate table, 10 % to 55 %) and 18条 ("その百分の二十に相当する
  -- 金額を加算した金額") as returned by the e-Gov API on 2026-11-26 (lawId 325AC0000000073) are the text of the 2025 rule.
  if (g.year != 2025 && g.year != 2026) || ts.length != 1 then
    inh.charges ts "相続税法 arts. 15-16 (sole statutory heir; several heirs unsupported)"
  else ts.zipIdx.map fun (t, i) =>
    let raw := (arrField g.raw "transfers").getD ((indexed.getD i (t, 0)).2) Lean.Json.null
    let statedHeirs := statedChildHeirs25 t raw
    charge .estate "相続税" t.statutoryValue
      (fun v => if statedHeirs then childHeirsBase25 v (intField raw "inheritanceStatutoryHeirCount") else inh.taxableOf t v)
      (fun _ => soleInheritanceTax25 t raw) (event := s!"inheritance {i + 1}")
      (statute := if statedHeirs then "相続税法 arts15-17, statedall-childstatutoryheirs/soleactualacquirer; 国税通則法118/119, 2025-07-01" else "相続税法 arts. 15-16, 18 (20 % addition), 19-2 (sole spouse heir credit; valid claim assumed), 2025-07-01")

/-! ## One complete 2025 annual gift assessment with two statutory donor categories
Read dated e-Gov2025-07-01: SpecialMeasures70-2-4 (annualJPY1100000),
70-2-5(1)/(3)/(4) (adultlinealcategory, gross-valueproportionalannualtax, validclaim/documents),
InheritanceAct21-7 (ordinarytable), GeneralTaxAct118/119 (base1000/tax100 truncation).
https://laws.e-gov.go.jp/api/2/law_data/332AC0000000026?asof=2025-07-01&law_full_text_format=xml
https://laws.e-gov.go.jp/api/2/law_data/325AC0000000073?asof=2025-07-01&law_full_text_format=xml
https://laws.e-gov.go.jp/api/2/law_data/337AC0000000066?asof=2025-07-01&law_full_text_format=xml
The NTA2025guide35/36 independently prints both quicktables and the same annualproportions:
https://www.nta.go.jp/taxes/tetsuzuki/shinsei/shinkoku/zoyo/tebiki2025/pdf/020.pdf
The one transfer is a complete annual assessment, not a claim that one donor supplied all value.
jpAnnualGeneralGiftValue/jpAnnualSpecialGiftValue give statutory category values; age is January1.
No other gifts, exclusions, spouse/home/business relief, foreign credits, settlement elections,
valuation adjustments, or relationship change during the year. Eligibility and claim documents asserted.
Existing individual-transfer behaviour is retained unless every complete-annual fact is given.
-/
def annualMixedGiftFacts25 (g : CanonGlobal) : Bool :=
  g.year == 2025 && g.entity == .household && g.transfers.length == 1 &&
  g.assets.isEmpty && g.purchases.isEmpty &&
  strField g.raw "eventDate" == "2025-12-31" &&
  boolField g.raw "jpAnnualCalendarGiftFactsComplete" &&
  boolField g.raw "jpAllGiftsSameRecipientConfirmed" &&
  boolField g.raw "jpRecipientAgeOnJanuary1Confirmed" &&
  boolField g.raw "jpGiftLinealRelationshipAtAcquisitionConfirmed" &&
  boolField g.raw "jpGiftCalendarYear2025Confirmed" &&
  boolField g.raw "jpNoOtherGiftsReliefsOrCreditsConfirmed" &&
  boolField g.raw "jpNoGiftSettlementElectionConfirmed" &&
  boolField g.raw "jpGiftValuationsConfirmed" &&
  boolField g.raw "jpSpecialGiftValidClaimAndDocumentsConfirmed" &&
  ["spouse", "sibling", "unrelated"].contains (strField g.raw "jpAnnualGeneralDonorCategoryRelation") &&
  intField g.raw "jpAnnualGeneralGiftValue" > 0 && intField g.raw "jpAnnualSpecialGiftValue" > 0 &&
  g.transfers.all (fun t => t.kind == .gift && isSpecialGift t && t.person == 0 &&
    t.prior.isEmpty && t.homeValue == 0 && t.businessValue == 0 &&
    t.statutoryValue == intField g.raw "jpAnnualGeneralGiftValue" + intField g.raw "jpAnnualSpecialGiftValue")

def annualMixedGiftBase25 (g : CanonGlobal) : Int :=
  (pos (intField g.raw "jpAnnualGeneralGiftValue" + intField g.raw "jpAnnualSpecialGiftValue" - 1100000) / 1000) * 1000

def annualMixedGiftDue25 (g : CanonGlobal) (t : Transfer) : Int :=
  let generalValue := intField g.raw "jpAnnualGeneralGiftValue"
  let specialValue := intField g.raw "jpAnnualSpecialGiftValue"
  let base := annualMixedGiftBase25 g
  let ticks := (gift.classFor t).ticks base * generalValue + (giftSp.classFor t).ticks base * specialValue
  divR .down ticks ((generalValue + specialValue) * BP * 100) * 100

def annualMixedGiftCharges25 (g : CanonGlobal) : List Charge :=
  g.transfers.map fun t =>
    charge .estate "贈与税 (暦年課税)" t.statutoryValue
      (fun _ => annualMixedGiftBase25 g) (fun _ => annualMixedGiftDue25 g t)
      (event := "gift annual2025")
      (statute := "租税特別措置法70-2-4,70-2-5(3)/(4);相続税法21-7;国税通則法118/119;2025completeannualgeneral/specialgiftcategoryvalues,adultJan1recipient,validclaim/documents,nootherreliefs/elections")

def inhF2 : Family :=
  { name := "4300 相続税・贈与税", covers := [.estate],
    run := fun _ g _ => if annualMixedGiftFacts25 g then annualMixedGiftCharges25 g else inheritanceCharges g
      ++ gift.charges (g.transfers.filter (fun t => t.kind == .gift && !isSpecialGift t)) "相続税法 arts. 21-5, 21-7; 租特 70-2-4 (一般税率)"
      ++ giftSp.charges (g.transfers.filter isSpecialGift) "相続税法 art. 21-5; 租特 70-2-4, 70-2-5 (1) (特例税率: 直系尊属からの贈与, 18歳以上)" }

def families : List Family := [inhF2]

def absent : List Absent :=
  [{ oecd := .wealth, why := "No net wealth tax in Japan (the 1950 富裕税 was repealed in 1953)" }]

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  let existing : List String :=
    (if (g.year == 2025 || g.year == 2026) && g.transfers.zipIdx.any (fun (t, i) => t.kind == .inheritance &&
        statedGrandchild25 t ((arrField g.raw "transfers").getD i Lean.Json.null)) then
      ["inheritance tax: stated one statutory heir and single acquirer; grandchild representation/nonrepresentative bequest art18 applied; adoption, several heirs/acquirers, site relief and other credits require further facts"] else
    (if g.transfers.any (fun t => t.kind == .inheritance) then ["inheritance tax assumes one sole statutory heir; sole spouse credit assumes a valid art19-2 claim on2025/2026; art18 addition applies onbothkeys; statedgrandchild status resolves representation/nonrepresentative bequest only; adoption, multiple actualacquirers, small-site relief andothercredits require furtherfacts"] else []))
    ++ (if g.transfers.any (fun t => t.kind == .gift && (t.relation == .child || t.relation == .grandchild)) then ["相続時精算課税 not modelled; 租特 70-2-5 read with recipientAge as the age on 1 January"] else [])
    ++ (if g.transfers.any isSpecialGift && g.transfers.any (fun t => t.kind == .gift && !isSpecialGift t) then ["special and general gifts in one year: the 租特 70-2-5 (3) apportionment is not modelled (each gift on its own table)"] else [])

  if (g.year == 2025 || g.year == 2026) && (g.transfers.filter (·.kind == .inheritance)).length == 1 &&
    g.transfers.zipIdx.any (fun (t, i) => t.kind == .inheritance &&
      statedChildHeirs25 t ((arrField g.raw "transfers").getD i Lean.Json.null)) then
    ["inheritance tax: statedtwo/three/fourlegalchildheirs, soleactualadultchildacquirer, completenetcashestate andnoadditionalcredits; wholeestateallowance andstatutoryshares applied; otherassets/actualacquisitions/heirs/priors/credits require furtherfacts"] ++ existing.filter (fun s => !(s.startsWith "inheritance tax"))
  else if annualMixedGiftFacts25 g then ["JP2025gift: one complete annual assessment, explicit general/special category values, January1 age and valid claim/documents; annual exemption once, gross-value apportionment,1000base/100tax truncation; no other gifts/reliefs, relationship changes, foreign credits or settlement election"] ++ existing
  else existing

#guard inh.tax { kind := .inheritance, value := 100000000, relation := .child } == 12200000
#guard gift.tax { kind := .gift, value := 3100000, relation := .unrelated } == 200000
#guard giftSp.tax { kind := .gift, value := 5000000, relation := .child, recipientAge := 30 } == 485000
#guard gift.tax { kind := .gift, value := 5000000, relation := .sibling } == 530000
#guard isSpecialGift { kind := .gift, value := 5000000, relation := .child, recipientAge := 17 } == false
#guard isSpecialGift { kind := .gift, value := 5000000, relation := .grandchild, recipientAge := 18 } == true
#guard giftSp.tax { kind := .gift, value := 46100000, relation := .child } == 18350000

-- NTA 4157: a sole sibling heir has a 20 % addition; NTA 4158: a sole spouse's full legal share is relieved.
#guard soleInheritanceTax25 { kind := .inheritance, value := 100000000, relation := .sibling } == 14640000
#guard soleInheritanceTax25 { kind := .inheritance, value := 100000000, relation := .child } == 12200000
#guard soleInheritanceTax25 { kind := .inheritance, value := 200000000, relation := .spouse } == 0

end JpGlobal.Transfers
