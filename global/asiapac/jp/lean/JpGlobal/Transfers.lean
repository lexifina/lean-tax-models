import JpGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
import JpGlobal.FamilyIds

/-!
# Japan 2025: inheritance and gift tax (4300)
e-Gov asof 2025-07-01 (`sozokuzei_2025-07-01.xml`).
* 相続税法 art. 15: basic exemption 3,000万 + 600万 × statutory heirs; art. 16 table: ≤ 1,000万 10 %, ≤ 3,000万 15 %, ≤ 5,000万
  20 %, ≤ 1億 30 %, ≤ 2億 40 %, ≤ 3億 45 %, ≤ 6億 50 %, above 55 %. Modelled for one acquirer who is the sole statutory heir
  (exemption 3,600万; the statutory-share computation for several heirs is not modelled).
* art. 21-7 table (gifts, general): ≤ 200万 10 %, ≤ 300万 15 %, ≤ 400万 20 %, ≤ 600万 30 %, ≤ 1,000万 40 %, ≤ 1,500万 45 %,
  ≤ 3,000万 50 %, above 55 %; art. 21-5 basic exemption 60万, 110万 under 租特 art. 70-2-4. The special table for lineal
  descendants aged 18+ (租特 70-2-5): below (FT review, second pass).
* **租特 art. 70-2-5 (1)** (e-Gov asof 2025-07-01, `sozeitokubetsu_2025-07-01.xml`, the table read from the XML):
  "平成二十七年一月一日以後に直系尊属からの贈与により財産を取得した者（その年一月一日において十八歳以上の者に限る。）
  のその年中の当該財産に係る贈与税の額は、相続税法第二十一条の七の規定にかかわらず、前条の規定による控除後の課税価格を
  次の表 ...": 二百万円以下 百分の十; 四百万円以下 百分の十五; 六百万円以下 百分の二十; 千万円以下 百分の三十; 千五百万円以下
  百分の四十; 三千万円以下 百分の四十五; 四千五百万円以下 百分の五十; 超 百分の五十五. A gift to a `child` or `grandchild`
  (the donor a lineal ascendant) whose `recipientAge` is 18 or more takes this table after the 110万 of art. 70-2-4;
  the recipient's age is read as the age on 1 January. FT review 2026-11-21 (second pass).
-/

namespace JpGlobal.Transfers
open TaxKernel TaxKernel.Global

def inh : InheritanceTax :=
  { name := "相続税", classOf := fun _ => 0, exemptRelations := [.charity],
    classes := [{ allowance := 36000000, sched := Schedule.ofList [(0, 1000), (10000000, 1500), (30000000, 2000), (50000000, 3000), (100000000, 4000), (200000000, 4500), (300000000, 5000), (600000000, 5500)] }] }

-- provenance: property (well-formedness of the parameter record)
theorem inh_valid : TaxKernel.Global.InheritanceTax.wf inh = true := by decide
def gift : InheritanceTax :=
  { name := "贈与税", classOf := fun _ => 0, exemptRelations := [.charity],
    classes := [{ allowance := 1100000, sched := Schedule.ofList [(0, 1000), (2000000, 1500), (3000000, 2000), (4000000, 3000), (6000000, 4000), (10000000, 4500), (15000000, 5000), (30000000, 5500)] }] }

-- provenance: property (well-formedness of the parameter record)
theorem gift_valid : TaxKernel.Global.InheritanceTax.wf gift = true := by decide
def inhF : Family :=
  { name := "4300 相続税・贈与税", id := some JpGlobal.FamilyIds.fam4300, covers := [.estate],
    run := fun _ g _ => inh.charges (g.transfers.filter (·.kind == .inheritance)) "相続税法 arts. 15-16 (sole statutory heir)"
      ++ gift.charges (g.transfers.filter (·.kind == .gift)) "相続税法 arts. 21-5, 21-7; 租特 70-2-4 (一般税率)" }
/-- 租特 art. 70-2-5 (1): gifts from a lineal ascendant to a recipient aged 18+ on 1 January (特例税率). -/
def giftSp : InheritanceTax :=
  { name := "贈与税 (特例税率)", classOf := fun _ => 0, exemptRelations := [.charity],
    classes := [{ allowance := 1100000, sched := Schedule.ofList [(0, 1000), (2000000, 1500), (4000000, 2000), (6000000, 3000), (10000000, 4000), (15000000, 4500), (30000000, 5000), (45000000, 5500)] }] }

-- provenance: property (well-formedness of the parameter record)
theorem giftSp_valid : TaxKernel.Global.InheritanceTax.wf giftSp = true := by decide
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
  t.relation == .grandchild && TaxKernel.K.«inheritanceStatutoryHeirCount».int raw (-1) == 1 &&
    TaxKernel.K.«inheritanceWholeEstateValue».int raw (-1) == pos t.statutoryValue &&
    TaxKernel.K.«inheritanceSoleAcquirer».bool raw &&
    (TaxKernel.K.«inheritanceGrandchildStatus».str raw == "representation" ||
     TaxKernel.K.«inheritanceGrandchildStatus».str raw == "bequest_nonrepresentative")

/-- National Tax General Rules Act118(1),119(1), dated2025-07-01 text:
https://laws.e-gov.go.jp/api/2/law_data/337AC0000000066?asof=2025-07-01&law_full_text_format=xml
The NTA inheritance estimator independently confirms1000yen taxable-base and100yen
final-tax truncation for an adult child acquiring the complete cash estate. Other heirs,
prior gifts, valuation relief and additional credits retain the existing limited interface. -/
def statedChildCash25 (t : Transfer) (raw : Lean.Json) : Bool :=
  t.relation == .child && decide (20 ≤ t.recipientAge) &&
    TaxKernel.K.«assetKind».str raw == "deposits" &&
    TaxKernel.K.«inheritanceStatutoryHeirCount».int raw (-1) == 1 &&
    TaxKernel.K.«inheritanceWholeEstateValue».int raw (-1) == pos t.statutoryValue &&
    TaxKernel.K.«inheritanceSoleAcquirer».bool raw &&
    (TaxKernel.K.«prior».arr raw).isEmpty && TaxKernel.K.«debts».int raw 0 == 0

/- InheritanceAct15/16/17, dated2025-07-01 officialtext:
https://laws.e-gov.go.jp/api/2/law_data/325AC0000000073?asof=2025-07-01&law_full_text_format=xml
Explicittwo/three/fourstatutorychildheirs, withoneadultchildactuallyacquiringtheentirecashestate,
no debts/priors/othercredits. Art15 givesonewholeestateallowance30000000+6000000perlegalheir;
Art16 usesstatutoryequalchildshares; Art17 assigns100%ofaggregatetax tosoleactualacquirer.
NTA independently suppliesliteralsozokuzeiSogaku, notsumofroundedindividualestimatetaxes.
GeneralAct118/119 truncation. Otheractualacquisitionpatterns andheirs remainunsupported. -/
def statedChildHeirs25 (t : Transfer) (raw : Lean.Json) : Bool :=
  let n := TaxKernel.K.«inheritanceStatutoryHeirCount».int raw (-1)
  t.relation == .child && decide (20 ≤ t.recipientAge) &&
    (n == 2 || n == 3 || n == 4) &&
    TaxKernel.K.«inheritanceStatutoryChildHeirCount».int raw (-1) == n &&
    TaxKernel.K.«assetKind».str raw == "deposits" && t.prior.isEmpty &&
    TaxKernel.K.«debts».int raw 0 == 0 &&
    TaxKernel.K.«inheritanceWholeEstateValue».int raw (-1) == pos t.statutoryValue &&
    TaxKernel.K.«inheritanceSoleAcquirer».bool raw && TaxKernel.K.«inheritanceNoAdditionalCredits».bool raw

def childHeirsBase25 (whole n : Int) : Int :=
  (pos (whole - 30000000 - 6000000 * n) / 1000) * 1000

def childHeirsTax25 (t : Transfer) (raw : Lean.Json) : Int :=
  let n := TaxKernel.K.«inheritanceStatutoryHeirCount».int raw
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
    TaxKernel.K.«inheritanceGrandchildStatus».str raw == "bequest_nonrepresentative"
    else !(t.relation == .child || t.relation == .parent || t.relation == .grandchild)
  let amount := divR .down (ticks * (if add then 12000 else 10000)) (BP * BP)
  if statedCash then (amount / 100) * 100 else amount

/- Both-year national InheritanceAct15-17 and CivilAct900(4): one complete
cash estate, two/three/four ordinary child heirs, one acquisition per child.
Original Japanese, dated official URLs/hashes and all conditions:
owners/JP/LAW_CHILD_ESTATE.md. Final scope and absence of adjustments/credits
are supplied facts; they are not inferred from values or child ages. -/
def childEstatePrice (t : Transfer) : Int := (pos t.statutoryValue / 1000) * 1000

def childEstateFacts (g : CanonGlobal) : Bool :=
  let records := (TaxKernel.K.«transfers».arr g.raw).toList
  let n := g.transfers.length
  let first := records.headD Lean.Json.null
  let whole := TaxKernel.K.«inheritanceWholeEstateValue».int first (-1)
  let group := TaxKernel.K.«inheritanceEstateGroup».str first
  let ids := records.map (fun r => TaxKernel.K.«inheritanceRecipientId».str r)
  let hasAnyId := ids.any (fun s => !s.isEmpty)
  let singleAcquirer := (g.transfers.filter (fun t => t.statutoryValue > 0)).length == 1
  let confirmedNotFalse := match g.raw.getObjValAs? Bool "jpOrdinaryChildEstateConfirmed" with | .ok false => false | _ => true
  (g.year == 2025 || g.year == 2026) && g.entity == .household &&
    (n == 2 || n == 3 || n == 4) && records.length == n &&
    confirmedNotFalse &&
    !group.isEmpty && whole > 0 &&
    (!hasAnyId || (ids.all (fun s => !s.isEmpty) && ids.eraseDups.length == n)) &&
    g.transfers.foldl (fun acc t => acc + t.statutoryValue) 0 == whole &&
    (g.transfers.zip records).all (fun (t, r) =>
      t.kind == .inheritance && t.relation == .child && t.recipientAge >= 20 &&
      t.statutoryValue >= 0 && TaxKernel.K.«assetKind».str r == "deposits" &&
      t.prior.isEmpty && TaxKernel.K.«debts».int r (-1) == 0 &&
      t.homeValue == 0 && t.businessValue == 0 &&
      TaxKernel.K.«inheritanceWholeEstateValue».int r (-1) == whole &&
      TaxKernel.K.«inheritanceStatutoryHeirCount».int r (-1) == Int.ofNat n &&
      TaxKernel.K.«inheritanceStatutoryChildHeirCount».int r (-1) == Int.ofNat n &&
      TaxKernel.K.«inheritanceEstateGroup».str r == group &&
      TaxKernel.K.«inheritanceCompleteCashEstate».bool r &&
      TaxKernel.K.«inheritanceAllAcquisitionsRepresented».bool r &&
      (match r.getObjValAs? Bool "inheritanceNoAdditionalCredits" with | .ok false => false | _ => true) &&
      (r.getObjValAs? Bool "inheritanceSoleAcquirer").isOk &&
      TaxKernel.K.«inheritanceSoleAcquirer».bool r == singleAcquirer)

def childEstateWholePrice (g : CanonGlobal) : Int :=
  g.transfers.foldl (fun acc t => acc + childEstatePrice t) 0

def childEstateTotalTax (g : CanonGlobal) : Int :=
  let n := Int.ofNat g.transfers.length
  let remainder := pos (childEstateWholePrice g - 30000000 - 6000000 * n)
  let legalShare := ((remainder / n) / 1000) * 1000
  let representative := g.transfers.headD default
  divR .down ((inh.classFor representative).ticks legalShare * n) BP

def childEstateCharges (g : CanonGlobal) : List Charge :=
  let wholePrice := childEstateWholePrice g
  let totalTax := childEstateTotalTax g
  g.transfers.zipIdx.map fun (t, i) =>
    charge .estate "相続税" t.statutoryValue
      (fun _ => childEstatePrice t)
      (fun _ => if wholePrice <= 0 then 0 else
        divR .down (totalTax * childEstatePrice t) (wholePrice * 100) * 100)
      (event := s!"inheritance {i + 1}")
      (statute := s!"相続税法15-17;民法900(4);国税通則法118/119;{g.year},completeordinarychildcashestate,actualacquisitionallocation,noadjustmentsorcredits")


def inheritanceCharges (g : CanonGlobal) : List Charge :=
  let indexed := g.transfers.zipIdx.filter (fun (t, _) => t.kind == .inheritance)
  let ts := indexed.map (·.1)
  -- f29 parity correction (2026-11-26): the 2025 rule (ot3) was not on the 2026 key. 相続税法 15条 ("三千万円と六百万円に
  -- 当該被相続人の相続人の数を乗じて算出した金額との合計額"), 16条 (the rate table, 10 % to 55 %) and 18条 ("その百分の二十に相当する
  -- 金額を加算した金額") as returned by the e-Gov API on 2026-11-26 (lawId 325AC0000000073) are the text of the 2025 rule.
  if childEstateFacts g then childEstateCharges g else
  if (g.year != 2025 && g.year != 2026) || ts.length != 1 then
    inh.charges ts "相続税法 arts. 15-16 (sole statutory heir; several heirs unsupported)"
  else ts.zipIdx.map fun (t, i) =>
    let raw := (TaxKernel.K.«transfers».arr g.raw).getD ((indexed.getD i (t, 0)).2) Lean.Json.null
    let statedHeirs := statedChildHeirs25 t raw
    charge .estate "相続税" t.statutoryValue
      (fun v => if statedHeirs then childHeirsBase25 v (TaxKernel.K.«inheritanceStatutoryHeirCount».int raw) else inh.taxableOf t v)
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
/-- Both2025/2026: read SpecialMeasures70-2-4,70-2-5(1),(3)-(4), InheritanceAct21-7,
and GeneralTaxAct118/119 in the official dated sources (owners/JP/LAW_MIXED_GIFT2026.md).
Year-specific finalannual date/certificate; all existing completeness/eligibility guards retained. -/
def annualMixedGiftFacts25 (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) && g.entity == .household && g.transfers.length == 1 &&
  g.assets.isEmpty && g.purchases.isEmpty &&
  TaxKernel.K.«eventDate».str g.raw == s!"{g.year}-12-31" &&
  TaxKernel.K.«jpAnnualCalendarGiftFactsComplete».bool g.raw &&
  TaxKernel.K.«jpAllGiftsSameRecipientConfirmed».bool g.raw &&
  TaxKernel.K.«jpRecipientAgeOnJanuary1Confirmed».bool g.raw &&
  TaxKernel.K.«jpGiftLinealRelationshipAtAcquisitionConfirmed».bool g.raw &&
  (if g.year == 2026 then TaxKernel.K.«jpGiftCalendarYear2026Confirmed».bool g.raw else TaxKernel.K.«jpGiftCalendarYear2025Confirmed».bool g.raw) &&
  TaxKernel.K.«jpNoOtherGiftsReliefsOrCreditsConfirmed».bool g.raw &&
  TaxKernel.K.«jpNoGiftSettlementElectionConfirmed».bool g.raw &&
  TaxKernel.K.«jpGiftValuationsConfirmed».bool g.raw &&
  TaxKernel.K.«jpSpecialGiftValidClaimAndDocumentsConfirmed».bool g.raw &&
  ["spouse", "sibling", "unrelated"].contains (TaxKernel.K.«jpAnnualGeneralDonorCategoryRelation».str g.raw) &&
  TaxKernel.K.«jpAnnualGeneralGiftValue».int g.raw > 0 && TaxKernel.K.«jpAnnualSpecialGiftValue».int g.raw > 0 &&
  g.transfers.all (fun t => t.kind == .gift && isSpecialGift t && t.person == 0 &&
    t.prior.isEmpty && t.homeValue == 0 && t.businessValue == 0 &&
    t.statutoryValue == TaxKernel.K.«jpAnnualGeneralGiftValue».int g.raw + TaxKernel.K.«jpAnnualSpecialGiftValue».int g.raw)

def annualMixedGiftBase25 (g : CanonGlobal) : Int :=
  (pos (TaxKernel.K.«jpAnnualGeneralGiftValue».int g.raw + TaxKernel.K.«jpAnnualSpecialGiftValue».int g.raw - 1100000) / 1000) * 1000

def annualMixedGiftDue25 (g : CanonGlobal) (t : Transfer) : Int :=
  let generalValue := TaxKernel.K.«jpAnnualGeneralGiftValue».int g.raw
  let specialValue := TaxKernel.K.«jpAnnualSpecialGiftValue».int g.raw
  let base := annualMixedGiftBase25 g
  let ticks := (gift.classFor t).ticks base * generalValue + (giftSp.classFor t).ticks base * specialValue
  divR .down ticks ((generalValue + specialValue) * BP * 100) * 100

def annualMixedGiftCharges25 (g : CanonGlobal) : List Charge :=
  g.transfers.map fun t =>
    charge .estate "贈与税 (暦年課税)" t.statutoryValue
      (fun _ => annualMixedGiftBase25 g) (fun _ => annualMixedGiftDue25 g t)
      (event := s!"gift annual{g.year}")
      (statute := s!"租税特別措置法70-2-4,70-2-5(3)/(4);相続税法21-7;国税通則法118/119;{g.year}completeannualgeneral/specialgiftcategoryvalues,adultJan1recipient,validclaim/documents,nootherreliefs/elections")

/- Both-year SpecialMeasures70-2-4/70-2-5(3)-(4), InheritanceAct21-7,
GeneralTaxAct118/119: complete same-recipient annual gift records are one
assessment. Original words, source versions/hashes and conditions are recorded
in owners/JP/LAW_GIFT_RECORDS.md. No new tariff or allowance is introduced. -/
def annualGiftRecordDate25 (year : Int) (raw : Lean.Json) : Bool :=
  let date := TaxKernel.K.«date».str raw
  if (raw.getObjVal? TaxKernel.K.«date».name).isOk && !(raw.getObjValAs? String "date").isOk then false else
  if date.isEmpty then true else
  let parts := date.splitOn "-"
  let y := (parts[0]?.getD "").toNat?.getD 0
  let m := (parts[1]?.getD "").toNat?.getD 0
  let d := (parts[2]?.getD "").toNat?.getD 0
  let days : List Nat := [31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]
  (year == 2025 || year == 2026) && date.length == 10 && parts.length == 3 &&
    y == year.toNat && m >= 1 && m <= 12 && d >= 1 &&
    d <= days.getD (m - 1) 0

def annualGiftRecordGeneral25 (g : CanonGlobal) : Int :=
  (g.transfers.filter fun t => !isSpecialGift t).foldl
    (fun total t => total + t.statutoryValue) 0

def annualGiftRecordSpecial25 (g : CanonGlobal) : Int :=
  (g.transfers.filter isSpecialGift).foldl
    (fun total t => total + t.statutoryValue) 0

def annualGiftRecordAggregate25 (g : CanonGlobal) : CanonGlobal :=
  let general := annualGiftRecordGeneral25 g
  let special := annualGiftRecordSpecial25 g
  let ordinary := (g.transfers.find? fun t => !isSpecialGift t).getD default
  let recipient := (g.transfers.find? isSpecialGift).getD default
  let relation := match ordinary.relation with
    | .spouse => "spouse" | .sibling => "sibling" | _ => "unrelated"
  let combined : Transfer := { recipient with value := general + special, assessed := general + special }
  let modified := ((g.raw.setObjVal! TaxKernel.K.«jpAnnualGeneralGiftValue».name (Lean.toJson general)).setObjVal!
    TaxKernel.K.«jpAnnualSpecialGiftValue».name (Lean.toJson special)).setObjVal!
    TaxKernel.K.«jpAnnualGeneralDonorCategoryRelation».name (Lean.toJson relation)
  { g with transfers := [combined], raw := modified }

def annualGiftRecordDeclaredValue25 (raw : Lean.Json) (key : String) (value : Int) : Bool :=
  if (raw.getObjVal? key).isOk then
    (raw.getObjValAs? Int key).toOption == some value
  else true

def annualGiftRecordsFacts25 (g : CanonGlobal) : Bool :=
  let raw := (TaxKernel.K.«transfers».arr g.raw).toList
  let age := ((g.transfers.find? isSpecialGift).getD default).recipientAge
  g.transfers.length >= 2 && raw.length == g.transfers.length &&
    g.transfers.all (fun t => t.kind == .gift && t.statutoryValue > 0 &&
      t.person == 0 && t.recipientAge == age && t.prior.isEmpty &&
      t.homeValue == 0 && t.businessValue == 0 &&
      ([Relation.spouse, .sibling, .unrelated, .child, .grandchild].contains t.relation)) &&
    raw.all (fun t => TaxKernel.K.«kind».str t == "gift" &&
      (["spouse", "sibling", "unrelated", "child", "grandchild"].contains (TaxKernel.K.«relation».str t)) &&
      annualGiftRecordDeclaredValue25 t "person" 0 &&
      annualGiftRecordDate25 g.year t) &&
    annualGiftRecordDeclaredValue25 g.raw "jpAnnualGeneralGiftValue" (annualGiftRecordGeneral25 g) &&
    annualGiftRecordDeclaredValue25 g.raw "jpAnnualSpecialGiftValue" (annualGiftRecordSpecial25 g) &&
    annualMixedGiftFacts25 (annualGiftRecordAggregate25 g)


/-- 相続税法21-2(1),21-7; 租特70-2-4; 国税通則法118,119:
ordinary unrelated gifts acquired by the same resident recipient in the same
calendar year form one assessment per recipient. Missing person is unambiguous
only for a one-adult household. Other categories and reliefs are not assessed here. -/
def annualUnrelatedGiftRecords (g : CanonGlobal) : Bool :=
  let raw := (TaxKernel.K.«transfers».arr g.raw).toList
  let adults := TaxKernel.K.«adults».arr g.household.raw
  (g.year == 2025 || g.year == 2026) && g.entity == .household &&
    !g.transfers.isEmpty && g.assets.isEmpty && g.purchases.isEmpty && raw.length == g.transfers.length &&
    ["jpNoOtherGiftsReliefsOrCreditsConfirmed", "jpNoGiftSettlementElectionConfirmed"].all (fun key =>
      !(g.raw.getObjVal? key).isOk || (g.raw.getObjValAs? Bool key).toOption == some true) &&
    annualGiftRecordDeclaredValue25 g.raw "jpAnnualSpecialGiftValue" 0 &&
    annualGiftRecordDeclaredValue25 g.raw "jpAnnualGeneralGiftValue" (annualGiftRecordGeneral25 g) &&
    (g.transfers.zip raw).all (fun (transfer, record) =>
      let adult := adults.getD transfer.person Lean.Json.null
      transfer.person < adults.size &&
      (!(adult.getObjVal? TaxKernel.K.«taxResident».name).isOk || (adult.getObjValAs? Bool "taxResident").toOption == some true) &&
      (adults.size == 1 || (record.getObjVal? TaxKernel.K.«person».name).isOk) &&
      annualGiftRecordDeclaredValue25 record "person" transfer.person &&
      transfer.kind == .gift && transfer.relation == .unrelated && transfer.statutoryValue > 0 &&
      transfer.prior.isEmpty && transfer.homeValue == 0 && transfer.businessValue == 0 &&
      TaxKernel.K.«kind».str record == "gift" && TaxKernel.K.«relation».str record == "unrelated" &&
      annualGiftRecordDate25 g.year record && annualGiftRecordDeclaredValue25 record "year" g.year &&
      ["foreignAsset", "educationTrust", "weddingTrust"].all (fun key =>
        !(record.getObjVal? key).isOk || (record.getObjValAs? Bool key).toOption == some false))

def annualUnrelatedGiftCharges (g : CanonGlobal) : List Charge :=
  -- 相続税法21-2(1),21-7; 租特70-2-4: sum within the year for each actual recipient before the allowance and tariff.
  (g.transfers.map (·.person)).eraseDups.map fun recipient =>
    let records := g.transfers.filter (·.person == recipient)
    let total := records.foldl (fun value transfer => value + transfer.statutoryValue) 0
    let taxable := (pos (total - 1100000) / 1000) * 1000
    let due := divR .down ((gift.classFor (records.headD default)).ticks taxable) (BP * 100) * 100
    charge .estate "贈与税 (暦年課税, 一般)" total (fun _ => taxable) (fun _ => due)
      (event := s!"recipient {recipient + 1} annual {g.year}")
      (statute := "相続税法21-2(1),21-7;租税特別措置法70-2-4;国税通則法118,119;同年同一受贈者の一般贈与")


/-- model review, 2 Dec 2026 (X-7cf0a10b). 相続税法 第21条の2 第1項 (the gift tax base is the total of the property a person
acquired by gift «その年中において»), 第21条の5 (one 基礎控除 from that base; 租特 第70条の2の4: 110万円), 第21条の7 and
租特 第70条の2の5 (the tariff on the base after the deduction): the gifts one donee receives in the year are one base,
whoever the donors are. `transfers[].person` is the member of the household who receives the gift, so records with the
same `person` are added before the deduction and the tariff (records with earlier-year `prior`, a home or a business
part stay apart). The general-rate and the special-rate gifts are each added among themselves; a donee with both kinds
is prorated only on the stated facts above (租特 第70条の2の5 第3項). -/
def mergeByRecipient (ts : List Transfer) : List Transfer :=
  let plainP (t : Transfer) : Bool := t.prior.isEmpty && t.homeValue == 0 && t.businessValue == 0
  let plain := ts.filter plainP
  ((plain.map (·.person)).eraseDups.filterMap fun p =>
    match plain.filter (·.person == p) with
    | [] => none
    | [t] => some t
    | t :: more =>
      let tot := (t :: more).foldl (fun s x => s + x.statutoryValue) 0
      some { t with value := tot, assessed := tot }) ++ ts.filter (fun t => !plainP t)

def inhF2 : Family :=
  { name := "4300 相続税・贈与税", id := some JpGlobal.FamilyIds.fam4300, covers := [.estate],
    run := fun _ g _ => if annualGiftRecordsFacts25 g then
      annualMixedGiftCharges25 (annualGiftRecordAggregate25 g)
      else if annualMixedGiftFacts25 g then annualMixedGiftCharges25 g
      else if annualUnrelatedGiftRecords g then annualUnrelatedGiftCharges g else inheritanceCharges g
      ++ gift.charges (mergeByRecipient (g.transfers.filter (fun t => t.kind == .gift && !isSpecialGift t))) "相続税法 arts. 21-2 (1), 21-5, 21-7; 租特 70-2-4 (一般税率; 同年同一受贈者の贈与は合算)"
      ++ giftSp.charges (mergeByRecipient (g.transfers.filter isSpecialGift)) "相続税法 arts. 21-2 (1), 21-5; 租特 70-2-4, 70-2-5 (1) (特例税率: 直系尊属からの贈与, 18歳以上; 同年同一受贈者の贈与は合算)" }

def families : List Family := [inhF2]

def absent : List Absent :=
  [{ oecd := .wealth, why := "No net wealth tax in Japan (the 1950 富裕税 was repealed in 1953); grade B" }]

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  let existing : List String :=
    (if (g.year == 2025 || g.year == 2026) && g.transfers.zipIdx.any (fun (t, i) => t.kind == .inheritance &&
        statedGrandchild25 t ((TaxKernel.K.«transfers».arr g.raw).getD i Lean.Json.null)) then
      ["inheritance tax: stated one statutory heir and single acquirer; grandchild representation/nonrepresentative bequest art18 applied; adoption, several heirs/acquirers, site relief and other credits require further facts"] else
    (if g.transfers.any (fun t => t.kind == .inheritance) then ["inheritance tax assumes one sole statutory heir; sole spouse credit assumes a valid art19-2 claim on2025/2026; art18 addition applies onbothkeys; statedgrandchild status resolves representation/nonrepresentative bequest only; adoption, multiple actualacquirers, small-site relief andothercredits require furtherfacts"] else []))
    ++ (if g.transfers.any (fun t => t.kind == .gift && (t.relation == .child || t.relation == .grandchild)) then ["相続時精算課税 not modelled; 租特 70-2-5 read with recipientAge as the age on 1 January"] else [])
    ++ (if g.transfers.any isSpecialGift && g.transfers.any (fun t => t.kind == .gift && !isSpecialGift t) then ["special and general gifts in one year: the 租特 70-2-5 (3) apportionment is not modelled (each gift on its own table)"] else [])

  if childEstateFacts g then ["Inheritance tax: one complete ordinary child cash estate (相続税法 arts. 15-17; 民法 art. 900(4); 国税通則法 arts. 118-119); statutory equal child shares determine total tax, allocated to the stated actual taxable acquisitions. Assumes unlimited liability scope (art. 2(1)) and no disability/successive-inheritance/foreign tax credits (arts. 19-4, 20, 20-2), prior gifts, or special reliefs unless stated."] ++ existing.filter (fun s => !(s.startsWith "inheritance tax")) else
  if (g.year == 2025 || g.year == 2026) && (g.transfers.filter (·.kind == .inheritance)).length == 1 &&
    g.transfers.zipIdx.any (fun (t, i) => t.kind == .inheritance &&
      statedChildHeirs25 t ((TaxKernel.K.«transfers».arr g.raw).getD i Lean.Json.null)) then
    ["inheritance tax: statedtwo/three/fourlegalchildheirs, soleactualadultchildacquirer, completenetcashestate andnoadditionalcredits; wholeestateallowance andstatutoryshares applied; otherassets/actualacquisitions/heirs/priors/credits require furtherfacts"] ++ existing.filter (fun s => !(s.startsWith "inheritance tax"))
  else if annualGiftRecordsFacts25 g then
    [s!"JP{g.year}gift: complete same-recipient annual records, one annual exemption and general/special category apportionment; final age, acquisition relationship, valuations, claim/documents and absence of other gifts/reliefs/credits/elections confirmed. Missing or inconsistent facts require further records."] ++
      existing.filter (fun s => !(s.startsWith "special and general gifts in one year"))
  else if annualMixedGiftFacts25 g then [s!"JP{g.year}gift: one complete annual assessment, explicit general/special category values, January1 age and valid claim/documents; annual exemption once, gross-value apportionment,1000base/100tax truncation; no other gifts/reliefs, relationship changes, foreign credits or settlement election"] ++ existing
  else existing

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard inh.tax { kind := .inheritance, value := 100000000, relation := .child } == 12200000
#guard gift.tax { kind := .gift, value := 3100000, relation := .unrelated } == 200000
#guard giftSp.tax { kind := .gift, value := 5000000, relation := .child, recipientAge := 30 } == 485000
#guard gift.tax { kind := .gift, value := 5000000, relation := .sibling } == 530000
#guard isSpecialGift { kind := .gift, value := 5000000, relation := .child, recipientAge := 17 } == false
#guard isSpecialGift { kind := .gift, value := 5000000, relation := .grandchild, recipientAge := 18 } == true
#guard giftSp.tax { kind := .gift, value := 46100000, relation := .child } == 18350000

-- NTA 4157: a sole sibling heir has a 20 % addition; NTA 4158: a sole spouse's full legal share is relieved.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard soleInheritanceTax25 { kind := .inheritance, value := 100000000, relation := .sibling } == 14640000
#guard soleInheritanceTax25 { kind := .inheritance, value := 100000000, relation := .child } == 12200000
#guard soleInheritanceTax25 { kind := .inheritance, value := 200000000, relation := .spouse } == 0

end JpGlobal.Transfers
