import TjGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Tajikistan 2025: withholding taxes on dividends and interest of individuals (1100, final)

Tax Code (2021), edition of 14 May 2025 (`world/B05-former-ussr/tj/law/tc_en_20250514.txt`, Tajik original governs):
* **art. 237 (1)**: dividends paid by resident enterprises are subject to withholding tax at 12 % (Law No. 2159 of 15 Apr
  2025); (2) taxed dividends are not included in the recipient's gross income: final.
* **art. 238 (1)**: interest paid by a resident or a permanent establishment, Tajik source, 12 %; (3) not included in an
  individual's gross income: final; (2) interest paid to resident credit institutions is not subject (not a household case).
A separate personal home sale uses TC arts. 183(3), 189(1)(11), 213-215 (May 2025, December 2025 and June 2026 official editions). Before two years the ordinary gain is taxed at 15%; from the anniversary the disposal must affirm the private-property exemption. The legacy PIT already treats aggregate capital gains separately.
-/

namespace TjGlobal.Capital
open TaxKernel TaxKernel.Global

def fam0 : Family :=
  { name := "1100 capital income (final/schedular)", covers := [.pit],
    run := fun _ g _ => if g.entity == .company then [] else
      ((g.incomes.zipIdx.filter fun (i, _) => i.kind == .dividend && !i.foreign).map fun (i, k) =>
        charge .pit "Withholding tax on dividends (12 %, final)" i.amount pos (fun b => divR .down (TjTax.divRate * b) BP) (event := s!"income {k + 1}") (level := .central) (statute := "Tax Code 2021 art. 237 (1), (2)"))
      ++ ((g.incomes.zipIdx.filter fun (i, _) => i.kind == .interest && !i.foreign).map fun (i, k) =>
        charge .pit "Withholding tax on interest (12 %, final)" i.amount pos (fun b => divR .down (TjTax.intRate * b) BP) (event := s!"income {k + 1}") (level := .central) (statute := "Tax Code 2021 art. 238 (1), (3)")) }

/-- art. 189(1)(11): a home held "на камтар аз 2 сол" (not less than 2 years); dates are yyyymmdd numbers, so two
years are 2 x 10 000. -/
def holdTwoYears : Nat := 2 * 10000
/-- art. 189(1)(3)(а): gifts exempt up to "100 нишондиҳанда барои ҳисобҳо дар як сол". -/
def giftCapIndicators : Int := 100
-- provenance: statute (Tax Code ed. 17.06.2026, exchange/law/TJ/tj_tc_20260617_tj.pdf sha256 871545b22cff88c9; in force 2026): art. 189(1)(11) "на камтар аз 2 сол"; art. 189(1)(3)(а) "аз 100 нишондиҳанда барои ҳисобҳо дар як сол зиёд набошад"
theorem anchor_capital_limits : holdTwoYears = 2 * 10000 ∧ giftCapIndicators = 100 := by decide

private def saleDay (value : Lean.Json) : Option Nat := do
  let text ← value.getStr?.toOption
  let [years, months, days] := text.splitOn "-" | none
  guard (years.length == 4 && months.length == 2 && days.length == 2)
  let year ← years.toNat?
  let month ← months.toNat?
  let day ← days.toNat?
  let leap := year % 4 == 0 && (year % 100 != 0 || year % 400 == 0)
  let limit := [31, if leap then 29 else 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31].getD (month - 1) 0
  guard (year > 0 && month > 0 && month <= 12 && day > 0 && day <= limit)
  return year * 10000 + month * 100 + day

private def ordinaryResident (record : Lean.Json) : Bool :=
  ["resident", "taxResident"].all (fun key => [Lean.Json.null, .bool true].contains (record.getObjValD key)) &&
  ["country", "residenceCountry"].all (fun key => [Lean.Json.null, .str "TJ"].contains (record.getObjValD key)) &&
  ["nonResident", "foreign"].all (fun key => [Lean.Json.null, .bool false].contains (record.getObjValD key))

private def ordinaryFields (record : Lean.Json) (allowed : List String) : Bool :=
  match record.getObj? with
  | .error _ => false
  | .ok fields => fields.toList.all fun (key, value) => allowed.contains key ||
      [Lean.Json.null, .num 0, .bool false, .arr #[], Lean.Json.mkObj []].contains value

private def hasForeignPortfolio (g : CanonGlobal) : Bool :=
  g.entity == .household && g.incomes.any fun item =>
    item.foreign && item.amount != 0 && [IncomeKind.interest, .dividend].contains item.kind

private def portfolioBases (g : CanonGlobal) : Option (List (Nat × Int)) := do
  guard (hasForeignPortfolio g && ordinaryResident g.raw && ordinaryResident g.household.raw)
  let residenceKeys := ["country", "residenceCountry", "resident", "taxResident"]
  guard (ordinaryFields g.raw (["id", "schema", "entity", "year", "household", "incomes", "consumption", "vehicles"] ++ residenceKeys))
  guard (ordinaryFields g.household.raw (["id", "year", "adults", "children", "married", "sector"] ++ residenceKeys))
  let records := (TaxKernel.K.«incomes».arr g.raw).toList
  let adults := TaxKernel.K.«adults».arr g.household.raw
  let allocated ← records.mapM fun record => do
    guard (ordinaryFields record ["kind", "amount", "person", "foreign", "payer", "payerResident", "sourceCountry"])
    guard (["interest", "dividend", "dividends"].contains (TaxKernel.K.«kind».str record) && record.getObjValD TaxKernel.K.«foreign».name == .bool true)
    guard ([Lean.Json.null, .bool false].contains (record.getObjValD TaxKernel.K.«payerResident».name))
    guard (record.getObjValD TaxKernel.K.«withheld».name == .null || record.getObjValD TaxKernel.K.«withheld».name == .num 0)
    let source := (TaxKernel.K.«sourceCountry».str record).toUpper
    guard (record.getObjValD TaxKernel.K.«sourceCountry».name == .null || (source.length == 2 && source.toList.all Char.isUpper && source != "TJ"))
    let amount ← (record.getObjValD TaxKernel.K.«amount».name).getInt?.toOption
    guard (amount >= 0)
    let person ← if record.getObjValD TaxKernel.K.«person».name == .null then some 0 else (record.getObjValD TaxKernel.K.«person».name).getNat?.toOption
    let adult ← adults[person]?
    guard (ordinaryResident adult && ordinaryFields adult (["age", "nationality", "residence"] ++ residenceKeys))
    guard (adult.getObjValD TaxKernel.K.«residence».name == .null || (TaxKernel.K.«residence».str adult).toUpper == "TJ")
    return (person, amount)
  return ((List.range adults.size).map fun person => (person, sumInts ((allocated.filter fun item => item.1 == person).map (·.2)))).filter (fun item => item.2 > 0)

def portfolioReview (g : CanonGlobal) : Bool :=
  hasForeignPortfolio g && (portfolioBases g).isNone

def portfolioFamily : Family :=
  { name := "1100 annual foreign portfolio income", covers := [.pit], run := fun _ g _ =>
      ((portfolioBases g).getD []).map fun (person, amount) =>
        charge .pit "Resident tax on foreign portfolio income" amount pos (TjTax.pct TjTax.otherRate)
          (event := s!"adult {person + 1} foreign portfolio") (level := .central)
          (statute := "TC 181(2), 183(3) бо меъёри 15 фоиз, 187(1), 219-221: ordinary resident single-rate foreign interest and dividends, no foreign deductions or credit claimed") }

def hasPrivateShares (g : CanonGlobal) : Bool :=
  g.entity == .household && g.disposals.any (fun item => item.kind == .unlistedShares)

private def shareBases (g : CanonGlobal) : Option (List (Nat × Int)) := do
  guard (hasPrivateShares g && ordinaryResident g.raw && ordinaryResident g.household.raw)
  let residenceKeys := ["country", "residenceCountry", "resident", "taxResident"]
  guard (ordinaryFields g.raw (["id", "schema", "entity", "year", "household", "disposals", "consumption", "vehicles"] ++ residenceKeys))
  guard (ordinaryFields g.household.raw (["id", "year", "adults", "children", "married", "sector"] ++ residenceKeys))
  let adults := TaxKernel.K.«adults».arr g.household.raw
  let records := (TaxKernel.K.«disposals».arr g.raw).toList
  let sales ← records.mapM fun record => do
    let fields ← record.getObj?.toOption
    let allowed := ["kind", "proceeds", "cost", "costs", "person", "listed", "stakeBp", "acquiredBy", "acquired", "acquisitionDate", "date", "heldMonths", "incomeTaxExempt"]
    guard (fields.toList.all fun field => allowed.contains field.1)
    guard (TaxKernel.K.«kind».str record == "unlistedShares" && TaxKernel.K.«acquiredBy».str record == "purchase")
    guard ([Lean.Json.null, .bool false].contains (record.getObjValD TaxKernel.K.«listed».name) && [Lean.Json.null, .bool false].contains (record.getObjValD TaxKernel.K.«incomeTaxExempt».name))
    guard ([Lean.Json.null, .num 0].contains (record.getObjValD TaxKernel.K.«costs».name) && [Lean.Json.null, .num 0, .num 10000].contains (record.getObjValD TaxKernel.K.«stakeBp».name))
    let first := record.getObjValD TaxKernel.K.«acquired».name
    let second := record.getObjValD TaxKernel.K.«acquisitionDate».name
    guard (first == .null || second == .null || first == second)
    let acquired ← saleDay (if first == .null then second else first)
    let sold ← saleDay (record.getObjValD TaxKernel.K.«date».name)
    guard (acquired < sold && sold / 10000 == g.year && sold >= 20250514 && sold <= 20261231)
    let months := (sold / 10000 - acquired / 10000) * 12 + sold / 100 % 100 - acquired / 100 % 100 - (if sold % 100 < acquired % 100 then 1 else 0)
    guard (record.getObjValD TaxKernel.K.«heldMonths».name == .null || (record.getObjValD TaxKernel.K.«heldMonths».name).getNat?.toOption == some months)
    let proceeds ← (record.getObjValD TaxKernel.K.«proceeds».name).getInt?.toOption
    let cost ← (record.getObjValD TaxKernel.K.«cost».name).getInt?.toOption
    guard (proceeds > 0 && cost > 0)
    let person ← if record.getObjValD TaxKernel.K.«person».name == .null then some 0 else (record.getObjValD TaxKernel.K.«person».name).getNat?.toOption
    let adult ← adults[person]?
    -- Tax Code art. 183 (3): income outside employment is taxed at 15 % whatever the person's wages, so an adult
    -- with wages, business income or a pension is assessed on the share gain as well (3 Dec 2026)
    guard (ordinaryResident adult && ordinaryFields adult (["age", "nationality", "residence", "wages", "selfEmployment", "pension"] ++ residenceKeys))
    guard (adult.getObjValD TaxKernel.K.«residence».name == .null || (TaxKernel.K.«residence».str adult).toUpper == "TJ")
    return (person, proceeds - cost)
  return (sales.map Prod.fst).eraseDups.map fun person => (person, sumInts ((sales.filter (fun sale => sale.1 == person)).map Prod.snd))

def shareReview (g : CanonGlobal) : Bool := hasPrivateShares g && (shareBases g).isNone

def shareLoss (g : CanonGlobal) : Bool := ((shareBases g).getD []).any (fun item => item.2 < 0)

def privateShareFamily : Family :=
  { name := "1100 annual private share sales", covers := [.pit], run := fun _ g _ =>
      ((shareBases g).getD []).map fun (person, gain) =>
        charge .pit "Resident tax on private share sales" gain pos (TjTax.pct TjTax.otherRate)
          (event := s!"adult {person + 1} private shares") (level := .central)
          (statute := "TC 183(3) бо меъёри 15 фоиз, 189(1)(12)(в), 197(2)-(3), 213-215, 366(8): ordinary private purchased shares; current-year gains and losses of the same taxpayer") }

def homeSale (g : CanonGlobal) : Option (Int × Bool) := do
  guard (g.entity == .household && g.household.capitalGains == 0 && ordinaryResident g.raw && ordinaryResident g.household.raw)
  let [record] := (TaxKernel.K.«disposals».arr g.raw).toList | none
  let fields ← record.getObj?.toOption
  let allowed := ["kind", "proceeds", "cost", "costs", "person", "mainHome", "heldMonths", "acquiredBy", "acquired", "acquisitionDate", "date", "incomeTaxExempt", "stakeBp", "listed"]
  guard (fields.toList.all fun field => allowed.contains field.1)
  guard (TaxKernel.K.«kind».str record == "home" && TaxKernel.K.«acquiredBy».str record == "purchase")
  guard ([Lean.Json.null, .num 0].contains (record.getObjValD TaxKernel.K.«costs».name))
  guard ([Lean.Json.null, .num 0].contains (record.getObjValD TaxKernel.K.«stakeBp».name) && [Lean.Json.null, .bool false].contains (record.getObjValD TaxKernel.K.«listed».name))
  guard ([Lean.Json.null, .bool true, .bool false].contains (record.getObjValD TaxKernel.K.«mainHome».name))
  let person ← if record.getObjValD TaxKernel.K.«person».name == .null then some 0 else (record.getObjValD TaxKernel.K.«person».name).getNat?.toOption
  let adult ← (TaxKernel.K.«adults».arr g.household.raw)[person]?
  guard (ordinaryResident adult && TaxKernel.K.«selfEmployment».int adult == 0)
  guard (adult.getObjValD TaxKernel.K.«residence».name == .null || (TaxKernel.K.«residence».str adult).toUpper == "TJ")
  guard ([g.raw, g.household.raw, adult].all fun item => ["capitalLossBroughtForward", "capitalLossesOfYear", "lossBroughtForward", "capitalLossCarryforward"].all fun key => [Lean.Json.null, .num 0].contains (item.getObjValD key))
  let first := record.getObjValD TaxKernel.K.«acquired».name
  let second := record.getObjValD TaxKernel.K.«acquisitionDate».name
  guard (first == .null || second == .null || first == second)
  let acquired ← saleDay (if first == .null then second else first)
  let sold ← saleDay (record.getObjValD TaxKernel.K.«date».name)
  guard (acquired < sold && sold / 10000 == g.year && sold >= 20250514 && sold <= 20261231)
  guard (acquired % 10000 != 229)
  let completeMonths := (sold / 10000 - acquired / 10000) * 12 + sold / 100 % 100 - acquired / 100 % 100 - (if sold % 100 < acquired % 100 then 1 else 0)
  guard (record.getObjValD TaxKernel.K.«heldMonths».name == .null || (record.getObjValD TaxKernel.K.«heldMonths».name).getNat?.toOption == some completeMonths)
  let proceeds ← (record.getObjValD TaxKernel.K.«proceeds».name).getInt?.toOption
  let cost ← (record.getObjValD TaxKernel.K.«cost».name).getInt?.toOption
  guard (cost > 0 && proceeds > cost)
  let long := sold >= acquired + holdTwoYears
  let decision := record.getObjValD TaxKernel.K.«incomeTaxExempt».name
  guard (if long then decision == .bool true else [Lean.Json.null, .bool false].contains decision)
  return (proceeds - cost, long)

def homeSaleReview (g : CanonGlobal) : Bool :=
  g.entity == .household && g.disposals.any (fun item => item.kind == .home) && (homeSale g).isNone

def homeSaleFamily : Family :=
  { name := "1100 ordinary personal home sale", covers := [.pit], run := fun _ g _ =>
      match homeSale g with
      | none => []
      | some (gain, exempt) => [charge .pit "Income tax on sale of a home" gain pos (fun amount => if exempt then 0 else TjTax.pct TjTax.otherRate amount)
          (event := "home sale") (level := .central) (statute := if exempt then "TC 189(1)(11): на камтар аз 2 сол; reported exemption after asset, use and ownership tests" else "TC 183(3), 189(1)(11), 213-215: бо меъёри 15 фоиз; ordinary nonemployment gain before two years, documented whole-home cash sale and unadjusted purchase basis")] }

def giftReview (g : CanonGlobal) (indicator : Int) : Bool :=
  g.entity == .household && g.household.adults.zipIdx.any fun (_, index) =>
    let gifts := g.transfers.filter fun receipt =>
      receipt.kind == .gift && receipt.person == index && receipt.relation == .unrelated
    sumInts (gifts.map fun receipt => pos receipt.value) > giftCapIndicators * indicator

def families : List Family := [fam0, homeSaleFamily, portfolioFamily, privateShareFamily]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if g.disposals.length > 0 && (homeSale g).isNone && !homeSaleReview g && !hasPrivateShares g then ["gains of individuals on disposals not modelled"] else [])
  ++ (if shareReview g then ["1100: private share sale tax is not determined for these records. Check the seller, purchase basis, attributable consideration, any special transaction, other taxable property and loss balances (TC arts. 189, 197, 213-217, 366)."] else [])
  ++ (if shareLoss g then ["1100: a seller has an unabsorbed private property loss. No current relief against another taxpayer or general income; a future offset against eligible gains within three years is not computed (TC art. 197(2)-(3))."] else [])
  ++ (if portfolioReview g then ["1100: foreign portfolio tax is not determined for this return. Check the recipient, source, other income, exempt distributions, foreign deductions or losses and evidence of foreign tax paid (Tax Code arts. 181, 183, 187, 219-221). No foreign portfolio assessment or credit is included for these detailed records."] else [])
  ++ (if homeSaleReview g then ["1100: tax on the detailed home sale is not determined. Check the seller, acquisition and sale dates, adjusted basis, use, loss offsets and separate aggregate gains (Tax Code arts. 183, 189, 197, 213-217)."] else [])
  ++ (if giftReview g TjTax.indicator then ["1100 personal income tax on gifts not determined: one person's reported gifts of unclassified donor type exceed 100 annual calculation indicators. The exemption for gifts from individuals differs from that for gifts from legal entities (Tax Code art. 189(1)(2),(3)(a)); no tax on those transfers is included here."] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fam0.run [] { id := "t", household := { id := "t" }, incomes := [{ kind := .dividend, amount := 1000 }] } []).map (·.due) == [120]
#guard (fam0.run [] { id := "t", household := { id := "t" }, incomes := [{ kind := .interest, amount := 1000 }] } []).map (·.due) == [120]

/- art. 237(1) 12 %, art. 238(1) 12 %, rounded down: 987 654 x 0.12 = 118 518.48 -> 118 518; 876 543 x 0.12 = 105 185.16 -> 105 185. -/
-- provenance: statute (Tax Code ed. 17.06.2026 arts. 237(1), 238(1): "бо меъёри 12 фоиз"; tj_tc_20260617_tj.pdf sha256 871545b22cff88c9)
#guard (fam0.run [] { id := "t", household := { id := "t" }, incomes := [{ kind := .dividend, amount := 987654 }, { kind := .interest, amount := 876543 }] } []).map (·.due) == [118518, 105185]

end TjGlobal.Capital
