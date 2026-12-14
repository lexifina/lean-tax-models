import TwGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TwGlobal.ChargeIds

/-!
# Taiwan 2025: estate and gift tax (4300)
遺產及贈與稅法 art. 13 (estate), art. 19 (gift): 10 / 15 / 20 %; amounts indexed by the MOF announcement for 2025 (B):
estate exemption 1,333萬 (art. 18), brackets 5,621萬 and 1億1,242萬; gift annual exemption 244萬 (art. 22), brackets 2,811萬
and 5,621萬. The estate is taxed as one estate (`estateCharge`).
-/

/- Article20(6) excludes gifts between spouses. Official statute:
https://law.moj.gov.tw/ENG/LawClass/LawAll.aspx?pcode=G0340072 (read 2026-11-26). -/
namespace TwGlobal.Transfers
open TaxKernel TaxKernel.Global

/-- Estate and Gift Tax Act Arts12-1,13,17(10),18; official2025 amounts.
https://law.moj.gov.tw/ENG/LawClass/LawAll.aspx?pcode=G0340072
https://www.etax.nat.gov.tw/etwmain/etw158w/83
The 2025 resident-national ordinary whole estate has the fixed 1380000 NTD funeral deduction,
in addition to 13330000 NTD exemption; other family, property and debt claims are excluded here.
For 2026, MOF notice 台財稅字第11404671540號 (2025-11-27), gazette 031/225 (2025-11-28):
「公告115年發生之繼承或贈與案件」; 「免稅額：…1,333萬元」; 「喪葬費扣除額：138萬元」.
https://gazette.nat.gov.tw/EG_FileManager/eguploadpub/eg031225/ch04/type3/gov30/num11/Eg.pdf
SHA256 0492bc2d47d776c537b9cf89eeb2a2305e879c9740f34f29ced915dcc53612e4.
The same fixed amounts and rate bands apply; each year requires its own death/valuation-date fact. -/
def ordinaryEstateScope (g : CanonGlobal) : Bool :=
  let f := (g.raw.getObjVal? TaxKernel.K.«facts».name).toOption.getD Lean.Json.null
  let datesInYear :=
    (g.year == 2025 && TaxKernel.K.«allRelevantDeathAndValuationDates2025October1».bool f) ||
    (g.year == 2026 && TaxKernel.K.«allRelevantDeathAndValuationDates2026October1».bool f)
  datesInYear && g.transfers.length == 1 && TaxKernel.K.«oneDecedentWholeEstate».bool g.raw &&
  TaxKernel.K.«deceasedROCNational».bool g.raw && TaxKernel.K.«deceasedHabituallyResidentInTaiwan».bool g.raw &&
  TaxKernel.K.«wholeEstateOfOneROCNationalHabituallyResidentDecedent».bool f &&
  TaxKernel.K.«oneDomesticCashEstateNoOtherAssets».bool f &&
  TaxKernel.K.«soleWillRecipientNotSpouseOrLinealRelative».bool f &&
  TaxKernel.K.«noSpouseParentsLinealHeirsDependentSiblingsGrandparentsOrSevereDisability».bool f &&
  TaxKernel.K.«noDebtsUnpaidTaxPriorTwoYearGiftsPriorEstateTaxOrForeignCredit».bool f &&
  TaxKernel.K.«noFarmBusinessPublicCharityExemptPropertyOrDutyDeathRelief».bool f &&
  TaxKernel.K.«noOtherDeductionOrPropertyRemainderClaim».bool f &&
  g.transfers.all (fun t => t.kind == .inheritance && t.relation == .unrelated &&
    t.prior.isEmpty && t.statutoryValue == TaxKernel.K.«estateGrossValue».int g.raw)

def ordinaryEstate (g : CanonGlobal) : List Charge :=
  [estateCharge "遺產稅" (chargeId := some TwGlobal.ChargeIds.EstateTax)
    (Schedule.ofList [(0, 1000), (56210000, 1500), (112420000, 2000)]) {}
    (13330000 + 1380000) [] g.transfers
    (if g.year == 2026 then
      "遺產及贈與稅法 arts. 12-1, 13, 17(10), 18; 2026 MOF notice 台財稅字第11404671540號: 13330000 exemption plus 1380000 fixed funeral deduction"
     else "EstateandGiftTaxActArts12-1,13,17(10),18;2025ordinaryresidentnationalestate:13330000exemption plus1380000statutoryfuneral deduction")]

def survivingSpouseEstateScope (g : CanonGlobal) : Bool :=
  match g.transfers with
  | [transfer] =>
      (g.year == 2025 || g.year == 2026) &&
      TaxKernel.K.«oneDecedentWholeEstate».bool g.raw && TaxKernel.K.«deceasedROCNational».bool g.raw &&
      TaxKernel.K.«deceasedHabituallyResidentInTaiwan».bool g.raw &&
      transfer.kind == .inheritance && transfer.relation == .spouse &&
      transfer.prior.isEmpty && transfer.statutoryValue > 0
  | _ => false

def inhF : Family := Family.withFamilyId (
  { name := "4300 遺產稅・贈與稅", covers := [.estate],
    run := fun _ g _ =>
      if ordinaryEstateScope g then ordinaryEstate g else
      (let ts := g.transfers.filter (·.kind == .inheritance)
       let spouseEstate := survivingSpouseEstateScope g
       let deductions := if spouseEstate then 5530000 + 1380000 else 0 -- 遺產及贈與稅法第17條第1項第1、10款；114、115年公告「配偶扣除額：553萬元」、「喪葬費扣除額：138萬元」。
       let statute := if spouseEstate then
         "遺產及贈與稅法 arts. 12-1, 13, 17(1)(1), 17(1)(10), 18; MOF 2025/2026 amounts"
       else "遺產及贈與稅法 arts. 13, 18 (2025 amounts)"
       if ts.isEmpty then [] else [estateCharge "遺產稅" (chargeId := some TwGlobal.ChargeIds.EstateTax) (Schedule.ofList [(0, 1000), (56210000, 1500), (112420000, 2000)]) {} (13330000 + deductions) [.charity] ts statute])
      ++ (let ts := g.transfers.filter (·.kind == .gift)
          if ts.isEmpty then [] else [estateCharge "贈與稅" (Schedule.ofList [(0, 1000), (28110000, 1500), (56210000, 2000)]) {} 2440000 [.spouse, .charity] ts "遺產及贈與稅法 arts. 19, 20(6), 22 (2025 amounts)"]) }) ⟨"TwGlobal.Transfers.inhF"⟩

def families : List Family := [inhF]

def absent : List Absent :=
  [{ oecd := .wealth, why := "No net wealth tax in Taiwan; grade B" }]

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if ordinaryEstateScope g then []
  else if survivingSpouseEstateScope g then ["other deductions under art. 17 not modelled"]
  else if g.transfers.any (fun t => t.kind == .inheritance) then ["deductions for spouse (553萬), descendants, funeral costs (art. 17) not modelled"]
  else []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (inhF.run [] { id := "t", household := { id := "t" }, transfers := [{ kind := .inheritance, value := 23330000, relation := .child }] } []).map (·.due) == [1000000]
#guard (inhF.run [] { id := "t", household := { id := "t" }, transfers := [{ kind := .gift, value := 3440000, relation := .child }] } []).map (·.due) == [100000]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (inhF.run [] { id := "spouse", household := { id := "spouse" }, transfers := [{ kind := .gift, value := 100000000, relation := .spouse }] } []).map (·.due) == [0]
-- provenance: independent (secondary: PwC, Worldwide Tax Summaries: Taiwan, 2026)
#guard (Schedule.ofList [(0, 1000), (56210000, 1500), (112420000, 2000)]).tax {} 112420000 == 14052500
-- provenance: independent (secondary: PwC, Worldwide Tax Summaries: Taiwan, 2026)
#guard (Schedule.ofList [(0, 1000), (28110000, 1500), (56210000, 2000)]).tax {} 56210000 == 7026000

end TwGlobal.Transfers
