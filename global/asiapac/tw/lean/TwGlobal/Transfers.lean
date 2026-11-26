import TwGlobal.Pit

/-!
# Taiwan 2025: estate and gift tax (4300)
遺產及贈與稅法 art. 13 (estate), art. 19 (gift): 10 / 15 / 20 %; amounts indexed by the MOF announcement for 2025:
estate exemption 1,333萬 (art. 18), brackets 5,621萬 and 1億1,242萬; gift annual exemption 244萬 (art. 22), brackets 2,811萬
and 5,621萬. The estate is taxed as one estate (`estateCharge`); spouse and dependant deductions not modelled.
-/

/- Article20(6) excludes gifts between spouses. Official statute:
https://law.moj.gov.tw/ENG/LawClass/LawAll.aspx?pcode=G0340072 (read 2026-11-26). -/
namespace TwGlobal.Transfers
open TaxKernel TaxKernel.Global

/-- Estate and Gift Tax Act Arts12-1,13,17(10),18; official2025 amounts.
https://law.moj.gov.tw/ENG/LawClass/LawAll.aspx?pcode=G0340072
https://www.etax.nat.gov.tw/etwmain/etw158w/83
The2025 resident-national ordinary whole estate has the fixed1380000NTD funeral deduction,
in addition to13330000NTD exemption; other family, property and debt claims are excluded here. -/
def ordinaryEstateScope25 (g : CanonGlobal) : Bool :=
  let f := (g.raw.getObjVal? "facts").toOption.getD Lean.Json.null
  g.year == 2025 && g.transfers.length == 1 && boolField g.raw "oneDecedentWholeEstate" &&
  boolField g.raw "deceasedROCNational" && boolField g.raw "deceasedHabituallyResidentInTaiwan" &&
  boolField f "wholeEstateOfOneROCNationalHabituallyResidentDecedent" &&
  boolField f "oneDomesticCashEstateNoOtherAssets" &&
  boolField f "allRelevantDeathAndValuationDates2025October1" &&
  boolField f "soleWillRecipientNotSpouseOrLinealRelative" &&
  boolField f "noSpouseParentsLinealHeirsDependentSiblingsGrandparentsOrSevereDisability" &&
  boolField f "noDebtsUnpaidTaxPriorTwoYearGiftsPriorEstateTaxOrForeignCredit" &&
  boolField f "noFarmBusinessPublicCharityExemptPropertyOrDutyDeathRelief" &&
  boolField f "noOtherDeductionOrPropertyRemainderClaim" &&
  g.transfers.all (fun t => t.kind == .inheritance && t.relation == .unrelated &&
    t.prior.isEmpty && t.statutoryValue == intField g.raw "estateGrossValue")

def ordinaryEstate25 (g : CanonGlobal) : List Charge :=
  [estateCharge "遺產稅"
    (Schedule.ofList [(0, 1000), (56210000, 1500), (112420000, 2000)]) {}
    (13330000 + 1380000) [] g.transfers
    "EstateandGiftTaxActArts12-1,13,17(10),18;2025ordinaryresidentnationalestate:13330000exemption plus1380000statutoryfuneral deduction"]

def inhF : Family :=
  { name := "4300 遺產稅・贈與稅", covers := [.estate],
    run := fun _ g _ =>
      if ordinaryEstateScope25 g then ordinaryEstate25 g else
      (let ts := g.transfers.filter (·.kind == .inheritance)
       if ts.isEmpty then [] else [estateCharge "遺產稅" (Schedule.ofList [(0, 1000), (56210000, 1500), (112420000, 2000)]) {} 13330000 [.charity] ts "遺產及贈與稅法 arts. 13, 18 (2025 amounts)"])
      ++ (let ts := g.transfers.filter (·.kind == .gift)
          if ts.isEmpty then [] else [estateCharge "贈與稅" (Schedule.ofList [(0, 1000), (28110000, 1500), (56210000, 2000)]) {} 2440000 [.spouse, .charity] ts "遺產及贈與稅法 arts. 19, 20(6), 22 (2025 amounts)"]) }

def families : List Family := [inhF]

def absent : List Absent :=
  [{ oecd := .wealth, why := "No net wealth tax in Taiwan" }]

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if !ordinaryEstateScope25 g && g.transfers.any (fun t => t.kind == .inheritance) then ["deductions for spouse (553萬), descendants, funeral costs (art. 17) not modelled"] else [])

#guard (inhF.run [] { id := "t", household := { id := "t" }, transfers := [{ kind := .inheritance, value := 23330000, relation := .child }] } []).map (·.due) == [1000000]
#guard (inhF.run [] { id := "t", household := { id := "t" }, transfers := [{ kind := .gift, value := 3440000, relation := .child }] } []).map (·.due) == [100000]

#guard (inhF.run [] { id := "spouse", household := { id := "spouse" }, transfers := [{ kind := .gift, value := 100000000, relation := .spouse }] } []).map (·.due) == [0]
end TwGlobal.Transfers
