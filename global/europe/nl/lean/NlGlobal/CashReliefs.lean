import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import NlGlobal.FamilyIds

/- Successiewet 1956, official 2025 and 2026 texts, arts.1/1a,24,26,32(1)4b/(2),33(5)a.
https://wetten.overheid.nl/BWBR0002226/2025-07-01 (valid throughout 2025)
https://wetten.overheid.nl/BWBR0002226/2026-01-01 (valid from 1 January 2026)
Original quotations, conditions and hashes: owners/NL/FIXES.md, LAW_SOURCES.json.
2025/2026 art.32(1)4b: qualifying child "€ 76.453" / "€ 78.671";
art.32(1)4a: partner "€ 804.698" / "€ 828.035";
art.32(2): pension value "voor de helft in mindering", minimum "€ 207.886" / "€ 213.915";
art.33(5)a: elected one-time parental gift "€ 32.195" / "€ 33.129";
art.24: first band "€ 154.197" / "€ 158.669", "10%" then "20%".
One ordinary cash recipient; declared residence, relationship, relevant qualification,
prior-gift history and qualifying pension valuation. Valuation itself is not computed.
Study gifts: art.33(5)b "€ 67.064" in 2025 and "€ 69.009" in 2026.
Uitvoeringsregeling schenk- en erfbelasting art.6, both dated January versions:
"exclusief kosten voor levensonderhoud, ten minste € 20 000 per jaar";
notarial deed, cancellation condition, documented payment and timely study use,
and no repayment of study debt are declared by the existing study-conditions input.
https://wetten.overheid.nl/BWBR0027018/2025-01-01
https://wetten.overheid.nl/BWBR0027018/2026-01-01
The existing eligibility/election input declares statutory age and prior-election facts.
General assertions about reading the law are not eligibility conditions. Other reliefs,
multi-recipient aggregation and final statutory payment rounding are not computed here.
-/
namespace NlGlobal.CashReliefs
open Lean TaxKernel TaxKernel.Global

def raisedGift (g : CanonGlobal) (t : Transfer) : Bool :=
  let cl := TaxKernel.K.«nlGiftAllowanceClassConfirmed».str g.raw
  t.kind == .gift && t.relation == .child &&
    TaxKernel.K.«nlOneTimeGiftEligibilityAndElectionConfirmed».bool g.raw &&
    (cl == "one_time_general" ||
      (cl == "one_time_study" && TaxKernel.K.«nlStudyGiftRegulationConditionsConfirmed».bool g.raw))

def enabled (g : CanonGlobal) : Bool :=
  let d := TaxKernel.K.«date».str g.raw
  (g.year == 2025 || g.year == 2026) && g.entity == .household && g.transfers.length == 1 &&
    g.assets.isEmpty && g.purchases.isEmpty && g.disposals.isEmpty &&
    (d == "" || ((dateKey? d).isSome && decide (s!"{g.year}-01-01" <= d && d <= s!"{g.year}-12-31"))) &&
    TaxKernel.K.«nlTransferCashOnlyConfirmed».bool g.raw && TaxKernel.K.«nlDonorOrDecedentResidentConfirmed».bool g.raw &&
    TaxKernel.K.«nlTransferNoOtherReliefsConfirmed».bool g.raw &&
    TaxKernel.K.«nlTransferNoSameYearOrEarlierRelatedGiftsConfirmed».bool g.raw &&
    TaxKernel.K.«nlRecipientClassConfirmed».bool g.raw &&
    g.transfers.all (fun t => t.prior.isEmpty && t.homeValue == 0 && t.businessValue == 0 &&
      (t.assessed < 0 || t.assessed == t.value) &&
      ((t.kind == .inheritance &&
        ((t.relation == .spouse && TaxKernel.K.«nlPartnerStatusUnderArticle1aConfirmed».bool g.raw &&
          0 < TaxKernel.K.«nlPartnerPensionValueForAllowanceConfirmed».int g.raw) ||
         (t.relation == .child && TaxKernel.K.«nlDependentImpairedChildUnderArticle32Confirmed».bool g.raw))) ||
       raisedGift g t))

def allowanceTwice (year : Nat) (g : CanonGlobal) : Int :=
  match g.transfers.head? with
  | none => 0
  | some t =>
    if t.kind == .gift then
      if TaxKernel.K.«nlGiftAllowanceClassConfirmed».str g.raw == "one_time_study" then
        2 * (if year == 2026 then 69009 else 67064)
      else 2 * (if year == 2026 then 33129 else 32195)
    else if t.relation == .spouse then
      max (2 * (if year == 2026 then 213915 else 207886))
        (2 * (if year == 2026 then 828035 else 804698) -
          pos (TaxKernel.K.«nlPartnerPensionValueForAllowanceConfirmed».int g.raw))
    else 2 * (if year == 2026 then 78671 else 76453)

def taxableTwice (year : Nat) (g : CanonGlobal) : Int :=
  match g.transfers.head? with
  | none => 0
  | some t => pos (2 * t.statutoryValue - allowanceTwice year g)

def amount (year : Nat) (g : CanonGlobal) : Int :=
  let x := taxableTwice year g
  let band := 2 * (if year == 2026 then 158669 else 154197)
  divR .down (min x band * 1000 + pos (x - band) * 2000) 20000

def family (year : Nat) (f : Family) : Family :=
  { f with run := fun args g prev => (f.run args g prev).map fun c =>
      if c.oecd == .estate then
        { c with
          relieved := taxableTwice year g / 2
          gross := amount year g
          credit := 0
          due := amount year g
          statute := if TaxKernel.K.«nlGiftAllowanceClassConfirmed».str g.raw == "one_time_study" &&
            (g.transfers.head?.map (fun t => t.kind == .gift)).getD false then
            s!"Successiewet 1956 arts.24/33(5)b; Uitvoeringsregeling schenk- en erfbelasting art.6; {year} cash study gift, declared age/election and study conditions; https://wetten.overheid.nl/BWBR0027018/{year}-01-01"
          else if year == 2025 then
          "Successiewet1956articles1/1a/24/26/32(1)4b/(2)/33(5)a/b;confirmed2025cash/eligibility/pensionvalue; https://wetten.overheid.nl/jci1.3:c:BWBR0002226&g=2025-07-01"
        else
          "Successiewet1956 arts.1/1a/24/26/32(1)4b/(2)/33(5)a;2026 cash, declared qualification and qualifying pension value; valuation and other reliefs not computed; https://wetten.overheid.nl/BWBR0002226/2026-01-01" }
      else c }

def revisedUnsupported (m : GlobalModel) (args : List String) (g : CanonGlobal) : List String :=
  let oneTime := g.transfers.any (fun t => raisedGift g t)
  let old := "schenkbelasting: the raised one-off exemption for a child aged 18-40 (art. 33 5° a, b) and art. 12 (gifts within 180 days before death) not applied"
  (m.unsupported args g).map (fun s => if oneTime then s.replace old "schenkbelasting: art. 12 (gifts within 180 days before death) not applied" else s)

def select (dm : DatedModel) (lawDate : Option String) (line : String) : DatedModel :=
  match Json.parse line >>= parseGlobal with
  | .error _ => dm
  | .ok g =>
    let w := lineWhen lawDate g
    if (w.year == 2025 || w.year == 2026) && w.eventYear == w.year && enabled { g with year := w.year } then
      let apply := fun (m : GlobalModel) =>
        let selected : GlobalModel := { m with families := m.families.map fun f =>
            if (f.id == some NlGlobal.FamilyIds.fam4300Erfbelasting) then family w.year f else f }
        { selected with unsupported := revisedUnsupported selected }
      if w.year == 2025 then { dm with base := apply dm.base }
      else { dm with years := dm.years.map fun m => if (toString m.year) == "2026" then apply m else m }
    else dm
end NlGlobal.CashReliefs
