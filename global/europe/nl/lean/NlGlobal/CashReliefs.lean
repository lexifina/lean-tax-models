import TaxKernel.Global2

/- Successiewet1956 actual official version2025-07-01, articles1/1a,
24,26,32(1)4b/(2),33(5)a/b. Read held official Overheid text.
https://wetten.overheid.nl/jci1.3:c:BWBR0002226&g=2025-07-01
Article32: qualified impaired/dependent child EUR76453; partner's
EUR804698 allowance less half the supplied qualifying pension value,
minimumEUR207886. Article33: qualified elected one-time parental
gift EUR32195, orEUR67064 for qualifying study costs/conditions.
Existing standard allowances/tariffs and other families are retained.
Only one stated2025cash recipient, resident donor/decedent, no other
reliefs or related earlier gifts, supplied eligibility and pension
valuation is handled. Half-EUR taxable fractions are retained until
final whole-EUR floor; statutory final-payment rounding remains unread.
Later amendment history and eligibility/valuation need separate review.
-/
namespace NlGlobal.CashReliefs
open Lean TaxKernel TaxKernel.Global

def raisedGift (g : CanonGlobal) (t : Transfer) : Bool :=
  let cl := strField g.raw "nlGiftAllowanceClassConfirmed"
  t.kind == .gift && t.relation == .child &&
    boolField g.raw "nlOneTimeGiftEligibilityAndElectionConfirmed" &&
    (cl == "one_time_general" ||
      (cl == "one_time_study" && boolField g.raw "nlStudyGiftRegulationConditionsConfirmed"))

def enabled (g : CanonGlobal) : Bool :=
  let d := strField g.raw "date"
  g.year == 2025 && g.entity == .household && g.transfers.length == 1 &&
    g.assets.isEmpty && g.purchases.isEmpty && g.disposals.isEmpty &&
    (dateKey? d).isSome && decide ("2025-07-01" <= d && d <= "2025-12-31") &&
    boolField g.raw "nlOtherTaxCompleteFacts" && boolField g.raw "nlOtherTaxRules2025Confirmed" &&
    boolField g.raw "nlTransferCashOnlyConfirmed" && boolField g.raw "nlDonorOrDecedentResidentConfirmed" &&
    boolField g.raw "nlTransferNoOtherReliefsConfirmed" &&
    boolField g.raw "nlTransferNoSameYearOrEarlierRelatedGiftsConfirmed" &&
    boolField g.raw "nlRecipientClassConfirmed" &&
    g.transfers.all (fun t => t.prior.isEmpty && t.homeValue == 0 && t.businessValue == 0 &&
      (t.assessed < 0 || t.assessed == t.value) &&
      ((t.kind == .inheritance &&
        ((t.relation == .spouse && boolField g.raw "nlPartnerStatusUnderArticle1aConfirmed" &&
          0 < intField g.raw "nlPartnerPensionValueForAllowanceConfirmed") ||
         (t.relation == .child && boolField g.raw "nlDependentImpairedChildUnderArticle32Confirmed"))) ||
       raisedGift g t))

def allowanceTwice (g : CanonGlobal) : Int :=
  match g.transfers.head? with
  | none => 0
  | some t =>
    if t.kind == .gift then
      if strField g.raw "nlGiftAllowanceClassConfirmed" == "one_time_study" then 134128 else 64390
    else if t.relation == .spouse then
      max 415772 (1609396 - pos (intField g.raw "nlPartnerPensionValueForAllowanceConfirmed"))
    else 152906

def taxableTwice (g : CanonGlobal) : Int :=
  match g.transfers.head? with
  | none => 0
  | some t => pos (2 * t.statutoryValue - allowanceTwice g)

def amount (g : CanonGlobal) : Int :=
  let x := taxableTwice g
  divR .down (min x 308394 * 1000 + pos (x - 308394) * 2000) 20000

def family (f : Family) : Family :=
  { f with run := fun args g prev => (f.run args g prev).map fun c =>
      if c.oecd == .estate then
        { c with
          relieved := taxableTwice g / 2
          gross := amount g
          credit := 0
          due := amount g
          statute := "Successiewet1956articles1/1a/24/26/32(1)4b/(2)/33(5)a/b;confirmed2025cash/eligibility/pensionvalue; https://wetten.overheid.nl/jci1.3:c:BWBR0002226&g=2025-07-01" }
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
    if w.year == 2025 && w.eventYear == 2025 && enabled { g with year := 2025 } then
      let selected : GlobalModel := { dm.base with families := dm.base.families.map fun f =>
          if f.name == "4300 erfbelasting" then family f else f }
      { dm with base := { selected with unsupported := revisedUnsupported selected } }
    else dm
end NlGlobal.CashReliefs
