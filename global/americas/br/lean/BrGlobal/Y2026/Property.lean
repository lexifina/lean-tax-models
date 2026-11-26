import BrGlobal.Property
import BrGlobal.Cover

/-! National year2026 model, State São Paulo domestic ITCMD only.
Official source: LeiSP10.705/2000 currentALESP arts6,9,12,13,14,16,34 fetched26November2026.
SRE15/2025 DOE23December2025: "o valor da UFESP ... para o período de1º de janeiro a31 de dezembro de2026 é de R$38,42 (trinta e oito reais e quarenta e dois centavos)".
Art6II(a): "cujo valor não ultrapassar2.500 ... UFESPs"; I(a/b/c/d):5000/2500/1500/1000UFESP with the stated full-property/full-estate conditions.
Art16: "alíquota de4% ... sobre o valor fixado para a base de cálculo".
Art34: "Fica dispensado o recolhimento ... inferior a1(uma)UFESP".
Pension-plan inheritance and claimed timely-payment reductions retain the former calculation and an explicit unread2026mark pending their separate official source review.
-/
namespace BrGlobal.Y2026.Property
open TaxKernel TaxKernel.Global AmerCommon BrGlobal BrGlobal.Property

def ufesp2026Cents : Int := 3842

def itcmdEligible26 (t : Transfer) (raw : Lean.Json) : Bool :=
  (t.relation != .charity || boolField raw "itcmdQualifiedExempt" || boolField raw "itcmdOrganizationTaxable") &&
  (t.kind != .inheritance || strField raw "assetKind" != "deposits" ||
    -- Lei10705Art6I(d): estatefinancialaggregate >= actualtransmittedbankshare.
    -- A share above1000UFESP already rules out that exemption; no fullaggregate needed.
    decide (pos t.statutoryValue * 100 > 1000 * ufesp2026Cents) ||
    decide (pos t.statutoryValue ≤ intField raw "itcmdEstateDepositsValue" (-1))) &&
  (t.kind != .gift || t.prior.isEmpty ||
    (decide (0 ≤ intField raw "itcmdSameYearPriorValue" (-1)) && decide (0 ≤ intField raw "itcmdPriorTaxPaid" (-1))))

def itcmdExempt26 (t : Transfer) (raw : Lean.Json) (base : Int) : Bool :=
  boolField raw "itcmdQualifiedExempt" || boolField raw "itcmdOwnCommunityShare" ||
  (if t.kind == .gift then decide (base * 100 ≤ 2500 * ufesp2026Cents) else
    let k := strField raw "assetKind"
    (k == "deposits" && decide (pos t.statutoryValue ≤ intField raw "itcmdEstateDepositsValue" (-1)) &&
       decide (intField raw "itcmdEstateDepositsValue" * 100 ≤ 1000 * ufesp2026Cents)) ||
    ((k == "home" || k == "realEstate") &&
      ((boolField raw "itcmdFamilyResidentNoOtherProperty" && decide (pos t.statutoryValue ≤ intField raw "itcmdPropertyValue" (-1)) && decide (intField raw "itcmdPropertyValue" * 100 ≤ 5000 * ufesp2026Cents)) ||
       (boolField raw "itcmdSolePropertyTransmitted" && decide (pos t.statutoryValue ≤ intField raw "itcmdPropertyValue" (-1)) && decide (intField raw "itcmdPropertyValue" * 100 ≤ 2500 * ufesp2026Cents)))) ||
    (k == "householdGoods" && boolField raw "itcmdQualifyingHouseholdGoods" &&
       decide (pos t.statutoryValue ≤ intField raw "itcmdEstateGoodsValue" (-1)) &&
       decide (intField raw "itcmdEstateGoodsValue" * 100 ≤ 1500 * ufesp2026Cents)) ||
    (k == "employmentEntitlement"))


def retainedSpecial (t : Transfer) (raw : Lean.Json) : Bool :=
  (t.kind == .inheritance && boolField raw "pensionPlan") ||
  (t.kind == .inheritance && boolField raw "itcmdCompletePaymentFacts" &&
    decide (0 ≤ intField raw "itcmdPaymentDaysAfterOpening" (-1)) &&
    decide (intField raw "itcmdPaymentDaysAfterOpening" ≤ 90) &&
    !boolField raw "itcmdRetificationAfter90Days")

def due26 (t : Transfer) (raw : Lean.Json) : Int :=
  if retainedSpecial t raw then itcmdDue25 t raw else
  let prior := if t.kind == .gift then pos (intField raw "itcmdSameYearPriorValue") else 0
  let base := pos t.statutoryValue + prior
  let gross := if itcmdExempt26 t raw base || decide (base * 400 * 100 < ufesp2026Cents * BP) then 0
               else divR .down (base * 400) BP
  pos (gross - if t.kind == .gift then pos (intField raw "itcmdPriorTaxPaid") else 0)

def charges26 (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  (g.transfers.zipIdx).flatMap fun (original, i) =>
    let raw := (arrField g.raw "transfers").getD i Lean.Json.null
    let special := retainedSpecial original raw
    let valued := if special then original else
      { original with assessed :=
          (if strField raw "assetKind" == "unlistedShares" || strField raw "assetKind" == "business" then
            if BrGlobal.Cover.has raw "bookValue" then BrGlobal.Cover.itcmdBase raw else original.statutoryValue
          else if strField raw "assetKind" == "home" || strField raw "assetKind" == "realEstate" || strField raw "assetKind" == "land" then
            max (pos original.value) (pos original.statutoryValue)
          else original.statutoryValue) }
    if (BrGlobal.Cover.has raw "donorState" && strField raw "donorState" != "SP") ||
       !(if special then itcmdEligible25 original raw else itcmdEligible26 valued raw) then [] else
    [charge .estate "ITCMD (São Paulo)" (pos valued.statutoryValue) id (fun _ => due26 valued raw)
       (event := s!"{if valued.kind == .gift then "gift" else "inheritance"} {i+1}") (level := .state)
       (statute := if special then "LeiSP10.705/2000; former2025special-case calculation carried forward, 2026 unverified (pensionPlan or timelypaymentfacts; UFESP2025R$37.02 retained)" else
        "LeiSP10.705/2000 arts6/9/12/13/14/16/34(currentALESP26November2026),4% wholebase; SRE15/2025 DOE23December2025:UFESP1January-31December2026 R$38.42 (trinta e oito reais e quarenta e dois centavos); ordinarySãoPaulodomestictransfer; explicitfull-estate/propertyandqualifyingflags")]

def itcmdF : Family :=
  { name := "4300 ITCMD (São Paulo2026)", covers := [.estate], run := fun _ g _ => charges26 g }

def unsupported (args : List String) (g : CanonGlobal) : List String :=
  if g.transfers.isEmpty then BrGlobal.Property.unsupported args g else
    ["ITCMD2026: ordinary São Paulo domestic full-value transfers only; donorStateSP asserts this input convention, other states need separate rules. Property value is at least suppliedIPTU/ITR assessment; suppliedbookValue denotes qualifying unlistedshares. Same-donor/donee annualgiftpriorvalue/priorpayment and whole-estate deposit/property facts are required. householdGoods exemption requires itcmdQualifyingHouseholdGoods asserting art6I(c) goods furnishing a qualifying art6I(a/b) property. Usufruct fractions, foreign nexus, full immunity/classification, valuation timing, penalties and settlement need further facts."] ++
    (if (g.transfers.zipIdx).any (fun (t,i) => retainedSpecial t ((arrField g.raw "transfers").getD i Lean.Json.null)) then
      ["ITCMD2026specialcase: pension-plan inheritance or claimedtimelypayment reduction keeps its former2025calculation/UFESP37.02; carried forward, 2026 unverified pending separate official source review."] else [])

end BrGlobal.Y2026.Property
