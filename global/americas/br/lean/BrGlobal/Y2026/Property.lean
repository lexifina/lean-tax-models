import BrGlobal.Property
import BrGlobal.Cover

/-! National year2026 model, State São Paulo domestic ITCMD only.
Official source: LeiSP10.705/2000 currentALESP arts6,9,12,13,14,16,34 fetched26November2026.
SRE15/2025 DOE23December2025: "o valor da UFESP ... para o período de1º de janeiro a31 de dezembro de2026 é de R$38,42 (trinta e oito reais e quarenta e dois centavos)".
Art6II(a): "cujo valor não ultrapassar2.500 ... UFESPs"; I(a/b/c/d):5000/2500/1500/1000UFESP with the stated full-property/full-estate conditions.
Art16: "alíquota de4% ... sobre o valor fixado para a base de cálculo".
Art34: "Fica dispensado o recolhimento ... inferior a1(uma)UFESP".
VGBL/PGBL death-benefit inheritance is outside ITCMD under STF Tema 1214 (decision December 2024, governing 2025 and 2026). Complete timely payment facts use current2026 UFESP and the current São Paulo discount.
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
  t.kind == .inheritance && boolField raw "pensionPlan"

/-! Lei SP 10.705/2000 art. 34 says “relativamente a cada contribuinte”; the
one-UFESP collection floor is applied only when this recipient has one transfer record.
Multiple records for the same recipient need an aggregate assessment not represented here. -/
def due26 (t : Transfer) (raw : Lean.Json) (singleRecipientRecord : Bool := true) : Int :=
  if retainedSpecial t raw then 0 else
  let prior := if t.kind == .gift then pos (intField raw "itcmdSameYearPriorValue") else 0
  let base := pos t.statutoryValue + prior
  -- Decreto SP 46.655/2002 art. 31 § 1 item 2: “desconto de 5% (cinco por cento)
  -- sobre o valor do imposto devido, desde que recolhido no prazo de 90 (noventa) dias”.
  -- Art. 33: “inferior a 1 (uma) Unidade Fiscal do Estado de São Paulo - UFESP”.
  -- Current state-fiscal consolidation held 2026-11-26, https://legislacao.fazenda.sp.gov.br/Paginas/dec46655.aspx,
  -- SHA-256 4e5d6452e12a097bf668be1eb31447f79818ff8d2641bc23cc84d0f0fd8d941f.
  -- Comunicado SRE 15/2025, DOE 23.12.2025: “para o período de 1º de janeiro a 31 de dezembro de 2026
  -- é de R$ 38,42 (trinta e oito reais e quarenta e dois centavos)”.
  -- Held official DOE body SHA-256 dd659775251c8e5d1564dc302b8714c93da63df01c99d954172ec16e8ba924d9.
  let timely := t.kind == .inheritance && boolField raw "itcmdCompletePaymentFacts" &&
    decide (0 ≤ intField raw "itcmdPaymentDaysAfterOpening" (-1)) &&
    decide (intField raw "itcmdPaymentDaysAfterOpening" ≤ 90) &&
    !boolField raw "itcmdRetificationAfter90Days"
  let ticks := base * 400 * (if timely then 9500 else 10000)
  let gross := if itcmdExempt26 t raw base || (singleRecipientRecord && decide (ticks * 100 < ufesp2026Cents * BP * BP)) then 0
               else divR .down ticks (BP * BP)
  pos (gross - if t.kind == .gift then pos (intField raw "itcmdPriorTaxPaid") else 0)

def charges26 (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  (g.transfers.zipIdx).flatMap fun (original, i) =>
    let raw := (arrField g.raw "transfers").getD i Lean.Json.null
    let special := retainedSpecial original raw
    let valued := if special then original else
      { original with assessed :=
          (if strField raw "assetKind" == "unlistedShares" then
            if BrGlobal.Cover.has raw "bookValue" then BrGlobal.Cover.itcmdBase raw else original.statutoryValue
          else if strField raw "assetKind" == "home" || strField raw "assetKind" == "realEstate" || strField raw "assetKind" == "land" then
            max (pos original.value) (pos original.statutoryValue)
          else original.statutoryValue) }
    -- Lei SP 10.705/2000 art. 3 §§ 1-2: immovables “situado no Estado”; movables where
    -- the succession is processed here or the donor has domicile here. A stated other
    -- State without an explicit São Paulo donorState does not select São Paulo's tariff.
    let place := strField g.raw "region"
    let state := strField raw "donorState"
    if (if BrGlobal.Cover.has raw "donorState" then state != "SP"
        else place != "" && place != "SP") ||
       !(if special then itcmdEligible25 original raw else itcmdEligible26 valued raw) then [] else
    [charge .estate "ITCMD (São Paulo)" (pos valued.statutoryValue) id
       (fun _ => due26 valued raw ((g.transfers.filter (·.person == valued.person)).length == 1))
       (event := s!"{if valued.kind == .gift then "gift" else "inheritance"} {i+1}") (level := .state)
       (statute := if special then "STF Tema 1214, RE 1.363.013, thesis fixed 13 December 2024: no ITCMD on VGBL/PGBL death benefit paid to the beneficiary; pensionPlan registry fact asserts that contract" else
        "LeiSP10.705/2000 arts6/9/12/13/14/16/34(currentALESP26November2026),4% wholebase; SRE15/2025 DOE23December2025:UFESP1January-31December2026 R$38.42 (trinta e oito reais e quarenta e dois centavos); Decreto46655/2002 arts31 §1 item2 (5% timely inheritance payment),33 (below one UFESP); ordinarySãoPaulodomestictransfer; explicitfull-estate/propertyandqualifyingflags")]

def itcmdF : Family :=
  { name := "4300 ITCMD (São Paulo2026)", covers := [.estate], run := fun _ g _ => charges26 g }

def unsupported (args : List String) (g : CanonGlobal) : List String :=
  if g.transfers.isEmpty then BrGlobal.Property.unsupported args g else
    ["ITCMD2026: ordinary São Paulo domestic full-value transfers only; donorStateSP asserts this input convention, other states need separate rules. Property value is at least suppliedIPTU/ITR assessment; suppliedbookValue denotes qualifying unlistedshares. Same-donor/donee annualgiftpriorvalue/priorpayment and whole-estate deposit/property facts are required. householdGoods exemption requires itcmdQualifyingHouseholdGoods asserting art6I(c) goods furnishing a qualifying art6I(a/b) property. Usufruct fractions, foreign nexus, full immunity/classification, valuation timing, penalties and settlement need further facts."] ++
    ["ITCMD2026: pensionPlan asserts a VGBL/PGBL benefit paid to a beneficiary on the holder's death (STF Tema 1214); a lifetime gift is not this benefit"]

end BrGlobal.Y2026.Property
