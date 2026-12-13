import BrGlobal.Property
import BrGlobal.Cover
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! National year2026 model, São Paulo and Minas Gerais domestic ITCMD.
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

/-- Lei SP 10.705/2000 art. 16 rate (bp) and art. 6 limits (UFESP counts): II a gift, I a home, I b sole property,
I c household goods, I d deposits. -/
def itcmdRate26Bp : Int := 400
def giftUfesp26 : Int := 2500
def homeUfesp26 : Int := 5000
def soleUfesp26 : Int := 2500
def goodsUfesp26 : Int := 1500
def depositsUfesp26 : Int := 1000

def itcmdEligible26 (t : Transfer) (raw : Lean.Json) : Bool :=
  (t.relation != .charity || TaxKernel.K.«itcmdQualifiedExempt».bool raw || TaxKernel.K.«itcmdOrganizationTaxable».bool raw) &&
  (t.kind != .inheritance || TaxKernel.K.«assetKind».str raw != "deposits" ||
    -- Lei10705Art6I(d): estatefinancialaggregate >= actualtransmittedbankshare.
    -- A share above1000UFESP already rules out that exemption; no fullaggregate needed.
    decide (pos t.statutoryValue * 100 > depositsUfesp26 * ufesp2026Cents) ||
    decide (pos t.statutoryValue ≤ TaxKernel.K.«itcmdEstateDepositsValue».int raw (-1))) &&
  (t.kind != .gift || t.prior.isEmpty ||
    (decide (0 ≤ TaxKernel.K.«itcmdSameYearPriorValue».int raw (-1)) && decide (0 ≤ TaxKernel.K.«itcmdPriorTaxPaid».int raw (-1))))

def itcmdExempt26 (t : Transfer) (raw : Lean.Json) (base : Int) : Bool :=
  TaxKernel.K.«itcmdQualifiedExempt».bool raw || TaxKernel.K.«itcmdOwnCommunityShare».bool raw ||
  (if t.kind == .gift then decide (base * 100 ≤ giftUfesp26 * ufesp2026Cents) else
    let k := TaxKernel.K.«assetKind».str raw
    (k == "deposits" && decide (pos t.statutoryValue ≤ TaxKernel.K.«itcmdEstateDepositsValue».int raw (-1)) &&
       decide (TaxKernel.K.«itcmdEstateDepositsValue».int raw * 100 ≤ depositsUfesp26 * ufesp2026Cents)) ||
    ((k == "home" || k == "realEstate") &&
      ((TaxKernel.K.«itcmdFamilyResidentNoOtherProperty».bool raw && decide (pos t.statutoryValue ≤ TaxKernel.K.«itcmdPropertyValue».int raw (-1)) && decide (TaxKernel.K.«itcmdPropertyValue».int raw * 100 ≤ homeUfesp26 * ufesp2026Cents)) ||
       (TaxKernel.K.«itcmdSolePropertyTransmitted».bool raw && decide (pos t.statutoryValue ≤ TaxKernel.K.«itcmdPropertyValue».int raw (-1)) && decide (TaxKernel.K.«itcmdPropertyValue».int raw * 100 ≤ soleUfesp26 * ufesp2026Cents)))) ||
    (k == "householdGoods" && TaxKernel.K.«itcmdQualifyingHouseholdGoods».bool raw &&
       decide (pos t.statutoryValue ≤ TaxKernel.K.«itcmdEstateGoodsValue».int raw (-1)) &&
       decide (TaxKernel.K.«itcmdEstateGoodsValue».int raw * 100 ≤ goodsUfesp26 * ufesp2026Cents)) ||
    (k == "employmentEntitlement"))


def retainedSpecial (t : Transfer) (raw : Lean.Json) : Bool :=
  t.kind == .inheritance && TaxKernel.K.«pensionPlan».bool raw

/-! Lei SP 10.705/2000 art. 34 says “relativamente a cada contribuinte”; the
one-UFESP collection floor is applied only when this recipient has one transfer record.
Multiple records for the same recipient need an aggregate assessment not represented here. -/
def due26 (t : Transfer) (raw : Lean.Json) (singleRecipientRecord : Bool := true) : Int :=
  if retainedSpecial t raw then 0 else
  let prior := if t.kind == .gift then pos (TaxKernel.K.«itcmdSameYearPriorValue».int raw) else 0
  let base := pos t.statutoryValue + prior
  -- Decreto SP 46.655/2002 art. 31 § 1 item 2: “desconto de 5% (cinco por cento)
  -- sobre o valor do imposto devido, desde que recolhido no prazo de 90 (noventa) dias”.
  -- Art. 33: “inferior a 1 (uma) Unidade Fiscal do Estado de São Paulo - UFESP”.
  -- Current state-fiscal consolidation held 2026-11-26, https://legislacao.fazenda.sp.gov.br/Paginas/dec46655.aspx,
  -- SHA-256 4e5d6452e12a097bf668be1eb31447f79818ff8d2641bc23cc84d0f0fd8d941f.
  -- Comunicado SRE 15/2025, DOE 23.12.2025: “para o período de 1º de janeiro a 31 de dezembro de 2026
  -- é de R$ 38,42 (trinta e oito reais e quarenta e dois centavos)”.
  -- Held official DOE body SHA-256 dd659775251c8e5d1564dc302b8714c93da63df01c99d954172ec16e8ba924d9.
  let timely := t.kind == .inheritance && TaxKernel.K.«itcmdCompletePaymentFacts».bool raw &&
    decide (0 ≤ TaxKernel.K.«itcmdPaymentDaysAfterOpening».int raw (-1)) &&
    decide (TaxKernel.K.«itcmdPaymentDaysAfterOpening».int raw ≤ 90) &&
    !TaxKernel.K.«itcmdRetificationAfter90Days».bool raw
  let ticks := base * itcmdRate26Bp * (if timely then 9500 else 10000)
  let gross := if itcmdExempt26 t raw base || (singleRecipientRecord && decide (ticks * 100 < ufesp2026Cents * BP * BP)) then 0
               else divR .down ticks (BP * BP)
  pos (gross - if t.kind == .gift then pos (TaxKernel.K.«itcmdPriorTaxPaid».int raw) else 0)

def charges26 (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  (g.transfers.zipIdx).flatMap fun (original, i) =>
    let raw := (TaxKernel.K.«transfers».arr g.raw).getD i Lean.Json.null
    let special := retainedSpecial original raw
    let valued := if special then original else
      { original with assessed :=
          (if TaxKernel.K.«assetKind».str raw == "unlistedShares" then
            if TaxKernel.K.«bookValue».has raw then BrGlobal.Cover.itcmdBase raw else original.statutoryValue
          else if TaxKernel.K.«assetKind».str raw == "home" || TaxKernel.K.«assetKind».str raw == "realEstate" || TaxKernel.K.«assetKind».str raw == "land" then
            max (pos original.value) (pos original.statutoryValue)
          else original.statutoryValue) }
    -- Lei SP 10.705/2000 art. 3 §§ 1-2: immovables “situado no Estado”; movables where
    -- the succession is processed here or the donor has domicile here. A stated other
    -- State without an explicit São Paulo donorState does not select São Paulo's tariff.
    let place := TaxKernel.K.«region».str g.raw
    let state := TaxKernel.K.«donorState».str raw
    if (if TaxKernel.K.«donorState».has raw then state != "SP"
        else place != "" && place != "SP") ||
       !(if special then itcmdEligible25 original raw else itcmdEligible26 valued raw) then [] else
    [charge .estate "ITCMD (São Paulo)" (pos valued.statutoryValue) id
       (fun _ => due26 valued raw ((g.transfers.filter (·.person == valued.person)).length == 1))
       (event := s!"{if valued.kind == .gift then "gift" else "inheritance"} {i+1}") (level := .state)
       (statute := if special then "STF Tema 1214, RE 1.363.013, thesis fixed 13 December 2024: no ITCMD on VGBL/PGBL death benefit paid to the beneficiary; pensionPlan registry fact asserts that contract" else
        "LeiSP10.705/2000 arts6/9/12/13/14/16/34(currentALESP26November2026),4% wholebase; SRE15/2025 DOE23December2025:UFESP1January-31December2026 R$38.42 (trinta e oito reais e quarenta e dois centavos); Decreto46655/2002 arts31 §1 item2 (5% timely inheritance payment),33 (below one UFESP); ordinarySãoPaulodomestictransfer; explicitfull-estate/propertyandqualifyingflags")]

/- Minas Gerais, calendar2026 only. Official SEF/MG consolidations fetched28November2026:
Lei14941/2003 arts1,3,10,11 (rate5%, three calendar years of gifts);
https://www.fazenda.mg.gov.br/empresas/legislacao_tributaria/leis/l14941_2003.html
SHA256 1cb72d3c6120b9386d635d7608a5007d19dd4a0766e44b5ced3f865998b034d8.
Decreto43981/2005 arts6,22,23 §§1-2,23-A,24:
https://www.fazenda.mg.gov.br/empresas/legislacao_tributaria/decretos/d43981_2005.html
SHA256 ac7eb73b96940a397cdcbcafc016412261b0f58de8a0f1707791ea7fed5c5e85.
Art6I(a/b): "40.000" UFEMG full residential property; "48.000" UFEMG whole estate;
art6II(a): gifts "não ultrapasse 10.000" UFEMG; art23: "desconto de 15%" with payment
and truthful declaration within90days; art23-A: gifts "até 90.000" UFEMG, "desconto de 50%"
if paid "antes do início da ação fiscal". Art24: "período de três anos civis".
Res5969/2025 art1, published29November2025: "Ufemg para o exercício de 2026 será de R$ 5,7899".
https://www.fazenda.mg.gov.br/empresas/legislacao_tributaria/resolucoes/2025/rr5969_2025.html
SHA256 71309612e0b591c92988100a4c8b9cdf7aea413b7afa1d53cbe9e3c01f5261a1.
Complete2026 facts include2026 valuation/payment and relevant2024-2026 gift history,
prior amounts at2026UFEMG equivalence and prior principal paid. The2025-specific flags
cannot establish2026 facts. Domestic nexus, full ownership, homologated market value,
no other exemption/credit, and qualifying asset facts are explicit inputs; incomplete,
foreign, usufruct, pension, penalties and interest cases need further rules. -/
def mgUfemg2026Ticks : Int := 57899

def mgFacts26 (g : CanonGlobal) (t : Transfer) (j : Lean.Json) : Bool :=
  g.year == 2026 && TaxKernel.K.«region».str g.raw == "MG"
  && TaxKernel.K.«brMgDomesticTaxNexusConfirmed».bool g.raw
  && TaxKernel.K.«mgComplete2026TransferFacts».bool j
  && TaxKernel.K.«mgHomologatedMarketValueConfirmed».bool j
  && TaxKernel.K.«mgPaymentAndValuationIn2026».bool j
  && TaxKernel.K.«mgNoOtherExemptionsOrCredits».bool j
  && TaxKernel.K.«fullOwnership».bool j && TaxKernel.K.«declaredValueIsNet».bool j
  && TaxKernel.K.«assetCountry».str j == "BR" && (TaxKernel.K.«date».str j).startsWith "2026-"
  && (TaxKernel.K.«assetKind».str j == "deposits" || TaxKernel.K.«assetKind».str j == "home"
      || TaxKernel.K.«assetKind».str j == "householdGoods")
  && (TaxKernel.K.«donorState».str j == "" || TaxKernel.K.«donorState».str j == "MG")
  && t.homeValue == 0 && t.businessValue == 0
  && (if t.kind == .gift then TaxKernel.K.«mgCompleteGiftHistory3CalendarYears».bool j
      && decide (TaxKernel.K.«mgPriorGiftValueAt2026Ufemg».int j (-1) >= 0)
      && decide (TaxKernel.K.«mgPriorPrincipalTaxPaid».int j (-1) >= 0)
    else t.prior.isEmpty)

def mgDue26 (t : Transfer) (j : Lean.Json) : Int :=
  let gift := t.kind == .gift
  let base := pos t.statutoryValue + if gift then pos (TaxKernel.K.«mgPriorGiftValueAt2026Ufemg».int j) else 0
  let household := TaxKernel.K.«assetKind».str j == "householdGoods"
    && TaxKernel.K.«mgEligibleHouseholdGoodsNoDeclarableOrInsuredArt».bool j
  let home := !gift && TaxKernel.K.«assetKind».str j == "home"
    && TaxKernel.K.«mgSoleResidentialPropertyInEstate».bool j
    && decide (TaxKernel.K.«mgWholeResidentialPropertyValue».int j (-1) >= pos t.statutoryValue)
    && decide (TaxKernel.K.«mgWholeEstateValueExcludingHouseholdGoods».int j (-1) >= TaxKernel.K.«mgWholeResidentialPropertyValue».int j)
    && decide (TaxKernel.K.«mgWholeResidentialPropertyValue».int j * 10000 <= 40000 * mgUfemg2026Ticks)
    && decide (TaxKernel.K.«mgWholeEstateValueExcludingHouseholdGoods».int j * 10000 <= 48000 * mgUfemg2026Ticks)
  let exempt := household || home || (gift && decide (base * 10000 <= 10000 * mgUfemg2026Ticks))
  let factor := if gift && decide (base * 10000 <= 90000 * mgUfemg2026Ticks)
      && TaxKernel.K.«mgPaidBeforeFiscalAction».bool j then 5000
    else if !gift && TaxKernel.K.«mgPaidWithin90Days».bool j && TaxKernel.K.«mgDeclarationWithin90Days».bool j
      && TaxKernel.K.«mgDeclarationTruthful».bool j then 8500 else 10000
  -- Lei14941 art10: "alíquota de 5% (cinco por cento)"; Decreto43981 arts23/23-A discounts.
  let principal := if exempt then 0 else divR .down (base * 500 * factor) (BP * BP)
  pos (principal - if gift then pos (TaxKernel.K.«mgPriorPrincipalTaxPaid».int j) else 0)

def mgCharges26 (g : CanonGlobal) : List Charge :=
  (g.transfers.zipIdx.filter fun (t,i) => mgFacts26 g t ((TaxKernel.K.«transfers».arr g.raw).getD i Lean.Json.null)).map fun (t,i) =>
    let j := (TaxKernel.K.«transfers».arr g.raw).getD i Lean.Json.null
    charge .estate "ITCD (Minas Gerais2026)" (pos t.statutoryValue) id (fun _ => mgDue26 t j)
      (event := s!"{if t.kind == .gift then "gift" else "inheritance"} {i+1}") (level := .state)
      (statute := "Lei MG14941/2003 arts1-4,10,11; Decreto43981/2005 arts6,22-24; Res5969/2025 art1; qualified2026 market values/history/payment")

def itcmdF : Family :=
  { name := "4300 ITCMD (São Paulo and Minas Gerais2026)", covers := [.estate],
    run := fun _ g _ => charges26 g ++ mgCharges26 g }

def unsupported (args : List String) (g : CanonGlobal) : List String :=
  if g.transfers.isEmpty then BrGlobal.Property.unsupported args g else
  if TaxKernel.K.«region».str g.raw == "MG" then
    ["ITCD Minas Gerais2026: domestic nexus, mgComplete2026TransferFacts, homologated market value and mgPaymentAndValuationIn2026 required; gifts require complete2024-2026 history at2026UFEMG equivalence and prior principal. Residential exemptions use full property/estate values; eligible household goods exclude declarable or insured art. Year2025 fact flags do not assert2026 eligibility; foreign nexus, usufruct, pension, interest and penalties need further rules."] else
    ["ITCMD2026: ordinary São Paulo domestic full-value transfers only; donorStateSP asserts this input convention, other states need separate rules. Property value is at least suppliedIPTU/ITR assessment; suppliedbookValue denotes qualifying unlistedshares. Same-donor/donee annualgiftpriorvalue/priorpayment and whole-estate deposit/property facts are required. householdGoods exemption requires itcmdQualifyingHouseholdGoods asserting art6I(c) goods furnishing a qualifying art6I(a/b) property. Usufruct fractions, foreign nexus, full immunity/classification, valuation timing, penalties and settlement need further facts."] ++
    ["ITCMD2026: pensionPlan asserts a VGBL/PGBL benefit paid to a beneficiary on the holder's death (STF Tema 1214); a lifetime gift is not this benefit"]

end BrGlobal.Y2026.Property
