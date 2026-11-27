import BrGlobal.Pit

/-!
# BR 2025: São Paulo inheritance and gift tax

* ITCMD: Lei SP10.705/2000 current text and official UFESP2025 communication read in ot3; conditions and limits below.
-/

namespace BrGlobal.Property
open TaxKernel TaxKernel.Global AmerCommon BrGlobal

/-! ## São Paulo ITCMD, domestic transfers in2025
Lei10.705/2000 arts2,5,6,9,12,16 (current wording effective2002):
https://www.al.sp.gov.br/repositorio/legislacao/lei/2000/lei-10705-28.12.2000.html
UFESP2025R$37.02, ComunicadoDICAR88/2024, DOE18-12-2024:
https://legislacao.fazenda.sp.gov.br/Paginas/Comunicado-DICAR-88-de-2024.aspx
4% of the entire market-value base above a full exemption, not a marginal allowance.
Gift exemption R$92550 per donor/donee/calendar year. Financial inheritance exemption R$37020
uses the complete estate's deposits/investments. A transmitted share above R$37020 proves this exemption inapplicable; otherwise supply itcmdEstateDepositsValue when assetKind=deposits.
Home/property flags assert residence/no-other-property or sole-property conditions; itcmdPropertyValue is the full property value, not the recipient share. itcmdEstateGoodsValue is the complete eligible goods aggregate. Missing whole-value facts do not grant these exemptions.
itcmdQualifiedExempt asserts the art5 immunity or art6 authorized entity/social-housing exemption.
Spouse is not automatically exempt: the transmitted value excludes the recipient's own community share.
Debts are not deducted (art12). Same-year cumulative gift value and tax already paid require
itcmdSameYearPriorValue and itcmdPriorTaxPaid when prior records exist; cross-year totals are not inferred.
Other states, foreign situs/residency, late-payment additions and the art17 timely-payment discount
need further facts/read rules. Neither these nor exemptions are inferred from an arbitrary charity label.
-/
def ufesp2025Cents : Int := 3702

/-- STF Tema 1214, RE 1.363.013, thesis fixed 2024-12-13: “É inconstitucional a incidência
do ... ITCMD sobre o repasse aos beneficiários de valores e direitos relativos ao plano vida gerador
de benefício livre (VGBL) ou ao plano gerador de benefício livre (PGBL) na hipótese de morte do titular”.
Official STF page, fetched 2026-11-26:
https://portal.stf.jus.br/jurisprudenciaRepercussao/verAndamentoProcesso.asp?incidente=6318604&numeroProcesso=1363013&classeProcesso=RE&numeroTema=1214
SHA-256 bf7bc87ad7c5e8d8b442dd06f5942dff7ee24b65e26ff86e87d12494c668f035.
The input registry defines pensionPlan as VGBL/PGBL paid to a beneficiary on the holder's death;
the inheritance-kind check excludes lifetime gifts. -/
def itcmdEligible25 (t : Transfer) (raw : Lean.Json) : Bool :=
  if t.kind == .inheritance && boolField raw "pensionPlan" then true else
  (t.relation != .charity || boolField raw "itcmdQualifiedExempt" || boolField raw "itcmdOrganizationTaxable") &&
  (t.kind != .inheritance || strField raw "assetKind" != "deposits" ||
    -- Lei10705Art6I(d): estatefinancialaggregate >= actualtransmittedbankshare.
    -- A share above1000UFESP already rules out that exemption; no fullaggregate needed.
    decide (pos t.statutoryValue * 100 > 1000 * ufesp2025Cents) ||
    decide (pos t.statutoryValue ≤ intField raw "itcmdEstateDepositsValue" (-1))) &&
  (t.kind != .gift || t.prior.isEmpty ||
    (decide (0 ≤ intField raw "itcmdSameYearPriorValue" (-1)) && decide (0 ≤ intField raw "itcmdPriorTaxPaid" (-1))))

def itcmdExempt25 (t : Transfer) (raw : Lean.Json) (base : Int) : Bool :=
  (t.kind == .inheritance && boolField raw "pensionPlan") ||
  boolField raw "itcmdQualifiedExempt" || boolField raw "itcmdOwnCommunityShare" ||
  (if t.kind == .gift then decide (base * 100 ≤ 2500 * ufesp2025Cents) else
    let k := strField raw "assetKind"
    (k == "deposits" && decide (pos t.statutoryValue ≤ intField raw "itcmdEstateDepositsValue" (-1)) &&
       decide (intField raw "itcmdEstateDepositsValue" * 100 ≤ 1000 * ufesp2025Cents)) ||
    ((k == "home" || k == "realEstate") &&
      ((boolField raw "itcmdFamilyResidentNoOtherProperty" && decide (pos t.statutoryValue ≤ intField raw "itcmdPropertyValue" (-1)) && decide (intField raw "itcmdPropertyValue" * 100 ≤ 5000 * ufesp2025Cents)) ||
       (boolField raw "itcmdSolePropertyTransmitted" && decide (pos t.statutoryValue ≤ intField raw "itcmdPropertyValue" (-1)) && decide (intField raw "itcmdPropertyValue" * 100 ≤ 2500 * ufesp2025Cents)))) ||
    -- Lei SP 10.705/2000 art. 6º I "c" (Lei 10.992/2001, ALESP compiled text, in force 2025 & 2026):
    -- "de ferramenta e equipamento agrícola de uso manual, roupas, aparelho de uso doméstico e demais bens móveis
    -- de pequeno valor que guarneçam os imóveis referidos nas alíneas anteriores, cujo valor total não ultrapassar
    -- 1.500 (mil e quinhentas) UFESPs" — requires itcmdQualifyingHouseholdGoods (matching Y2026/Property.lean).
    (k == "householdGoods" && boolField raw "itcmdQualifyingHouseholdGoods" &&
       decide (pos t.statutoryValue ≤ intField raw "itcmdEstateGoodsValue" (-1)) &&
       decide (intField raw "itcmdEstateGoodsValue" * 100 ≤ 1500 * ufesp2025Cents)) ||
    (k == "employmentEntitlement"))

/-- Lei SP 10.705/2000 art. 34: “Fica dispensado o recolhimento de imposto que,
relativamente a cada contribuinte, resultar inferior a 1 (uma) UFESP”; this collection
floor does not depend on payment-date facts. Official ALESP compiled text read 2026-11-26:
https://www.al.sp.gov.br/repositorio/legislacao/lei/2000/lei-10705-28.12.2000.html
Decreto 46.655/2002 art. 31 §1 item 2 grants “desconto de 5% (cinco por cento) ...
recolhido no prazo de 90 (noventa) dias”; only that discount needs complete payment facts.
https://legislacao.fazenda.sp.gov.br/Paginas/dec46655.aspx
Comunicado DICAR 88/2024, DOE 18-12-2024: “para o período de 1º de janeiro a 31 de dezembro
de 2025, será de R$ 37,02 (trinta e sete reais e dois centavos)”. Official copy
Y26C/sources/BR_UFESP_2025_ORIGIN.html, SHA-256 f5b036855e006789cced97ca206bc5d4693354550010bf9f5302452f5f26f23e.
Compare the unrounded principal with the year's UFESP before whole-R$ output precision;
multiple taxable events of one contributor are not aggregated here. -/
def itcmdPayment25 (t : Transfer) (raw : Lean.Json) (base : Int) (singleRecipientRecord : Bool := true) : Int :=
  if itcmdExempt25 t raw base then 0 else
  let timely := t.kind == .inheritance && boolField raw "itcmdCompletePaymentFacts" &&
    decide (0 ≤ intField raw "itcmdPaymentDaysAfterOpening" (-1)) &&
    decide (intField raw "itcmdPaymentDaysAfterOpening" ≤ 90) &&
    !boolField raw "itcmdRetificationAfter90Days"
  let ticks := base * 400 * (if timely then 9500 else 10000)
  if singleRecipientRecord && ticks * 100 < ufesp2025Cents * BP * BP then 0
  else divR .down ticks (BP * BP)

def itcmdDue25 (t : Transfer) (raw : Lean.Json) (singleRecipientRecord : Bool := true) : Int :=
  let prior := if t.kind == .gift then pos (intField raw "itcmdSameYearPriorValue") else 0
  let base := pos t.statutoryValue + prior
  let gross := itcmdPayment25 t raw base singleRecipientRecord
  pos (gross - if t.kind == .gift then pos (intField raw "itcmdPriorTaxPaid") else 0)

/- Minas Gerais domestic inheritance/gifts in 2025. Lei14941/2003 arts1-4,
10 (5% from28March2008),11 (three calendar years of gifts to the same recipient),
Decreto43981/2005 arts6,22,23 (15% discount with truthful declaration and payment
within90days),23-A (50% discount for gifts at/below90000UFEMG paid before fiscal
action),24 (aggregation and prior principal paid). Res5850/2024 art1 sets
UFEMG2025R$5.5310. Values and payments must be wholly2025; prior gift bases must
be supplied at2025UFEMG equivalence, with all relevant2023-2025 gifts included.
The residential exemption tests the full property and full partitionable estate,
excluding eligible household goods; manual household/agricultural items need
their supplied qualification, excluding declarable or specifically insured art.
No foreign nexus, usufruct, pension plan, penalties or incomplete valuation facts.
https://www.fazenda.mg.gov.br/empresas/legislacao_tributaria/leis/l14941_2003.html
https://www.fazenda.mg.gov.br/empresas/legislacao_tributaria/decretos/d43981_2005.html
https://www.fazenda.mg.gov.br/empresas/legislacao_tributaria/resolucoes/2024/rr5850_2024.html -/
def mgUfemg2025Ticks : Int := 55310

def mgFacts25 (g : CanonGlobal) (t : Transfer) (j : Lean.Json) : Bool :=
  g.year == 2025 && strField g.raw "region" == "MG"
  && boolField g.raw "brMgDomesticTaxNexusConfirmed"
  && boolField j "mgComplete2025TransferFacts"
  && boolField j "mgHomologatedMarketValueConfirmed"
  && boolField j "mgPaymentAndValuationIn2025"
  && boolField j "mgNoOtherExemptionsOrCredits"
  && boolField j "fullOwnership" && boolField j "declaredValueIsNet"
  && strField j "assetCountry" == "BR" && (strField j "date").startsWith "2025-"
  && (strField j "assetKind" == "deposits" || strField j "assetKind" == "home"
      || strField j "assetKind" == "householdGoods")
  && (strField j "donorState" == "" || strField j "donorState" == "MG")
  && t.homeValue == 0 && t.businessValue == 0
  && (if t.kind == .gift then boolField j "mgCompleteGiftHistory3CalendarYears"
      && decide (intField j "mgPriorGiftValueAt2025Ufemg" (-1) >= 0)
      && decide (intField j "mgPriorPrincipalTaxPaid" (-1) >= 0)
    else t.prior.isEmpty)

def mgDue25 (t : Transfer) (j : Lean.Json) : Int :=
  let gift := t.kind == .gift
  let base := pos t.statutoryValue + if gift then pos (intField j "mgPriorGiftValueAt2025Ufemg") else 0
  let household := strField j "assetKind" == "householdGoods"
    && boolField j "mgEligibleHouseholdGoodsNoDeclarableOrInsuredArt"
  let home := !gift && strField j "assetKind" == "home"
    && boolField j "mgSoleResidentialPropertyInEstate"
    && decide (intField j "mgWholeResidentialPropertyValue" (-1) >= pos t.statutoryValue)
    && decide (intField j "mgWholeEstateValueExcludingHouseholdGoods" (-1) >= intField j "mgWholeResidentialPropertyValue")
    && decide (intField j "mgWholeResidentialPropertyValue" * 10000 <= 40000 * mgUfemg2025Ticks)
    && decide (intField j "mgWholeEstateValueExcludingHouseholdGoods" * 10000 <= 48000 * mgUfemg2025Ticks)
  let exempt := household || home || (gift && decide (base * 10000 <= 10000 * mgUfemg2025Ticks))
  let factor := if gift && decide (base * 10000 <= 90000 * mgUfemg2025Ticks)
      && boolField j "mgPaidBeforeFiscalAction" then 5000
    else if !gift && boolField j "mgPaidWithin90Days" && boolField j "mgDeclarationWithin90Days"
      && boolField j "mgDeclarationTruthful" then 8500 else 10000
  let principal := if exempt then 0 else divR .down (base * 500 * factor) (BP * BP)
  pos (principal - if gift then pos (intField j "mgPriorPrincipalTaxPaid") else 0)

def mgCharges25 (g : CanonGlobal) : List Charge :=
  (g.transfers.zipIdx.filter fun (t,i) => mgFacts25 g t ((arrField g.raw "transfers").getD i Lean.Json.null)).map fun (t,i) =>
    let j := (arrField g.raw "transfers").getD i Lean.Json.null
    charge .estate "ITCD (Minas Gerais2025)" (pos t.statutoryValue) id (fun _ => mgDue25 t j)
      (event := s!"{if t.kind == .gift then "gift" else "inheritance"} {i+1}") (level := .state)
      (statute := "Lei MG14941/2003 arts1-4,10,11; Decreto43981/2005 arts6,22-24; Res5850/2024 art1; qualified2025 market values/history/payment")

/-! Lei SP 10.705/2000, current ALESP compiled text, arts. 3 §§ 1-2, 9 § 1, 13 I,
14 § 3, 16; https://www.al.sp.gov.br/repositorio/legislacao/lei/2000/lei-10705-28.12.2000.html
Held official text read 2026-11-26, SHA-256 of Y26C/sources/BR_ALESP_ITCMD_CURRENT.txt:
3746016fed2fc978f305c3fc5db67f2a9a7914038bd55556e4bf7fe540f4f523.
Art. 3 § 1: “bem imóvel ... situado no Estado”; § 2: movable where the proceeding occurs here
or the donor is domiciled here. The registry donorState identifies the applicable state by these
facts. Art. 9 § 1: “valor de mercado ... na data”; art. 13 I: urban property at least IPTU value;
art. 14 § 3: untraded shares/quotas may use “respectivo valor patrimonial”;
art. 16: “O imposto é calculado aplicando-se a alíquota de 4% (quatro por cento)”.
The optional Cover family formerly booked a second charge on donorState=SP; the main family now
handles this valuation and is the sole 2025 São Paulo ITCMD charge. Without a transfer's
donorState, only an unstated or São Paulo top-level region uses the São Paulo convention:
an explicitly stated other State has no São Paulo charge under art. 3 §§ 1-2. -/
def itcmdCharges25 (g : CanonGlobal) : List Charge :=
  if g.year != 2025 then [] else
  let place := strField g.raw "region"
  let mg := place == "MG"
  let spCharges : List Charge := (g.transfers.zipIdx).flatMap fun (t, i) =>
    let raw := (arrField g.raw "transfers").getD i Lean.Json.null
    let k := strField raw "assetKind"
    let valuation := if k == "unlistedShares" && intField raw "bookValue" (-1) >= 0 then
      intField raw "bookValue"
    else if k == "home" || k == "realEstate" || k == "land" then
      max (pos t.value) (pos t.statutoryValue)
    else t.statutoryValue
    let valued : Transfer := { t with assessed := valuation }
    let state := strField raw "donorState"
    if (if state == "" then place != "" && place != "SP" else state != "SP") ||
       !itcmdEligible25 valued raw then [] else
    [charge .estate "ITCMD (São Paulo)" (pos valued.statutoryValue) id
      (fun _ => itcmdDue25 valued raw ((g.transfers.filter (·.person == valued.person)).length == 1))
      (event := s!"{if valued.kind == .gift then "gift" else "inheritance"} {i+1}") (level := .state)
      (statute := "Lei SP10.705/2000 arts2,5,6,9,12,16 (4% whole base); ComunicadoDICAR88/2024 (UFESP2025R$37.02)")]
  (if mg then mgCharges25 g else []) ++ spCharges

def itcmdF : Family :=
  { name := "4300 ITCMD (São Paulo2025)", covers := [.estate], run := fun _ g _ => itcmdCharges25 g }

def families : List Family := [itcmdF]

def absent : List Absent :=
  [{ oecd := .wealth, why := "Not levied (convention R5-3k-G): Constituição art. 150 I: \"exigir ou aumentar tributo sem lei que o estabeleça\"; Constituição art. 153 VII: \"grandes fortunas, nos termos de lei complementar\". The tax on grandes fortunas of art. 153 VII needs a lei complementar, which has not been enacted; no law read in this build levies a recurrent tax on net wealth (laws read include: Lei SP 6.374/1989 art. 34; Lei 10.637/2002 art. 2; Lei municipal 13.701/2003 art. 16; TIPI (Decreto 11.158/2022), RFB consolidated table updated to ADE RFB 5/2026 (no chapter 22 or 24 change noted after 2022): 2202.10.00 / 2202.99.00 2,6 %; Decreto 7.212/2010 art. 212-B (Decreto 12.127/2024); Lei 10.336/2001 art. 5)." }]

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  -- Preserve the existing income-only2025 global output when no property event is supplied.
  when g.transfers.isEmpty "Inheritance, gift and wealth taxes: statute not reached in a dated form (incomplete): not computed"
  ++ when (!g.transfers.isEmpty && strField g.raw "region" == "MG") "ITCD Minas Gerais2025: supplied domestic nexus, complete market valuation and2025payment/history facts required; residential exemption uses whole property/estate, eligible household goods exclude declarable or insured art; international, usufruct, pension, interest and penalties need further rules"
  ++ when (!g.transfers.isEmpty && strField g.raw "region" != "MG") "ITCMD2025: São Paulo domestic complete-market-value transfers only; other states/foreign nexus, usufruct fractions, timing/interest/discount and specific exemption facts require further inputs; debts not deducted; charity requires itcmdQualifiedExempt or itcmdOrganizationTaxable; bank-deposit shares at/below R$37020 need complete itcmdEstateDepositsValue; higher shares disqualify the estate financial exemption by their lower bound; gifts with prior records need itcmdSameYearPriorValue and itcmdPriorTaxPaid"


#guard itcmdDue25 { kind := .gift, value := 92550, relation := .child } Lean.Json.null == 0
#guard itcmdDue25 { kind := .gift, value := 92551, relation := .child } Lean.Json.null == 3702
#guard itcmdDue25 { kind := .inheritance, value := 1000000, relation := .spouse } Lean.Json.null == 40000
#guard itcmdDue25 { kind := .inheritance, value := 1000000, relation := .child } Lean.Json.null == 40000
-- Lei SP 10.705/2000 art. 6º I "c" (2025, 1,500 UFESPs = R$ 55,530): requires itcmdQualifyingHouseholdGoods
#guard itcmdDue25 { kind := .inheritance, value := 50000, relation := .child } (Lean.Json.mkObj [("assetKind", "householdGoods"), ("itcmdEstateGoodsValue", (50000 : Int))]) == 2000
#guard itcmdDue25 { kind := .inheritance, value := 50000, relation := .child } (Lean.Json.mkObj [("assetKind", "householdGoods"), ("itcmdQualifyingHouseholdGoods", true), ("itcmdEstateGoodsValue", (50000 : Int))]) == 0

end BrGlobal.Property
