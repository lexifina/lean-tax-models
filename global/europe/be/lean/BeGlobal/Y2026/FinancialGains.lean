import BeGlobal.Y2026.Pit.Basic
import TaxKernel.Keys
import TaxKernel.KeyRead
import BeGlobal.FamilyIds

/-! Belgium, income2026: ordinary financial gains under CIR92 art90(9)(c).
Official originals, dates, hashes and every condition: owners/BE/FINANCIAL_GAIN_SOURCES.json.
The flags attest the classification, net annual basis and separate-assessment comparison;
the module does not derive those facts from an undifferentiated capitalGains amount.
-/
namespace BeGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def ordinaryFinancialGainReady (c : HouseholdLine) : Bool :=
  c.year == 2026 && c.adults.length == 1 && c.children.isEmpty &&
    !(c.bool? "nonResident").getD false &&
    (c.bool? "beOrdinaryFinancialSecuritiesGainConfirmed").getD false &&
    (c.bool? "beFinancialGainNetBasisConfirmed").getD false &&
    (c.bool? "beFinancialGainSeparateAssessmentConfirmed").getD false

/-- Plus-values internes (3 Dec 2026). CIR 92 art. 90, al. 1er, 9°, a), as replaced by the loi du 6 avril 2026
introduisant un impôt sur les plus-values sur les actifs financiers (Moniteur belge 21 avril 2026, read 3 Dec 2026),
effective 1 January 2026: gains on shares sold «par un cédant qui, à lui seul ou avec son conjoint, ses
descendants, ascendants et collatéraux jusqu'au deuxième degré inclusivement et ceux de son conjoint, exerce sur le
cessionnaire un contrôle direct ou indirect»; art. 171, 1°, a): «au taux de 33 %». The exempt first tranche of
art. 96/2, al. 1er, 2° is for the gains of 9°, c) only, so none is deducted. The household states the fact with
`beGainSaleToControlledCompany` (beside the three confirmations of the net gain). -/
def internalGain26 (c : HouseholdLine) : Bool := (c.bool? "beGainSaleToControlledCompany").getD false

/-- CIR1712(e), effective1January2026: «2° au taux de 10 %»;
«les plus-values visées à l'article 90, alinéa 1er, 9°, c)».
CIR96/2al1(2): «la première tranche de 4.855 euros» (base amount);
SPF AI2027 publication3August2026: «Première tranche exonérée de plus-values
sur actifs financiers visées à l’article90,alinéa1er,9°,c)»: indexed«10.000».
The net input is annual whole EUR before that EUR10000 allowance, for one taxpayer.
No earlier-year allowance carry exists in the first year of this new exemption. -/
def ordinaryFinancialGainTaxCents (c : HouseholdLine) : Int :=
  if ordinaryFinancialGainReady c then
    if internalGain26 c then 33 * max 0 c.capitalGains else
    let base := max 0 (100 * c.capitalGains - 1000000)
    base / 10
  else 0

def fixOrdinaryFinancialGain26 (c : HouseholdLine) (o : Out) : Out :=
  if c.year != 2026 || c.capitalGains == 0 then o else
  let notes := o.unsupported.filter (fun s => !s.startsWith "capitalGains:")
  if !ordinaryFinancialGainReady c then
    { o with unsupported := notes ++
      ["capitalGains: income2026 CIR92art90(9)(c),92,96/2,102 and171; financial-asset class, net annual basis, taxpayer allocation, exemptions and assessment comparison are required; amount not computed for this profile"] }
  else
    let gain := max 0 (100 * c.capitalGains)
    let allowance := if internalGain26 c then 0 else min gain 1000000
    let tax := ordinaryFinancialGainTaxCents c
    match o.detail.lookup "federalCents" with
    | some (Json.num fed) =>
      let federal := fed.mantissa + tax
      { o with
        incomeTax := BETax26.euros federal,
        detail := (o.detail.map fun (k, v) =>
          if k == "federalCents" then Out.d k federal else (k, v)) ++
          [Out.d "financialGainNetCents" gain,
           Out.d "financialGainExemptCents" allowance,
           Out.d "financialGainTaxableCents" (gain - allowance),
           Out.d "financialGainTaxCents" tax],
        unsupported := notes ++
          ["Income2026 ordinary financial securities gains: single resident taxpayer without children; caller confirms CIR90(9)(c)/92(1)(a) securities class, article102 net annual EUR basis and article171 separate-assessment comparison, and excludes other article96/2 exemptions. Insurance/crypto/currency/gold and other profiles are not computed. Basis/valuation/loss and assessment facts are inputs. CIR466 excludes the article90(9)(c) tax from municipal additions."] }
    | _ =>
      { o with unsupported := notes ++ ["capitalGains: federal cents unavailable; amount not computed"] }

/-- CIR92 arts. 90 al.1 9° c), 92 §1 a), 96/2 al.1 2°, 102 §1,
171 2° e), 466; income year 2026 only. Art. 90: «c) d'actifs financiers,
en dehors des cessions visées aux a) et b)»; art. 102: «la différence
positive entre le prix ou la valeur reçu ... et la valeur d'acquisition»;
art. 171: «2° au taux de 10 % ... e) les plus-values visées à l'article
90, alinéa 1er, 9°, c)». SPF AI2027 publishes the indexed art. 96/2
«Première tranche exonérée ... 10.000». Art. 466 excludes this charge
from the ordinary communal surcharge base. Official held sources, version
2026-04-06 (CIR92) and 2026-08-03 (SPF AI2027), URLs and SHA256 in
owners/BE/FINANCIAL_GAIN_SOURCES.json. The narrow profile fixes the
separate-versus-progressive comparison by requiring no other income.
2025 has no corresponding general listed-share gain tax. -/
def ordinaryListedGainReady (g : CanonGlobal) : Bool :=
  if g.year != 2026 || g.entity != .household ||
      g.household.adults.length != 1 || !g.household.children.isEmpty ||
      g.household.gross != 0 || g.household.interest != 0 ||
      g.household.dividends != 0 || g.household.capitalGains != 0 ||
      g.household.rentalIncome != 0 || g.household.charitable != 0 ||
      g.household.pensionContributions != 0 || !g.incomes.isEmpty ||
      !g.assets.isEmpty || !g.household.adults.all (fun a => a.age < 65) ||
      (g.household.bool? "nonResident").getD false then false
  else
    match g.disposals with
    | [d] =>
      let j := (TaxKernel.K.«disposals».arr g.raw).getD 0 Json.null
      d.kind == .listedShares && d.person == 0 &&
        0 <= d.stakeBp && d.stakeBp < 2000 &&
        0 <= d.cost && d.costs == 0 && 0 <= d.proceeds &&
        -- CIR92 art. 171 requires comparison with global assessment. For a
        -- single under-65 adult with no other income or deductions, the
        -- indexed AI2027 art. 130 bracket «16.720» and basic exemption
        -- «11.550» make 10% favorable once this gain exceeds EUR30,000
        -- (EUR20,000 taxable after art. 96/2). Smaller positive bases need
        -- an explicit separate-assessment confirmation; exempt gains owe 0.
        0 <= d.gain && (d.gain <= 10000 || d.gain >= 30000 ||
          (g.household.bool? "beFinancialGainSeparateAssessmentConfirmed").getD false) &&
        (d.acquiredYear == 2026 ||
          dateYear? (TaxKernel.K.«acquiredDate».str j) == some 2026 ||
          dateYear? (TaxKernel.K.«purchaseDate».str j) == some 2026) &&
        dateYear? (TaxKernel.K.«date».str j) == some 2026 &&
        !TaxKernel.K.«professional».bool j && !TaxKernel.K.«speculative».bool j &&
        !TaxKernel.K.«buyerRelated».bool j
    | _ => false

def ordinaryListedGainFamily : Family :=
  { name := "1100 2026 ordinary listed-share financial gain", id := some BeGlobal.FamilyIds.fam11002026OrdinaryListedShareFinancialG,
    covers := [.pit],
    run := fun _ g _ =>
      if !ordinaryListedGainReady g then [] else
        match g.disposals with
        | [d] =>
          let taxable := max 0 (d.gain - 10000)
          [charge .pit "Impôt fédéral sur plus-value d'actions cotées"
            taxable id (fun b => (b + 5) / 10)
            (event := "disposal 1") (onDisposal := true)
            (statute := "CIR92arts90al1(9c),92§1a,96/2al1(2),102§1,171(2e),466;income2026;listed shares acquired and sold in2026;indexedAI2027allowanceEUR10000;separate10percent;nootherincome;Fisconet/AI2027 official sources owners/BE/FINANCIAL_GAIN_SOURCES.json")]
        | _ => [] }

/-- CDTD arts. 184 § 1er, 185 § 2/1, 187/1 (Justel mise à jour 01.06.2026):
8 % anticipative tax on theoretical surrender value or savings balance of a pension-savings
insurance contract or collective/individual savings account at age 60 (or 10th anniversary >= 60). -/
def longTermSavingsTaxFamily : Family :=
  { name := "1100 2026 taxe sur l'épargne à long terme (épargne-pension)",
    covers := [.pit],
    run := fun _ g _ =>
      if g.year != 2026 || g.entity != .household then [] else
      let base := TaxKernel.K.«beLongTermSavingsTaxBase».int g.raw
      if base <= 0 || !g.household.adults.any (fun a => a.age >= 60) then [] else
        [charge .pit "Taxe sur l'épargne à long terme (épargne-pension)"
          base id (fun b => (b * 8 + 50) / 100)
          (statute := "CDTD arts. 184 § 1er, 185 § 2/1, 187/1 (Justel 01.06.2026): 8 % taxe sur l'épargne à long terme at age 60")] }

end BeGlobal.Y2026
