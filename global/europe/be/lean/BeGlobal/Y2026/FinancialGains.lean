import BeGlobal.Y2026.Pit.Basic

/-! Belgium, income2026: ordinary financial gains under CIR92 art90(9)(c).
Official originals, dates, hashes and every condition
The flags attest the classification, net annual basis and separate-assessment comparison;
the module does not derive those facts from an undifferentiated capitalGains amount.
-/
namespace BeGlobal.Y2026
open TaxKernel Lean

def ordinaryFinancialGainReady (c : Canon) : Bool :=
  c.year == 2026 && c.adults.length == 1 && c.children.isEmpty &&
    !(c.bool? "nonResident").getD false &&
    (c.bool? "beOrdinaryFinancialSecuritiesGainConfirmed").getD false &&
    (c.bool? "beFinancialGainNetBasisConfirmed").getD false &&
    (c.bool? "beFinancialGainSeparateAssessmentConfirmed").getD false

/-- CIR1712(e), effective1January2026: «2° au taux de 10 %»;
«les plus-values visées à l'article 90, alinéa 1er, 9°, c)».
CIR96/2al1(2): «la première tranche de 4.855 euros» (base amount);
SPF AI2027 publication3August2026: «Première tranche exonérée de plus-values
sur actifs financiers visées à l’article90,alinéa1er,9°,c)»: indexed«10.000».
The net input is annual whole EUR before that EUR10000 allowance, for one taxpayer.
No earlier-year allowance carry exists in the first year of this new exemption. -/
def ordinaryFinancialGainTaxCents (c : Canon) : Int :=
  if ordinaryFinancialGainReady c then
    let base := max 0 (100 * c.capitalGains - 1000000)
    base / 10
  else 0

def fixOrdinaryFinancialGain26 (c : Canon) (o : Out) : Out :=
  if c.year != 2026 || c.capitalGains == 0 then o else
  let notes := o.unsupported.filter (fun s => !s.startsWith "capitalGains:")
  if !ordinaryFinancialGainReady c then
    { o with unsupported := notes ++
      ["capitalGains: income2026 CIR92art90(9)(c),92,96/2,102 and171; financial-asset class, net annual basis, taxpayer allocation, exemptions and assessment comparison are required; amount not computed for this profile"] }
  else
    let gain := max 0 (100 * c.capitalGains)
    let allowance := min gain 1000000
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

end BeGlobal.Y2026
