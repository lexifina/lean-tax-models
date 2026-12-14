import EcGlobal.Pit
import TaxKernel.WellFormed

/-!
# Ecuador 2025: impuesto a la renta de sociedades (1200)

Source: LRTI, SRI consolidation (última reforma 24.10.2025; `world/.../ec/src/lrti.txt`).
* **art. 37**: sociedades "aplicarán la tarifa del 25% sobre su base imponible".
* **art. 39**: income of non-residents without a specific withholding rate "pagarán la tarifa general prevista para
  sociedades" (25 %): applied to royalties and services; dividends and interest have specific rules (not read).

**Pass 8 (2026-11-21), withholding on payments abroad:** LRTI art. 39: non-residents' income without a specific rate bears the company rate (25 %), withheld at source (interest, royalties, services); art. 39.2 num. 4 (substituted 28 Aug 2025): dividends to non-residents 10 % (12 %/14 % with a resident beneficial owner). Grade A.
-/

namespace EcGlobal.Corporate
open TaxKernel TaxKernel.Global AmerCommon EcGlobal

def regime : CorpRegime :=
  { name := "Impuesto a la renta (sociedades)", sched := Schedule.flat 2500 }

-- provenance: property (well-formedness of the parameter record)
theorem regime_valid : TaxKernel.Global.CorpRegime.wf regime = true := by decide

def citStatute : String := "LRTI art. 37 (25 %)"

def wht : Wht :=
  { name := "Withholding tax (non-residents)", rules := [{ kind := .royalty, rateBp := 2500, statute := "LRTI art. 39 (general rate for non-residents)" }, { kind := .services, rateBp := 2500, statute := "LRTI art. 39 (general rate for non-residents)" }, { kind := .dividend, rateBp := 1000, statute := "LRTI art. 39.2 num. 4 (as substituted by Ley RO 3S 112, 28 Aug 2025): dividends to non-residents 10 %" }, { kind := .interest, rateBp := 2500, statute := "LRTI art. 39 inc. 1: income of non-residents without a specific rate: the art. 37 company rate (25 %)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

def citF : Family := corpFamily "1200 Impuesto a la renta (sociedades)" (fun _ => regime) (fun _ => citStatute) wht (fun _ => [])

def families : List Family := [citF]

def absent : List Absent :=
  []

def notes : List String := [
  "LRTI arts. 51.1–51.4 (SRI official LRTI consolidation, PDF metadata 2025-10-31; SHA-256 850ced1bc295596c2519dfdae69363f91a19c9e728b7d663e7ca631a064b4a32; https://www.sri.gob.ec/o/sri-portlet-biblioteca-alfresco-internet/descargar/67a341b5-cb7d-4de3-bd9b-b1f0a25b603d/Ley%20de%20R%c3%a9gimen%20Tributario%20Interno.pdf): controlled foreign company (CFC) rule. Conditions: nonresident company or nondomiciled permanent establishment (not modelled); resident Ecuador ultimate beneficiary with effective participation \"igual o mayor al 25%\" and related-party interests aggregated (not modelled); effective foreign tax \"inferior a un sesenta por ciento (60%) a la que corresponda en el Ecuador\" or unknown (not modelled); passive income, or specified commissions/intermediation/technical/administrative/consulting services sourced directly or indirectly in Ecuador (not modelled); income not attributed to an Ecuadorian permanent establishment (not modelled); attribution to the Ecuador-resident beneficiary by effective interest, included in the global return and taxed in the year earned independently of distributions, using the year-end participation (not modelled). This records rule presence only; no CFC computation is implemented. SRI page fetched 2026-11-27 links this consolidation; provision is unchanged for the 2026 key."
] -- LRTI arts. 51.1–51.4; added by RO Suplemento 461, 20 Dec 2023.

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (g.entity == .company) "losses brought forward and interest limitation not modelled: taxable profit = profit + add-backs − exempt income"
  ++ when (g.entity == .company) "LRTI art. 9 num. 24 share-gain exemption rule is present; relief requires shareGainExemptionEligible to certify every statutory condition; resident-company dividends are modelled and other participation exemptions are not modelled"
  ++ when (g.entity == .company) "LRTI arts. 51.1-51.4 CFC attribution rule is present; CFC eligibility tests, foreign-tax comparison, income sourcing and beneficiary attribution are not modelled"
  ++ when (g.entity == .company) "reduced rates (art. 37 second paragraph, reinvestment, micro and small enterprises) and the tax haven surcharge not modelled"
  ++ when (g.entity == .company && !g.company.paymentsAbroad.isEmpty) "LRTI art. 39 (tax-haven recipients: the top personal rate), art. 39.2 num. 4-5 (12 %/14 % where the beneficial owner is resident in Ecuador or the shareholding is not reported) and the art. 13 deductibility conditions for foreign interest not modelled"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard regime.citTax { profit := 1000000 } == 250000
#guard wht.amount { kind := .royalty, amount := 1000000 } == 250000
#guard wht.amount { kind := .services, amount := 1000000 } == 250000
#guard wht.amount { kind := .dividend, amount := 1000000 } == 100000
#guard wht.amount { kind := .interest, amount := 1000000 } == 250000

/- "The WHT rate upon dividend distribution is 10% of the distributed amount"; "Payments made abroad to non-resident individuals and companies are subject to a 25% WHT" (PwC Ecuador, Corporate - Withholding taxes, last reviewed 23 Jul 2026). Order: royalty, services, dividend, interest. -/
-- provenance: independent (secondary: PwC, Worldwide Tax Summaries Ecuador, 2026)
#guard wht.rules.map (·.rateBp) == [2500, 2500, 1000, 2500]

end EcGlobal.Corporate
