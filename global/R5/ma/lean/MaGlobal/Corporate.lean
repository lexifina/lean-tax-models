import TaxKernel.Global
import R5Common
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Morocco 2025: impôt sur les sociétés (1200), cotisation minimale, retenues à la source

Source: CGI 2025 (DGI edition; `law/cgi2025fr.txt`):
* art. 19-I (LF 50-22): A 20 %, B 35 % for net profit ≥ 100 000 000; art. 247-XXXVII-A transitional rates for the
  financial year opened from 1 January 2025: 1) profit ≤ 300 000: 17,50 %; 300 001-1 000 000: 20 %; 5) profit above
  1 000 000 and below 100 000 000: 22,75 %; profit ≥ 100 000 000: 34 %; 6) credit institutions and insurers 39,25 %.
  The rate is a proportional rate on the whole profit chosen by its size (not marginal bands).
* art. 6-I-B-6°: “Les sociétés de services ayant le statut " Casablanca Finance City"”, excluding credit
  institutions and insurers, have five exempt fiscal years, ending in any case 60 months after formation.
* art. 19-I-B-1) excludes qualifying status companies from the 35 % tier. Art. 247-XXXVII-A-2°:
  “18,75%, au titre de l’exercice ouvert à compter du 1er janvier 2025 ; 20%, au titre de l’exercice ouvert
  à compter du 1er janvier 2026.” The post-exemption flag asserts service status, non-financial category,
  the end of the five-year/60-month exemption and continuing status; these facts are not derived.
* art. 144-I-A: “La cotisation minimale est un minimum d’imposition ... même en l’absence de bénéfice.”
  Art. 144-I-C-1° exempts non-concessionaire companies for “les trente-six (36) premiers mois suivant la date
  du début de leur exploitation”, ending at “l’expiration des soixante (60) premiers mois ... la date de
  constitution”. `minimumContributionInitialExemption` asserts all those conditions.
* art. 144-I-D: “trois mille (3 000) dirhams pour les contribuables soumis à l’impôt sur les sociétés”;
  art. 144-I-B includes “les produits financiers visés à l’article 9 (I-B-1°-2° et 3°)”;
  art. 9-I-B-1° includes “les produits des titres de participation et autres titres immobilisés”.
  This model reads turnover and separately identified gross dividends received, with no overlap.
  Other operating/financial products and grants in art. 144-I-B remain outside the input.
* art. 6-I-B-6°: eligible Casablanca Finance City service companies “bénéficient de l'exonération totale
  de l’impôt sur les sociétés pendant une période de cinq (5) exercices consécutifs”, ending no later
  than 60 months after incorporation. `casablancaFinanceCityInitialExemption` asserts status, service
  classification, financial-sector exclusion and both elapsed-period tests. It affects CIT, not the
  separate art. 144 minimum contribution. The two CFC-period flags are mutually exclusive facts.
* art. 144-D: cotisation minimale 0,25 % of turnover (a minimum: the higher of IS and the CM is due).
* art. 19-IV-B: 10 % on the gross products of non-residents listed in art. 15 (royalties, services, interest on loans
  from abroad); art. 247-XXXVII-C: dividends distributed from 1 January 2025: 12,50 %.
-/

namespace MaGlobal
open TaxKernel TaxKernel.Global R5Common

def isRate (co : Company) (taxable : Int) : Int :=
  if co.flags.contains "financial" then 3925
  else if co.flags.contains "casablancaFinanceCityPostExemption" then 1875
  else if taxable ≥ 100000000 then 3400
  else if taxable > 1000000 then 2275
  else if taxable > 300000 then 2000
  else 1750

def isRegime : CorpRegime := { name := "Impôt sur les sociétés", sched := Schedule.flat 0, minBp := 25 }

-- provenance: property (well-formedness of the parameter record)
theorem isRegime_valid : TaxKernel.Global.CorpRegime.wf isRegime = true := by decide

def isCfcInitialExempt (co : Company) : Bool :=
  co.flags.contains "casablancaFinanceCityInitialExemption" && !(co.flags.contains "financial")

def isMinimumDue (co : Company) (grossDividends : Int := -1) : Int :=
  if co.flags.contains "minimumContributionInitialExemption" then 0
  else
    let received := if grossDividends < 0 then co.dividendsReceived else grossDividends
    let base := pos co.turnover + pos received
    max 3000 (isRegime.minimumTax { co with turnover := base })

def isDue (co : Company) (grossDividends : Int := -1) : Int :=
  let t := isRegime.taxableProfit co
  let regular := if isCfcInitialExempt co then 0 else divR .down (isRate co t * t) BP
  max regular (isMinimumDue co grossDividends)

def ras : Wht :=
  { name := "Retenue à la source",
    rules := [{ kind := .dividend, rateBp := 1250, statute := "CGI art. 247-XXXVII-C (12,50 % from 1 January 2025)" }]
      ++ [.interest, .royalty, .services, .rent].map fun k =>
        { kind := k, rateBp := 1000, statute := "CGI art. 19-IV-B (10 % of non-residents' gross products, art. 15)" } }

-- provenance: property (well-formedness of the parameter record)
theorem ras_valid : TaxKernel.Global.Wht.wf ras = true := by decide

def corporate : Family :=
  { name := "1200 impôt sur les sociétés", covers := [.cit, .incomeOther],
    run := fun _ g _ =>
      if g.entity != .company then [] else
      let co := g.company
      /- Article 144 uses the gross receipt; MF changes the parsed company after preserving raw JSON. -/
      let grossDividends := TaxKernel.K.«dividendsReceived».int (g.raw.getObjValD TaxKernel.K.«company».name) co.dividendsReceived
      [charge .cit "Impôt sur les sociétés" (isRegime.beforeLosses co)
        (fun _ => if isCfcInitialExempt co then 0 else isRegime.taxableProfit co)
        (fun _ => isDue co grossDividends)
        (statute := if isCfcInitialExempt co then
          "CGI art. 6-I-B-6°: initial company-tax exemption; art. 144-I-B/C/D minimum contribution separately"
         else if co.flags.contains "casablancaFinanceCityPostExemption" && !(co.flags.contains "financial") then
          "CGI arts. 6-I-B-6°, 19-I-B-1), 247-XXXVII-A-2°: 18.75% in 2025 after exemption; art. 144-I-B/C/D minimum"
         else s!"CGI arts. 19-I, 247-XXXVII-A ({isRate co (isRegime.taxableProfit co)} bp for 2025), 144-I-B/C/D minimum contribution")]
      ++ ras.charges co }

def corporateUnsupported (g : CanonGlobal) : List String :=
  corpInputsUnread g true true false true

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard isDue { profit := 200000, turnover := 1000000 } == 35000
#guard isDue { profit := 500000, turnover := 1000000 } == 100000
#guard isDue { profit := 5000000, turnover := 10000000 } == 1137500
#guard isDue { profit := 0, turnover := 10000000 } == 25000
#guard isMinimumDue { profit := 0, turnover := 0 } == 3000
#guard isMinimumDue { profit := 0, turnover := 0, dividendsReceived := 2000000 } == 5000
#guard isMinimumDue { profit := 0, turnover := 0, dividendsReceived := 2000000, flags := ["minimumContributionInitialExemption"] } == 0
#guard isMinimumDue { profit := 0, turnover := 0, flags := ["minimumContributionInitialExemption"] } == 0
#guard isDue { profit := 1000000, turnover := 2000000, flags := ["casablancaFinanceCityInitialExemption"] } == 5000
#guard isDue { profit := 1000000, turnover := 2000000, flags := ["casablancaFinanceCityInitialExemption", "minimumContributionInitialExemption"] } == 0
#guard isDue { profit := 1000000, turnover := 2000000, flags := ["financial", "casablancaFinanceCityInitialExemption"] } == 392500
#guard isRate { profit := 1000000, flags := ["casablancaFinanceCityPostExemption"] } 1000000 == 1875
#guard isRate { profit := 100000000, flags := ["casablancaFinanceCityPostExemption"] } 100000000 == 1875
#guard isRate { profit := 1000000, flags := ["financial", "casablancaFinanceCityPostExemption"] } 1000000 == 3925
#guard ras.amount { kind := .dividend, amount := 1000000 } == 125000

end MaGlobal
