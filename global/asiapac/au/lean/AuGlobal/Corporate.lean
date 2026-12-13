import AuGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
import AuGlobal.FamilyIds
import AuGlobal.ChargeIds

/-!
# Australia 2024-25: company tax and withholding on non-residents (1200)

Income Tax Rates Act 1986 and the Income Tax (Dividends, Interest and Royalties Withholding Tax) Act 1974: rates as read by the
registry from legislation.gov.au (B: compilations not fetched in this package).
* **ITRA s. 23 (2)**: 30 %; **s. 23AA**: base rate entities (aggregated turnover < $50 m) 25 % (flag `baseRate`).
* **DIRWT Act s. 7**: unfranked dividends 30 %, interest 10 %, royalties 30 %.

FT review (2026-11-21): **Income Tax Rates Act 1986, Compilation No. 65 (28 March 2025, in force on 2025-07-01)**,
legislation.gov.au C2004A03348 epub (`au/law/fedleg/itra_20250701.html`, sha256 in `SHA256SUMS`):
* **s. 23 (2)**: "The rate of tax in respect of the taxable income of a company is: (a) if the company is a base rate
  entity for a year of income—25%; or (b) otherwise—30%".
* **s. 23AA**: "An entity is a base rate entity for a year of income if: (a) no more than 80% of its assessable income
  for the year of income is base rate entity passive income; and (b) its aggregated turnover ... is less than
  $50 million."
* **s. 23AB (1)**: passive income includes "(a) a distribution ... by a corporate tax entity ..., other than a
  non-portfolio dividend", "(d) interest ..., royalties and rent", "(f) a net capital gain".
The test is applied to the entity's own fields: turnover for aggregated turnover (no connected entities), assessable
income = turnover + dividends received, passive income = dividends received from stakes under 10 % (portfolio; ITAA
1936 s. 317: non-portfolio = at least 10 %). Flags `baseRate` / `notBaseRate` override the test.
-/

namespace AuGlobal.Corporate
open TaxKernel TaxKernel.Global

/-- ITRA 1986 s. 23AA (b): aggregated turnover less than $50 million. -/
def breTurnover : Int := 50000000
/-- s. 23AB (1) (a): portfolio dividends (stake under 10 %, ITAA 1936 s. 317) are passive; the entity carries no other
passive income (interest, rent, royalties, gains received). -/
def passiveIncome (co : Company) : Int := if co.participationBp < 1000 then pos co.dividendsReceived else 0
/-- s. 23AA: a base rate entity (flags `baseRate` / `notBaseRate` override the test on the entity's fields). -/
def baseRateEntity (co : Company) : Bool :=
  if co.flags.contains "baseRate" then true else if co.flags.contains "notBaseRate" then false else
  decide (co.turnover < breTurnover) && decide (passiveIncome co * 100 ≤ 80 * (pos co.turnover + pos co.dividendsReceived))
/-- s. 23 (2): 25 % for a base rate entity, otherwise 30 %. -/
def rateOf (co : Company) : Int := if baseRateEntity co then 2500 else 3000

/-- ITAA1997s.995-1: exempt entity means an entity "all of whose ordinary income
and statutory income is exempt from income tax because of this Act or because
of another Commonwealth law", or an untaxable Commonwealth entity. Declaration
supplies that complete statutory status; legal form alone supplies no exemption.
Both FY2024-25/FY2025-26 official volume10 versions2025-01-01/2026-07-01:
https://www.legislation.gov.au/C2004A05138/2025-01-01/2025-01-01/text/original/epub/OEBPS/document_10/document_10.html
SHA256 4ca9a956bf58895e5b302d5c1086917e0e7e7ebf2cef83b1efdf87d806b5a3f6;
2026 same path/date2026-07-01 SHA25613ed6c3b55ea15db64a6bc62041bca215a394016be55f554d566f9c7d1b70323.
This status concerns the entity's income, not withholding from another person's payments. -/
def declaredExempt (g : CanonGlobal) : Bool :=
  g.company.flags.contains "exemptEntity" || TaxKernel.K.«exemptEntity».bool (g.raw.getObjValD TaxKernel.K.«company».name)

def cit (co : Company) : CorpRegime :=
  { name := "Income tax on companies", chargeId := some AuGlobal.ChargeIds.IncomeTaxOnCompanies,
    sched := Schedule.flat (rateOf co) }

def citStatute : String := "ITRA 1986 s. 23 (2), ss. 23AA-23AB (Compilation No. 65, in force 2025-07-01)"

def wht : Wht :=
  { name := "Withholding tax on payments to non-residents", rules := [
      { kind := .dividend, rateBp := 3000, statute := "Income Tax (Dividends, Interest and Royalties Withholding Tax) Act 1974 s. 7 (a): 30 % on income to which ITAA 1936 s. 128B (4) applies (dividends; franked parts exempt, s. 128B (3) (ga))" },
      { kind := .interest, rateBp := 1000, statute := "DIRWT Act 1974 s. 7 (b): 10 % on income to which ITAA 1936 s. 128B (5) applies (interest)" },
      { kind := .royalty, rateBp := 3000, statute := "DIRWT Act 1974 s. 7 (c): 30 % on income to which ITAA 1936 s. 128B (5A) applies (royalties)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

/-- France–Australia Convention2006 Art12(1)-(6), MLIArt7; both2025/2026.
`frRoyaltyTreatyEligible` declares French treaty-resident beneficial ownership,
Australian source under12(5), ordinary12(3) royalty, no effectively connected
Australian PE, no related-party excess, and entitlement after MLIArt7.
All amount in this record is qualified; a mixed/excess payment needs separate records.
Held DGFiP consolidated official copy: ownau/fr_au_treaty.pdf,
https://www.impots.gouv.fr/sites/default/files/media/10_conventions/australie/version-consolidee-australie.pdf
SHA2560af95092cfa00385a2ce6fda67c16ac896c1a1d8e21a39e0487c7962e1a34947. -/
def paymentCharges (g : CanonGlobal) : List Charge :=
  let raw := TaxKernel.K.«paymentsAbroad».arr (g.raw.getObjValD TaxKernel.K.«company».name)
  if raw.size != g.company.paymentsAbroad.length then wht.charges g.company else
  g.company.paymentsAbroad.zipIdx.map fun (p, i) =>
    let r := raw[i]?.getD Lean.Json.null
    let qualified := (g.year == 2025 || g.year == 2026) && p.kind == .royalty &&
      TaxKernel.K.«recipientState».str r == "FR" && TaxKernel.K.«treaty».bool r &&
      TaxKernel.K.«frRoyaltyTreatyEligible».bool r
    let selected := if qualified then
      { wht with rules :=
        -- Art12(2): "ne peut excéder 5 pour cent du montant brut des redevances".
        { kind := .royalty, rateBp := 500,
          statute := "France-AustraliaConvention2006Art12(1)-(6)/MLIArt7:5%qualifiedgrossroyalty,beneficialownerFrenchresident,noAUPEconnection/noexcess" } :: wht.rules }
      else wht
    selected.chargeOf p i

def families : List Family :=
  [{ name := "1200 corporate income tax and withholding", id := some AuGlobal.FamilyIds.fam1200CorporateIncomeTaxAndWithholding, covers := [.cit],
     run := fun _ g _ => if g.entity != .company then [] else
       (if declaredExempt g then [] else [(cit g.company).citCharge g.company citStatute])
       ++ paymentCharges g }]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  (if true then ["franking credits, the global and domestic minimum tax and thin capitalisation not modelled"] else [])
  ++ (if true then ["base rate entity test on the entity's own turnover and portfolio dividends (no connected entities; interest, rent, royalties and gains received not in the entity)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (cit { turnover := 60000000, profit := 1000000 }).citTax { turnover := 60000000, profit := 1000000 } == 300000
#guard wht.amount { kind := .dividend, amount := 1000 } == 300
#guard wht.amount { kind := .interest, amount := 1000 } == 100
#guard wht.amount { kind := .royalty, amount := 1000 } == 300
-- s. 23 (2) (a), s. 23AA (b): the $50 million edge
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (cit { turnover := 49999999, profit := 1000000 }).citTax { turnover := 49999999, profit := 1000000 } == 250000
#guard (cit { turnover := 50000000, profit := 1000000 }).citTax { turnover := 50000000, profit := 1000000 } == 300000
-- s. 23AA (a): more than 80 % portfolio dividends is not a base rate entity
#guard (cit { turnover := 100, profit := 1000, dividendsReceived := 1000, participationBp := 500 }).citTax { turnover := 100, profit := 1000, dividendsReceived := 1000, participationBp := 500 } == 300
#guard (cit { turnover := 100, profit := 1000, dividendsReceived := 1000, participationBp := 1000 }).citTax { turnover := 100, profit := 1000, dividendsReceived := 1000, participationBp := 1000 } == 250
#guard (cit { turnover := 1000, profit := 1000, flags := ["notBaseRate"] }).citTax { turnover := 1000, profit := 1000 } == 300

end AuGlobal.Corporate
