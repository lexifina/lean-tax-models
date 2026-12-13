import R4Common
import TaxKernel.Keys
import TaxKernel.WellFormed
import CmGlobal.FamilyIds
import CmGlobal.ChargeIds

/-!
# Cameroon 2025: impôt sur les sociétés (1200) and withholding — grade B

Source: CGI édition 2024 (`world/B08-central-africa-fr/cm/law/cgi2024.raw.txt`) and the LF 2025 circular.

* **IS** art. 17 (1): "Le taux de l'impôt est fixé à 30 %"; (3): "toute fraction du bénéfice imposable inférieure à
  F CFA 1 000 est négligée".
* **Acompte / minimum de perception** art. 21 (1) a: "un acompte représentant 2 % du chiffre d'affaires réalisé au
  cours de chaque mois … Cet acompte est majoré de 10% au titre des centimes additionnels communaux"; art. 22: "Ce
  montant constitue le minimum de perception". Minimum = 2 % × 1,1 = 2,2 % of turnover.
* **CAC on the IS**: the acompte and minimum carry 10 % CAC (art. 21-22); the CAC article on the principal itself
  (Titre III of the local taxes book) was not read: the IS is booked at 30 % and the CAC at 10 % of it as a local
  charge, both cited to art. 17 and 21-22 (grade B).
* **Déficits** art. 12: carried forward "jusqu'au quatrième exercice qui suit l'exercice déficitaire".
* **IRCM** art. 70 (1): "un taux libératoire de 15 % sur le revenu imposable" (30 % to a tax haven; LF 2025 changes
  that and adds a reduced SME dividend rate: neither applies by default).
* Taxe spéciale sur les revenus: enacted Finance Law 2022 Article13/CGI225ter sets the general15% rate; medium10% and reduced3% require their stated qualifications.
-/

namespace CmGlobal
open TaxKernel TaxKernel.Global

def is : CorpRegime := { name := "Impôt sur les sociétés", chargeId := some CmGlobal.ChargeIds.ImpotSurLesSocietes, sched := Schedule.flat 3000 }

-- provenance: property (well-formedness of the parameter record)
theorem is_valid : TaxKernel.Global.CorpRegime.wf is = true := by decide

/-- Article 17 bis: the 25 % principal rate applies when the annual turnover
is at most XAF 3 billion, from the fiscal year closed on 31 December 2022.
The numeric turnover must be supplied; an omitted parser default of zero does
not establish this fact. Above the limit the Article 17 principal remains 30 %.
Official CGI 2026, pp21-22 (updated 1 January 2026), Article 17 bis:
"chiffre d’affaires égal ou inférieur à FCFA trois (3) milliards ... 25%".
Source URL and hashes: owners/CM/FIXES.md. Both dated years use this family. -/
def isFor (g : CanonGlobal) : CorpRegime :=
  match (g.raw.getObjValD TaxKernel.K.«company».name).getObjVal? TaxKernel.K.«turnover».name with
  | .ok (.num _) =>
    if 0 ≤ g.company.turnover then
      { is with smallTurnover := 3000000000, smallSched := Schedule.flat 2500 }
    else is
  | _ => is

def minimum : R4.MinTax := { bp := 220 }

/-- CGI art.71 adds 10% of capital-income tax to payer collection. The actual
promulgated Finance Law 2024/013 for FY2025 restates art.70(1)-(2) and85;
FY2026 section23 does not amend70,71,85 or225ter. The DGB download labeled
2025 contains the FY2024 act and is not used to establish the FY2025 rule.
Sources: https://www.dgb.cm/T%C3%A9l%C3%A9charger/2317/2021/34487/code-general-des-impots-2021.pdf ;
https://minfi.gov.cm/wp-content/uploads/2024/12/loi_n_2024-013-du-23-decembre-2024-portant-loi-de-finances-de-la-republique-du-cameroun.pdf ;
https://www.prc.cm/en/multimedia/documents/10555-law-n-2025-012-of-17-12-2025 . -/
def ircm : Wht :=
  { name := "IRCM (retenue)",
    rules := [{ kind := .dividend, rateBp := 1650, statute := "CGI arts. 70(1),71,85: 15% capital-income tax plus communal addition equal to 10% of that tax; payer collection 16.5%" },
              { kind := .interest, rateBp := 1650, statute := "CGI arts. 70(1),71,85: 15% capital-income tax plus communal addition equal to 10% of that tax; payer collection 16.5%" }] }

-- provenance: property (well-formedness of the parameter record)
theorem ircm_valid : TaxKernel.Global.Wht.wf ircm = true := by decide

/-- CGI (édition 2024) art. 225 (1): taxe spéciale sur les revenus on sums paid to persons domiciled outside Cameroon
for copyrights, software, patents and trade marks, and "d'une manière générale, des sommes versées à l'étranger, en
rémunération des prestations de toute nature fournies ou utilisées au Cameroun"; art. 225 ter (1)-(2): "taux général :
15 %" applies to all remunerations subject to it; art. 227: base = gross amount, TSR included. Twelfth pass. -/
def tsr : Wht :=
  { name := "Taxe spéciale sur les revenus (non-résidents)",
    rules := [{ kind := .royalty, rateBp := 1500, statute := "CGI 2024 art. 225 (1), 225 ter (1)-(2) (TSR 15 %)", chargeId := some CmGlobal.ChargeIds.Tsr },
              { kind := .services, rateBp := 1500, statute := "CGI 2024 art. 225 (1), 225 ter (1)-(2) (TSR 15 %)", chargeId := some CmGlobal.ChargeIds.Tsr }] }

-- provenance: property (well-formedness of the parameter record)
theorem tsr_valid : TaxKernel.Global.Wht.wf tsr = true := by decide

/-- The flag asserts a regular dividend distribution by a payer whose annual
turnover is at most CFA3billion, as required by CGI70(2). Default turnover0
does not establish this qualification. Principal10% plus CGI71 addition10%
of that tax gives payer collection11%; interest retains its ordinary rate. -/
def ircmFor (co : Company) : Wht :=
  if co.flags.contains "regularSmallPayerDividend" then
    { ircm with rules := ircm.rules.map (fun r =>
        if r.kind == .dividend then
          { r with rateBp := 1100, statute := "CGI arts.70(2),71,85: regular dividend distribution, payer annual turnover at most CFA3billion; 10% principal plus 10% of principal, collection11%" }
        else r) }
  else ircm

/-- Law 2024/020 art. C82, C83(2) adds 5 % of TSR principal; the official joint local-tax
circular paragraphs 296-305 confirms application from 1 January 2025. Compute the addition
on each already-computed TSR principal, preserving the collection base and rounding stages. -/
def tsrCacCharges (co : Company) : List Charge :=
  co.paymentsAbroad.zipIdx.filterMap fun (p, i) =>
    if p.kind == .royalty || p.kind == .services then
      let principal := tsr.amount p
      some (charge (if p.toCompany then .cit else .pit)
        "Centimes additionnels communaux (TSR)" (chargeId := some CmGlobal.ChargeIds.CacTsr) principal id
        (fun b => divR .down (500 * b) BP)
        (event := s!"payment {i + 1} ({p.kind.name})") (level := .local) (bearer := .withheld)
        (statute := "Law 2024/020 art. C82, C83(2)-(4); joint local-tax circular paras296-305: 5 % of TSR principal, effective1Jan2025"))
    else none

def corporate : Family :=
  { name := "1200 impôt sur les sociétés", id := some CmGlobal.FamilyIds.fam1200ImpotSurLesSocietes, covers := [.cit],
    run := fun _ g _ =>
      if g.entity != .company then [] else
      let co := g.company
      let regime := isFor g
      let regular := R4.regularStep regime 1000 co
      let regularCac := divR .down (1000 * regular) BP
      -- Article 22(2): the turnover minimum already contains its CAC. Compare
      -- it with the ordinary tax including CAC, keeping the two bases consistent.
      let minimumBinds := R4.MinTax.amount minimum co > regular + regularCac
      let isDue := if minimumBinds then R4.MinTax.amount minimum co else regular
      [charge .cit regime.name (chargeId := regime.chargeId) (regime.beforeLosses co) (fun _ => R4.taxableStep regime 1000 co)
         (fun _ => isDue)
         (statute := "CGI arts. 17(1),(3),17 bis(1)-(2): principal 30 %, or 25 % when supplied annual turnover is at most XAF3billion; taxable profit rounded down to XAF1000; arts.21-23: ordinary turnover minimum 2 % plus CAC10 %"),
       charge .cit "Centimes additionnels communaux (IS)" (chargeId := some CmGlobal.ChargeIds.CentimesAdditionnelsCommunauxIs) isDue id
         (fun _ => if minimumBinds then 0 else regularCac)
         (level := .local) (statute := "Law2024/020 art.C82,C83(1): 10 % of IS principal; joint local-tax circular paras298-304, effective1Jan2025; existing turnover minimum already includes CAC")]
      ++ (ircmFor co).charges co ++ tsr.charges co ++ tsrCacCharges co }

/-- CGI art. 7B (both dated keys): interest paid to qualifying shareholders is
subject to a registered written loan, fully paid subscribed capital, the
central-bank advance rate plus two points, advances at most 1.5 times equity,
and interest at most 25 % of pre-tax, pre-interest and pre-depreciation result.
The parsed net expense does not establish those separate facts. -/
def shareholderInterestNotes (g : CanonGlobal) : List String :=
  if g.entity == .company && g.company.interestExpense > 0 then
    ["CGI art. 7B: shareholder-interest deduction is not computed; verify ownership, registered written loan, fully paid subscribed capital, central-bank advance rate plus 2 points, advances at most 1.5 times equity and interest at most 25 % of pre-tax, pre-interest and pre-depreciation result"]
  else []

def corporateNotes (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  ["CGI art.225ter: TSR general15 % plus communal addition5 % of TSR principal underLaw2024/020 C83(2), effective1Jan2025. Reduced10 % /3 % principal rates require their stated qualifications and are not applied"]
  ++ (if g.company.lossesForward ≠ 0 then ["CGI art. 12: losses carry forward 4 years; their age is not an input"] else [])
  ++ shareholderInterestNotes g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard R4.corpTax is minimum { profit := 10000999, turnover := 100000000 } 1000 == 3000000
#guard R4.corpTax is minimum { profit := 0, turnover := 100000000 } 1000 == 2200000

end CmGlobal

-- B3 statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/cgi2026_dgi_full_20261211.txt: "de droit commun. 26. Pour les entreprises ayant exercé cette option, l'IS est liquidé par l'application du taux de droit commun de trente pour cent (30 %). Ce taux s'applique sur un bénéfic", quoted): 30 % of the profit; a company with profit 1,000,000 / 10,000,000 and no other item owes 300,000 / 3,000,000
#guard CmGlobal.is.citTax { profit := 1000000, turnover := 0 } == 300000
#guard CmGlobal.is.citTax { profit := 10000000, turnover := 0 } == 3000000
-- B3 statute tests: end
