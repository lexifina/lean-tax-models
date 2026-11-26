import R4Common

/-!
# Cameroon 2025: impôt sur les sociétés (1200) and withholding —

Source: CGI édition 2024 and the LF 2025 circular.

* **IS** art. 17 (1): "Le taux de l'impôt est fixé à 30 %"; (3): "toute fraction du bénéfice imposable inférieure à
  F CFA 1 000 est négligée".
* **Acompte / minimum de perception** art. 21 (1) a: "un acompte représentant 2 % du chiffre d'affaires réalisé au
  cours de chaque mois … Cet acompte est majoré de 10% au titre des centimes additionnels communaux"; art. 22: "Ce
  montant constitue le minimum de perception". Minimum = 2 % × 1,1 = 2,2 % of turnover.
* **CAC on the IS**: the acompte and minimum carry 10 % CAC (art. 21-22); the CAC article on the principal itself
  (Titre III of the local taxes book) was not read: the IS is booked at 30 % and the CAC at 10 % of it as a local
  charge, both cited to art. 17 and 21-22.
* **Déficits** art. 12: carried forward "jusqu'au quatrième exercice qui suit l'exercice déficitaire".
* **IRCM** art. 70 (1): "un taux libératoire de 15 % sur le revenu imposable" (30 % to a tax haven; LF 2025 changes
  that and adds a reduced SME dividend rate: neither applies by default).
* Taxe spéciale sur les revenus: enacted Finance Law 2022 Article13/CGI225ter sets the general15% rate; medium10% and reduced3% require their stated qualifications.
-/

namespace CmGlobal
open TaxKernel TaxKernel.Global

def is : CorpRegime := { name := "Impôt sur les sociétés", sched := Schedule.flat 3000 }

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

/-- CGI (édition 2024) art. 225 (1): taxe spéciale sur les revenus on sums paid to persons domiciled outside Cameroon
for copyrights, software, patents and trade marks, and "d'une manière générale, des sommes versées à l'étranger, en
rémunération des prestations de toute nature fournies ou utilisées au Cameroun"; art. 225 ter (1)-(2): "taux général :
15 %" applies to all remunerations subject to it; art. 227: base = gross amount, TSR included. -/
def tsr : Wht :=
  { name := "Taxe spéciale sur les revenus (non-résidents)",
    rules := [{ kind := .royalty, rateBp := 1500, statute := "CGI 2024 art. 225 (1), 225 ter (1)-(2) (TSR 15 %)" },
              { kind := .services, rateBp := 1500, statute := "CGI 2024 art. 225 (1), 225 ter (1)-(2) (TSR 15 %)" }] }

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
        "Centimes additionnels communaux (TSR)" principal id
        (fun b => divR .down (500 * b) BP)
        (event := s!"payment {i + 1} ({p.kind.name})") (level := .local) (bearer := .withheld)
        (statute := "Law 2024/020 art. C82, C83(2)-(4); joint local-tax circular paras296-305: 5 % of TSR principal, effective1Jan2025"))
    else none

def corporate : Family :=
  { name := "1200 impôt sur les sociétés", covers := [.cit],
    run := fun _ g _ =>
      if g.entity != .company then [] else
      let co := g.company
      let isDue := R4.corpTax is minimum co 1000
      [R4.citCharge is minimum co "CGI art. 17 (30 %, fraction below 1 000 F dropped), art. 21-22 (minimum 2 % + 10 % CAC of turnover)" (step := 1000),
       charge .cit "Centimes additionnels communaux (IS)" isDue id
         (fun x => if x == R4.MinTax.amount minimum co && x > R4.regularStep is 1000 co then 0 else divR .down (1000 * x) BP)
         (level := .local) (statute := "Law2024/020 art.C82,C83(1): 10 % of IS principal; joint local-tax circular paras298-304, effective1Jan2025; existing turnover minimum already includes CAC")]
      ++ (ircmFor co).charges co ++ tsr.charges co ++ tsrCacCharges co }

def corporateNotes (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  ["CGI art.225ter: TSR general15 % plus communal addition5 % of TSR principal underLaw2024/020 C83(2), effective1Jan2025. Reduced10 % /3 % principal rates require their stated qualifications and are not applied"]
  ++ (if g.company.lossesForward ≠ 0 then ["CGI art. 12: losses carry forward 4 years; their age is not an input"] else [])

#guard R4.corpTax is minimum { profit := 10000999, turnover := 100000000 } 1000 == 3000000
#guard R4.corpTax is minimum { profit := 0, turnover := 100000000 } 1000 == 2200000

end CmGlobal
