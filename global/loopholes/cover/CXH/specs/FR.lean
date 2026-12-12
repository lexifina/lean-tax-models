namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## France (legifrance.gouv.fr; CGI, CSS). PASS 2025 47 100 EUR, 2026 48 060 EUR. -/

def frMicro (a : Json) (lim : Int) : Bool := flag a "simplifiedRegime" && num a "businessRevenue" ≤ lim
/-- CGI art. 50-0 1 et 102 ter: 188 700 / 77 700 EUR pour 2023-2025, 203 100 / 83 600 EUR pour 2026-2028 (révision triennale). -/
def frLim (pass : Int) (a : Json) : Int :=
  if pass ≥ 48060 then (if str a "businessActivity" == "goods" then 203100 else 83600)
  else (if str a "businessActivity" == "goods" then 188700 else 77700)
def frAbat (a : Json) : Int :=
  if str a "businessActivity" == "goods" then 7100 else if str a "businessActivity" == "profession" then 3400 else 5000

def frRules (pass bnc : Int) : List Rule := [
  { key := "assessmentUnit", who := .household, name := "Imposition distincte des époux l'année du mariage",
    statute := "CGI art. 6, 1 (imposition commune des époux et partenaires de PACS) et 5 (l'année du mariage ou de la conclusion du PACS, les époux peuvent opter pour l'imposition distincte); the children are attached to the first adult",
    taxable := fun h _ => if str h "assessmentUnit" == "separate" && flag h "married" && flag h "marriedThisYear" then 1 else 0,
    acts := [.separate] },
  { key := "terminationPayment", who := .adult, name := "Impôt sur le revenu: indemnité de licenciement (part imposable)",
    statute := "CGI art. 80 duodecies 1 (exonérée à hauteur du plus élevé de deux fois la rémunération annuelle brute ou de la moitié de l'indemnité, dans la limite de six PASS)",
    taxable := fun a _ => let x := num a "terminationPayment"; pos (x - min (6 * pass) (max (2 * num a "wages") (x / 2))),
    acts := [.add "wages" .pit] },
  { key := "terminationPayment", who := .adult, name := "Cotisations sur indemnité de rupture au-delà de la part exonérée plafonnée à deux PASS",
    statute := "CSS art. L242-1 II 7° (exclusion de la part exonérée d'impôt dans la limite de deux PASS; assujettissement dès le premier euro au-delà de dix PASS)",
    taxable := fun a _ =>
      let x := num a "terminationPayment"
      let exPit := min x (min (6 * pass) (max (2 * num a "wages") (x / 2)))
      if x > 10 * pass then x else pos (x - min exPit (2 * pass)),
    acts := [.add "wages" .ssc] },
  { key := "employerPensionContribution", who := .adult, name := "Impôt sur le revenu: cotisations patronales de retraite supplémentaire au-delà de 8 %",
    statute := "CGI art. 83 2° (déductibles dans la limite de 8 % de la rémunération annuelle brute, plafonnée à huit PASS)",
    taxable := fun a _ => pos (num a "employerPensionContribution" - bp (min (num a "wages") (8 * pass)) 800), acts := [.add "wages" .pit] },
  { key := "employerPensionContribution", who := .adult, name := "Cotisations sociales au-delà de 5 %",
    statute := "CSS art. L242-1 al. 6 (exclues de l'assiette dans la limite de la plus élevée de 5 % du PASS et de 5 % de la rémunération plafonnée à cinq PASS, D242-1)",
    taxable := fun a _ => pos (num a "employerPensionContribution" - max (bp pass 500) (bp (min (num a "wages") (5 * pass)) 500)), acts := [.add "wages" .ssc] },
  { key := "employerPensionContribution", who := .adult, name := "CSG et CRDS sur les contributions patronales",
    statute := "CSS art. L136-1-1 III 4° (CSG 9,2 %), ordonnance 96-50 art. 14 (CRDS 0,5 %), sur 100 % des contributions sans abattement (complément à la part déjà soumise via l'excédent social)",
    taxable := fun a _ =>
      let x := pos (num a "employerPensionContribution")
      let w := pos (num a "wages")
      let sscEx := max (bp pass 500) (bp (min w (5 * pass)) 500)
      let sTax := pos (x - sscEx)
      let abated := pos (min (w + sTax) (4 * pass) - min w (4 * pass))
      min x sscEx + bp abated 175,
    acts := [.levy .pit .entity .social "CSG et CRDS" 970] },
  { key := "employerPensionContribution", who := .adult, name := "Forfait social",
    statute := "CSS art. L137-15, L137-16 (20 % des contributions patronales exclues de l'assiette des cotisations)",
    taxable := fun a _ => min (num a "employerPensionContribution") (max (bp pass 500) (bp (min (num a "wages") (5 * pass)) 500)),
    acts := [.levy .sscEmployer .employer .social "Forfait social" 2000] },
  { key := "businessRevenue", who := .adult, name := "Bénéfice au régime réel",
    statute := "CGI art. 38, 93 (bénéfice: recettes moins charges), CSS art. L613-1 (cotisations des travailleurs indépendants sur le revenu)",
    taxable := fun a _ => if frMicro a (frLim pass a) then 0 else pos (num a "businessRevenue" - num a "businessCosts"),
    acts := [.add "selfEmployment" .income] },
  { key := "businessRevenue", who := .adult, name := "Impôt sur le revenu: régime micro (abattement forfaitaire)",
    statute := "CGI art. 50-0 1 (micro-BIC: abattement 71 % ventes, 50 % prestations; 188 700 et 77 700 EUR jusqu'en 2025, 203 100 et 83 600 EUR de 2026 à 2028), art. 102 ter (micro-BNC: 34 %, 77 700 puis 83 600 EUR)",
    taxable := fun a _ => if frMicro a (frLim pass a) then num a "businessRevenue" - bp (num a "businessRevenue") (frAbat a) else 0,
    acts := [.add "selfEmployment" .pit] },
  { key := "businessRevenue", who := .adult, name := "Cotisations micro-sociales sur le chiffre d'affaires",
    statute := "CSS art. L613-7; D613-4 (12,3 % ventes, 21,2 % prestations BIC, BNC 24,6 % en 2025 et 26,1 % en 2026)",
    taxable := fun a _ => if frMicro a (frLim pass a) then num a "businessRevenue" else 0,
    acts := [] },
  { key := "childInvestmentIncome", who := .child, name := "Revenus d'un enfant mineur imposés au foyer",
    statute := "CGI art. 6 1 (le foyer fiscal comprend les enfants mineurs et leurs revenus)",
    taxable := fun c _ => if num c "age" < 18 then num c "childInvestmentIncome" else 0, acts := [.add "interest" .pit] },
  { key := "employerHousingValue", who := .adult, name := "Avantage en nature logement",
    statute := "CGI art. 82; arrêté du 10 décembre 2002 art. 1-2 (logement: valeur locative ou forfait), CSS art. L242-1",
    taxable := fun a _ => num a "employerHousingValue", acts := [.add "wages" .income] },
  { key := "taxFavouredAccountIncome", who := .household, name := "Dividends retained in a share savings plan",
    statute := "CGI art. 157, 5° bis; art. 163 quinquies D (income and gains in a PEA are exempt from income tax if no withdrawal occurs in the first five years); art. 157, 5° bis, BOI-RPPM-RCM-40-50-30 §§ 30, 140-190: income of unlisted securities (taxFavouredAccountUnlistedIncome) is exempt only up to 10 % of their value in the plan (taxFavouredAccountUnlistedValue), the excess is taxable",
    -- f29 correction (2026-11-26): the cap on income of unlisted securities. BOI-RPPM-RCM-40-50-30 (version of
    -- 26/10/2026, bofip.impots.gouv.fr/bofip/1560-PGP.html, fetched 2026-11-26; Légifrance refused the article page, 403):
    -- § 30 the exemption "est limitée à 10 % du montant de ces placements" (CGI art. 157, 5° bis); § 140 "La limite de
    -- 10 % s'apprécie annuellement d'après le rapport entre le produit des titres non cotés" and their value; § 160
    -- "la valeur de souscription ou à la valeur d'acquisition des titres"; § 190 the taxable amount is "la différence
    -- entre le montant de ces produits et 10 % de la valeur d'inscription". Unlisted income stated without a value is
    -- taxable in full (no relief by default). § 170 (time-weighted value for titles bought or sold in the year) and
    -- the exceptions of § 150 (cooperative shares) are for the caller to reflect in the value given.
    taxable := fun h _ =>
      let acc := min (pos (num h "taxFavouredAccountIncome")) (pos (num h "dividends"))
      let unl := min acc (pos (num h "taxFavouredAccountUnlistedIncome"))
      let over := pos (unl - divR .down (1000 * pos (num h "taxFavouredAccountUnlistedValue")) BP)
      0 - (acc - over), acts := [.add "dividends" .income] } ]

/-- micro-social rate by activity (bp) -/
def frSocial (bnc : Int) (a : Json) : Int :=
  if str a "businessActivity" == "goods" then 1230 else if str a "businessActivity" == "profession" then bnc else 2120

def frMicroSocial (pass bnc : Int) : Rule :=
  { key := "businessRevenue", who := .adult, name := "Cotisations micro-sociales sur le chiffre d'affaires",
    statute := "CSS art. L613-7, D613-4 (12,3 % ventes, 21,2 % prestations BIC, 24,6 % BNC en 2025 et 26,1 % en 2026)",
    taxable := fun a _ => if frMicro a (frLim pass a) then bp (num a "businessRevenue") (frSocial bnc a) else 0,
    acts := [.levy .sscSelf .entity .social "Cotisations micro-sociales" 10000] }

/-- company car made available from 1 February 2025 (purchased, five years old or less) -/
def frCar (evCap : Int) : Rule :=
  { key := "companyCarListPrice", who := .adult, name := "Avantage en nature véhicule (évaluation forfaitaire)",
    statute := "CGI art. 82; CSS art. L242-1; arrêté du 10 décembre 2002 art. 3 as amended by the arrêté du 25 février 2025 (véhicule acheté mis à disposition depuis le 1er février 2025: 15 % du coût d'achat par an, 20 % lorsque l'employeur prend en charge le carburant; véhicule électrique respectant l'éco-score: abattement de 70 % dans la limite de 4 582 EUR en 2025 et 4 641,60 EUR en 2026); vehicles over five years (10 %), leased vehicles (50 % of the annual cost) and vehicles made available before 1 February 2025 not modelled",
    taxable := fun a _ =>
      let v := bp (num a "companyCarListPrice") (if flag a "carFuelProvided" then 2000 else 1500)
      if str a "carFuelType" == "electric" then v - min (bp v 7000) evCap else v,
    acts := [.add "wages" .income] }

def rules25 : List Rule := (frRules 47100 2460).filter (fun r => !(r.key == "businessRevenue" && r.acts.isEmpty)) ++ [frMicroSocial 47100 2460, frCar 4582]
def rules26 : List Rule := (frRules 48060 2610).filter (fun r => !(r.key == "businessRevenue" && r.acts.isEmpty)) ++ [frMicroSocial 48060 2610, frCar 4641]

def disp25 : List DispRule := [
  { key := "acquiredBy", name := "Prix d'acquisition d'un bien reçu par donation ou succession",
    statute := "CGI art. 150-0 D 1 (valeur retenue pour les droits de mutation à titre gratuit), art. 150 VB I (immeubles)",
    rw := basisRw true true true },
  { key := "donatedToCharity", name := "Don d'un bien à un organisme d'intérêt général",
    statute := "CGI art. 200 1 (réduction de 66 % dans la limite de 20 % du revenu imposable; le don n'est pas une cession)",
    rw := charityRw true true } ]

def disp26 : List DispRule := disp25

/-! Value of a home that was the deceased's principal residence and was occupied by a qualifying survivor at death. -/
def transfer25 : List TransferRule := [
  { key := "qualifyingHomeValue", name := "Inherited principal residence valuation",
    statute := "CGI art. 764 bis, BOI-ENR-DMTG-10-40-10-30 (version in force from 12 September 2012 to today), https://bofip.impots.gouv.fr/bofip/1774-PGP.html/identifiant%3DBOI-ENR-DMTG-10-40-10-30-20120912 (20 percent reduction in inherited home value when a qualifying survivor occupies the deceased's principal residence at death)",
    rw := fun _ xs => xs.map (fun j =>
      let home := min (pos (num j "qualifyingHomeValue")) (pos (num j "value"))
      let cut := if str j "kind" == "inheritance" then home * 20 / 100 else 0
      let j' := if cut == 0 then j else setI j "value" (num j "value" - cut)
      if cut > 0 && has j "assessed" then setI j' "assessed" (pos (num j "assessed" - cut)) else j') } ]

def transfer26 : List TransferRule := transfer25

def dated (d : DatedModel) : DatedModel :=
  wrapTransferDated transfer25 transfer26 (wrapDated rules25 rules26 disp25 disp26 d)
def model (m : GlobalModel) : GlobalModel := wrapTransfer transfer25 (wrap rules25 disp25 m)

end __NS__
