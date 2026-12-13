import CmGlobal.Model
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Cameroon 2026: Book III local taxes — Impôt Général Synthétique (IGS) and repealed simplified-regime transition (CGI 2026 Book I arts. 55, 22(2), 93 quater, 93 quinquies, 93 sexies; Book III arts. C 7(1), C 11(15), C 30(2), C 38–C 45)

Model fix mfx63 (4 Neon) for tax year 2026 only (wired into `CmGlobal.Y2026.plan`).

## Official source
* *Code Général des Impôts — Édition officielle 2026* (Direction Générale des Impôts, République du Cameroun,
  French text, updated to 1 January 2026, incorporating Loi de Finances 2026 N° 2025/012 du 17 décembre 2025,
  Loi N° 2024/020 du 23 décembre 2024 portant fiscalité locale, and Circulaire N° 008/MINFI/DGI/LRI/L du 02 mars 2026).
  - Official URL: `https://www.impots.cm/sites/default/files/documents/CODE%20GENERAL%20DES%20IMPOTS%202026%20SITE%20DGI%20VERSION%20FRANCAISE.pdf`
  - Held copy: `exchange/law/CM/CM_CGI_2026.pdf`
  - SHA-256: `374c1d95ba2843dc0d8288cda11b681aed0ebee00bb1730aa9a7d345026025c5`
  - Version date: 1 January 2026 (DGI 2026 official edition; Circulaire N° 008 dated 2 March 2026).
* Tax year in force: 2026 (fixed statutory XAF bands and thresholds in CGI 2026; no separate annual indexation decree).
* Sub-national level: Local nationwide uniform communal tax (`impôt communal`, Livre III art. C 7(1)),
  collected by the State on behalf of Decentralized Territorial Collectivities (CTDs — communes), `level := .local`.

## Verbatim statutory provisions (CGI 2026)
* **Book I art. 55** (p. 40):
  « Article 55.- Supprimé. »
  (Loi de Finances 2026 abolished the simplified tax regime across Book I — arts. 52, 55, 57, 69(2), 73, 93 ter, 93 quater —
  leaving two assessment regimes: Impôt Général Synthétique (IGS) and Régime du Réel.)
* **Book I art. 22(2)** (p. 30, residual reference to repealed simplified regime):
  « Toutefois, en ce qui concerne les contribuables relevant du régime simplifié, ce taux est porté à 5 %. »
* **Book I art. 93 quater(1)–(2)** (p. 49):
  « (1) Relèvent du régime de l’Impôt Général Synthétique (IGS), les contribuables exerçant une activité à caractère
  commercial, industriel, artisanal, agropastoral ou non commercial, dont le chiffre d’affaires annuel hors taxes est
  inférieur à : a. cinquante millions (50 000 000) de FCFA pour les activités commerciales, industrielles, artisanales ou
  agropastorales ; b. trente millions (30 000 000) de FCFA pour les professions libérales. »
  « (2) Relèvent du régime du réel : a. À raison de leur chiffre d’affaires : i. les entreprises individuelles et les
  personnes morales qui réalisent un chiffre d’affaires annuel hors taxes égal ou supérieur à 50 millions de F CFA ;
  ii. les professionnels libéraux qui réalisent un chiffre d’affaires annuel hors taxes égal ou supérieur à 30 millions de
  FCFA. b. Sans considération de leur chiffre d’affaires : i. les nouveaux contribuables qui relèvent des secteurs pétrolier,
  minier, gazier, du crédit, de la microfinance, de l’assurance et de la téléphonie mobile ; ii. les nouveaux contribuables
  qui justifient d’un agrément à l’un des régimes de l’Ordonnance N°2025/002 du 18 juillet 2025 [...] ; iv. sur dérogation
  expresse accordée par le Directeur Général des Impôts, les nouveaux contribuables justifiant d'un programme
  d'investissement dûment validé par l'administration fiscale, ou d'une commande dont le montant est supérieur à cent
  millions (100 000 000) de FCFA. »
* **Book I art. 93 quinquies** (p. 49) & **Book III art. C 39(2)** (p. 237):
  Two-year probationary retention in the real regime when turnover drops below the IGS threshold
  (« période probatoire de deux (2) exercices fiscaux »).
* **Book III art. C 11(15)** (p. 230):
  « Sont exonérés de la contribution des patentes : [...] 15) les personnes assujetties à l’impôt général synthétique. »
* **Book III art. C 38(1)–(4)** (p. 237):
  « (1) Il est institué un impôt général synthétique, libératoire du paiement de la patente, de la Taxe sur la Valeur
  Ajoutée, de l’Impôt sur le Revenu des Personnes Physiques au titre des Bénéfices Industriels et Commerciaux (BIC),
  des Bénéfices Agricoles (BA) et des Bénéfices Non Commerciaux (BNC). »
  (Note: art. C 38(1) does not list Impôt sur les Sociétés (IS) among discharged taxes, whereas art. 93 quater(2)(a)(i)
  places legal entities below 50 000 000 F CFA outside the real regime.)
  « (2) Les contribuables assujettis à l’impôt général synthétique bénéficient d’un abattement de 50 % sur le tarif
  applicable lorsqu’ils sont adhérents d’un Centre de Gestion Agréé (CGA). »
  « (4) Les retenues à la source effectuées sur les factures des contribuables relevant de l’impôt général synthétique au
  titre des impôts sur le revenu sont imputables sur l’impôt général synthétique dû au titre de l’exercice suivant. »
* **Book III art. C 39(1)** (p. 237):
  Thresholds « n'excède pas » 50 000 000 F CFA (commercial/industrial/craft/agropastoral) or 30 000 000 F CFA
  (liberal professions) — boundary phrasing differs from strict « inférieur à » in art. 93 quater(1) and art. C 40(1).
* **Book III art. C 40(1), (4)** (p. 237):
  Annual IGS tariff schedule by annual tax-exclusive turnover (`chiffre d'affaires annuel hors taxes`):
  - `< 500 000` -> `20 000` F CFA
  - `500 000` to `< 1 000 000` -> `30 000` F CFA
  - `1 000 000` to `< 1 500 000` -> `40 000` F CFA
  - `1 500 000` to `< 2 000 000` -> `50 000` F CFA
  - `2 000 000` to `< 2 500 000` -> `60 000` F CFA
  - `2 500 000` to `< 5 000 000` -> `150 000` F CFA
  - `5 000 000` to `< 10 000 000` -> `300 000` F CFA
  - `10 000 000` to `< 20 000 000` -> `500 000` F CFA
  - `20 000 000` to `< 30 000 000` -> `1 000 000` F CFA
  - `30 000 000` to `< 50 000 000` -> `2 000 000` F CFA
  Art. C 40(4): « Les tarifs prévus à l'alinéa 1 ci-dessus sont réduits de moitié en cas d'adhésion à un Centre de Gestion Agréé. »
* **Book III art. C 30(2)** (p. 235):
  Contribution des licences for IGS taxpayers: `1 × IGS` for non-alcoholic beverages; `2 × IGS` for alcoholic beverages,
  firearms, or gambling.
* **Book III art. C 42(1)** (p. 238): IGS is due per establishment (`par établissement`) for distinct activities.
* **Book III art. C 44(1), (3)** (p. 238): OHADA SMT accounting and DSF filing by 15 May when `CA >= 10 000 000` F CFA.
* **Book III art. C 45** (p. 238): Late or non-payment penalty of `50 %` of IGS due (plus administrative closure).

## Provision conditions checklist
1. Entity scope (`entity == "company"` with explicit Book III input or `company.revenue` key): modelled.
2. Activity class (commercial/industrial/craft/agropastoral `< 50 000 000` vs liberal profession `< 30 000 000`, art. 93 quater(1), C 39(1)): modelled (`activity` / `cmIgsActivity` / `liberalProfession`).
3. Mandatory real-regime sectors & approvals (art. 93 quater(2)(b): petroleum, mining, gas, credit, microfinance, insurance, mobile telephony; Ord. 2025/002 approval; DGI derogation): input flag (`mandatoryRealRegime`, `sector`, `investmentApproval`, `dgiDerogation`).
4. 2-year probationary retention in the real regime (art. 93 quinquies, art. C 39(2)): input flag (`realRegimeProbation`).
5. Multiple activities — only IGS-eligible turnover counted toward threshold (art. C 39(3)): input flag (`eligibleTurnover` overrides `revenue`/`annualTurnover` for threshold & tariff when supplied).
6. Art. C 40(1) 10-band annual tariff schedule: modelled.
7. CGA 50 % abatement (art. C 38(2), art. C 40(4)): input flag (`cgaMember`).
8. Per-establishment levy (art. C 42(1)): input flag (`establishments` / `igsEstablishments`, default `1`).
9. Prior-year invoice withholding credit imputed on annual IGS (art. C 38(4), art. C 39(5)): input flag (`priorYearWithholdingCredit`).
10. Contribution des licences for IGS taxpayers (art. C 30(2)): input flag (`licenceClass` / `book3LicenceClass`: `"non_alcoholic"`, `"alcoholic"`, `"firearms"`, `"gambling"`).
11. Late-payment 50 % penalty (art. C 45): input flag (`latePayment` / `igsLatePayment`).
12. Art. C 11(15) patente exemption & art. C 38(1) IS non-discharge / repealed art. 55 transition: documented in `unsupported` notes (existing 2026 `patente` and `IS` families are left untouched for regression safety).
13. Service taxes, payroll charges, lease registration, administrative closure (art. C 38(3), art. C 45): not modelled (noted in `unsupported`).

## Input keys
Accepted inside `company.cmBook3LocalIgs` / `company.book3LocalTax` / `company.cmLocalIgs` (or root-level same names),
or directly on `company` when `company.revenue` or one of the direct Book III keys is present:
- `revenue` / `annualRevenue` / `annualTurnover` (Int, XAF): annual tax-exclusive turnover (`CA HT`).
- `eligibleTurnover` (Int, XAF, optional): art. C 39(3) turnover strictly from IGS-eligible activities.
- `activity` / `cmIgsActivity` / `igsActivity` (String, default `"commercial"`): `"commercial"`, `"industrial"`, `"craft"`, `"agropastoral"`, or `"liberal_profession"`.
- `liberalProfession` (Bool, default `false`): shorthand for `"liberal_profession"`.
- `sector` (String, optional): checks art. 93 quater(2)(b)(i) mandatory real-regime sectors (`"petroleum"`, `"mining"`, `"gas"`, `"credit"`, `"microfinance"`, `"insurance"`, `"mobile_telephony"`).
- `mandatoryRealRegime` (Bool, default `false`), `investmentApproval` (Bool, default `false`), `dgiDerogation` (Bool, default `false`): art. 93 quater(2)(b) exclusions.
- `realRegimeProbation` (Bool, default `false`): art. 93 quinquies / art. C 39(2) 2-year probationary retention in the real regime.
- `cgaMember` (Bool, default `false`): art. C 38(2) & art. C 40(4) 50 % CGA abatement.
- `establishments` / `igsEstablishments` (Int, default `1`): art. C 42(1) number of establishments.
- `priorYearWithholdingCredit` (Int, XAF, default `0`): art. C 38(4) & art. C 39(5) prior-year invoice withholding imputed against annual IGS.
- `licenceClass` / `book3LicenceClass` (String, default `""`): art. C 30(2) (`"non_alcoholic"` -> 1x IGS; `"alcoholic"` / `"firearms"` / `"gambling"` -> 2x IGS).
- `latePayment` / `igsLatePayment` (Bool, default `false`): art. C 45 50 % late-payment penalty.
-/

namespace CmGlobal.Y2026.Req63Book3LocalIgs
open TaxKernel TaxKernel.Global

/-- Art. 93 quater(1)(a) & art. C 39(1): general IGS turnover ceiling (50 000 000 F CFA). -/
def igsCeilingGeneral : Int := 50000000

/-- Art. 93 quater(1)(b) & art. C 39(1): liberal-profession IGS turnover ceiling (30 000 000 F CFA). -/
def igsCeilingLiberal : Int := 30000000

/-- Art. C 44(1), (3): OHADA SMT accounting and DSF filing threshold (10 000 000 F CFA). -/
def smtThreshold : Int := 10000000

/-- Art. C 38(2) & art. C 40(4): 50 % CGA abatement (5000 bps). -/
def cgaAbatementBps : Int := 5000

/-- Art. C 45: 50 % late-payment penalty rate (5000 bps). -/
def latePenaltyBps : Int := 5000

def igsTaxName : String :=
  "Impôt Général Synthétique — Livre III (CGI 2026 arts. C 38–C 40)"

def licenceTaxName : String :=
  "Contribution des licences — contribuable IGS (CGI 2026 art. C 30(2))"

def latePenaltyName : String :=
  "Pénalité de retard IGS 50 % (CGI 2026 art. C 45)"

def objVal? (j : Lean.Json) (k : String) : Option Lean.Json :=
  match j.getObjVal? k with
  | .ok (.obj m) => some (.obj m)
  | _ => none

def hasKey (j : Lean.Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok _ => true
  | .error _ => false

def companyJson (g : CanonGlobal) : Lean.Json :=
  match g.raw.getObjVal? TaxKernel.K.«company».name with
  | .ok j => j
  | .error _ => Lean.Json.mkObj []

/-- Direct company keys that opt a company row into CGI 2026 Book III IGS evaluation. -/
def directTriggerKeys : List String :=
  [ "revenue", "annualRevenue", "eligibleTurnover", "cmIgsActivity", "igsActivity",
    "book3IgsActivity", "cgaMember", "igsEstablishments", "book3LicenceClass",
    "priorYearWithholdingCredit", "realRegimeProbation", "mandatoryRealRegime",
    "igsLatePayment", "book3SimplifiedTransition" ]

def hasDirectTrigger (co : Lean.Json) : Bool :=
  directTriggerKeys.any (hasKey co)

/-- Locate the Book III local-tax JSON payload; returns `none` for rows without Book III inputs or `company.revenue`. -/
def book3Obj (g : CanonGlobal) : Option Lean.Json :=
  if g.entity != .company then none
  else
    let co := companyJson g
    objVal? co "cmBook3LocalIgs"
      <|> objVal? co "book3LocalTax"
      <|> objVal? co "book3LocalIgs"
      <|> objVal? co "cmLocalIgs"
      <|> objVal? g.raw "cmBook3LocalIgs"
      <|> objVal? g.raw "book3LocalTax"
      <|> objVal? g.raw "book3LocalIgs"
      <|> objVal? g.raw "cmLocalIgs"
      <|> (if hasDirectTrigger co then some co else none)

def firstStr (j : Lean.Json) (keys : List String) (dflt : String) : String :=
  match keys.find? (fun k => strField j k "" != "") with
  | some k => strField j k dflt
  | none => dflt

def firstBool (j : Lean.Json) (keys : List String) (dflt : Bool) : Bool :=
  match keys.find? (hasKey j) with
  | some k => boolField j k dflt
  | none => dflt

def firstInt? (j : Lean.Json) (keys : List String) : Option Int :=
  match keys.find? (hasKey j) with
  | some k => some (pos (intField j k 0))
  | none => none

def isLiberalActivity (s : String) : Bool :=
  match s.toLower with
  | "liberal" | "liberal_profession" | "profession_liberale" | "professions_liberales" | "bnc" => true
  | _ => false

/-- Art. 93 quater(2)(b)(i): sectors assigned to the real regime regardless of turnover. -/
def isMandatoryRealSector (s : String) : Bool :=
  match s.toLower with
  | "petroleum" | "petrolier" | "pétrolier"
  | "mining" | "minier"
  | "gas" | "gazier"
  | "credit" | "crédit"
  | "microfinance"
  | "insurance" | "assurance"
  | "mobile_telephony" | "telephonie_mobile" | "téléphonie_mobile" => true
  | _ => false

/-- Art. C 30(2): contribution des licences multiplier on IGS due (`0` if not applicable). -/
def licenceMultiplier (cls : String) : Int :=
  match cls.toLower with
  | "non_alcoholic" | "boissons_non_alcooliques" | "class1" => 1
  | "alcoholic" | "boissons_alcooliques" | "firearms" | "armes" | "gambling" | "jeux" | "class2" => 2
  | _ => 0

/-- Art. C 40(1): 10-band annual IGS tariff schedule (XAF) for `0 < turnover < 50 000 000`. -/
def igsTariffClass (turnover : Int) : Int :=
  if turnover <= 0 then 0
  else if turnover < 500000 then 20000
  else if turnover < 1000000 then 30000
  else if turnover < 1500000 then 40000
  else if turnover < 2000000 then 50000
  else if turnover < 2500000 then 60000
  else if turnover < 5000000 then 150000
  else if turnover < 10000000 then 300000
  else if turnover < 20000000 then 500000
  else if turnover < 30000000 then 1000000
  else if turnover < 50000000 then 2000000
  else 0

structure ParsedInput where
  turnover : Int
  liberalProfession : Bool
  sector : String
  mandatoryRealRegime : Bool
  realRegimeProbation : Bool
  cgaMember : Bool
  establishments : Int
  priorYearWithholdingCredit : Int
  licenceClass : String
  latePayment : Bool
  deriving Repr

def parseInput (j : Lean.Json) (co : Lean.Json) (fallbackTurnover : Int) : ParsedInput :=
  let turnover :=
    match firstInt? j ["eligibleTurnover", "annualTurnover", "annualRevenue", "revenue", "turnover"] with
    | some v => v
    | none =>
      match firstInt? co ["revenue", "annualRevenue", "turnover"] with
      | some v => v
      | none => pos fallbackTurnover
  let actStr := firstStr j ["activity", "cmIgsActivity", "igsActivity", "book3IgsActivity"] "commercial"
  let liberalProfession :=
    firstBool j ["liberalProfession"] false || isLiberalActivity actStr
  let sector := firstStr j ["sector"] ""
  let mandatoryRealRegime :=
    firstBool j ["mandatoryRealRegime", "investmentApproval", "dgiDerogation"] false
      || isMandatoryRealSector sector
  let realRegimeProbation := firstBool j ["realRegimeProbation"] false
  let cgaMember := firstBool j ["cgaMember"] false
  let rawEst :=
    match firstInt? j ["establishments", "igsEstablishments"] with
    | some n => if n <= 0 then 1 else n
    | none => 1
  let priorYearWithholdingCredit := pos (TaxKernel.K.«priorYearWithholdingCredit».int j 0)
  let licenceClass := firstStr j ["licenceClass", "book3LicenceClass"] ""
  let latePayment := firstBool j ["latePayment", "igsLatePayment"] false
  { turnover, liberalProfession, sector, mandatoryRealRegime, realRegimeProbation,
    cgaMember, establishments := rawEst, priorYearWithholdingCredit, licenceClass, latePayment }

structure EvalResult where
  charges : List Charge
  notes : List String

def evalParsed (p : ParsedInput) : EvalResult :=
  if p.turnover <= 0 then
    { charges := [], notes := [] }
  else
    let ceiling := if p.liberalProfession then igsCeilingLiberal else igsCeilingGeneral
    let repealedArt55Note :=
      "6000 Book III local IGS / LF 2026 transition (CGI 2026 Book I art. 55 Supprimé, art. 22(2), art. 93 quater, Book III arts. C 38–C 40): "
        ++ "Finance Law 2026 repealed Book I art. 55 and abolished the simplified tax regime (residual simplified-regime references remain in art. 22(2) at 5 % IS minimum perception and art. 93 sexies); "
        ++ "Book III arts. C 38–C 40 now govern the Impôt Général Synthétique (IGS)."
    let boundaryNote :=
      if p.turnover == ceiling then
        [s!"6000 Book III IGS threshold boundary (CGI 2026 art. C 39(1) vs art. 93 quater(1) & art. C 40(1)): turnover equals {ceiling} F CFA; art. 93 quater(1) and the art. C 40(1) tariff table strictly require turnover < {ceiling} F CFA (assigning the entity to the real regime), whereas art. C 39(1) uses 'n'excède pas'"]
      else []
    if p.mandatoryRealRegime then
      { charges := [],
        notes := [repealedArt55Note,
          "6000 Book III IGS exclusion (CGI 2026 art. 93 quater(2)(b)): entity assigned to the real regime regardless of turnover (regulated sector, Ord. 2025/002 approval, or DGI derogation); Book III IGS due = 0"] }
    else if p.realRegimeProbation then
      { charges := [],
        notes := [repealedArt55Note,
          "6000 Book III IGS probation (CGI 2026 art. 93 quinquies & art. C 39(2)): real-regime taxpayer whose turnover fell below the IGS ceiling remains in the real regime during the 2-year probationary period; Book III IGS due = 0"] }
    else if p.turnover >= ceiling then
      { charges := [],
        notes := [repealedArt55Note] ++ boundaryNote ++
          [s!"6000 Book III IGS ceiling exceeded (CGI 2026 art. 93 quater(2)(a)): annual turnover ({p.turnover} F CFA) >= {ceiling} F CFA; taxpayer falls under the real regime (Book III IGS due = 0)"] }
    else
      let unitTariff := igsTariffClass p.turnover
      let cgaUnit := if p.cgaMember then divR .down (unitTariff * (BP - cgaAbatementBps)) BP else unitTariff
      let grossIgs := cgaUnit * p.establishments
      let igsStatute :=
        if p.cgaMember then
          s!"CGI 2026 Livre I art. 93 quater(1), Livre III arts. C 7(1), C 38(1)-(2), C 39(1), C 40(1)&(4), C 42(1): Impôt Général Synthétique ({p.establishments} établissement(s), abattement CGA de 50 % appliqué)"
        else
          s!"CGI 2026 Livre I art. 93 quater(1), Livre III arts. C 7(1), C 38(1), C 39(1), C 40(1), C 42(1): Impôt Général Synthétique ({p.establishments} établissement(s))"
      let igsCharge :=
        charge Oecd.other igsTaxName p.turnover id (fun _ => grossIgs)
          (credit := p.priorYearWithholdingCredit) (refundable := false)
          (event := "annual_igs") (level := .local) (bearer := .entity) (statute := igsStatute)
      let licMult := licenceMultiplier p.licenceClass
      let licCharges :=
        if licMult > 0 then
          let licDue := grossIgs * licMult
          [charge Oecd.useOfGoods licenceTaxName grossIgs id (fun _ => licDue)
            (event := "annual_licence") (level := .local) (bearer := .entity)
            (statute := s!"CGI 2026 Livre III art. C 30(2): contribution des licences des contribuables soumis à l'IGS ({licMult} × IGS)")]
        else []
      let penCharges :=
        if p.latePayment then
          let penDue := divR .down (igsCharge.due * latePenaltyBps) BP
          [charge Oecd.other latePenaltyName igsCharge.due id (fun _ => penDue)
            (event := "late_payment") (level := .local) (bearer := .entity)
            (statute := "CGI 2026 Livre III art. C 45: pénalité de 50 % du montant de l'IGS exigible pour défaut de paiement dans les délais")]
        else []
      let scopeNote :=
        "6000 Book III IGS statutory scope (CGI 2026 art. C 38(1) & art. C 11(15)): IGS discharges patente (exempt under art. C 11(15)), VAT, and IRPP (BIC/BA/BNC), but art. C 38(1) does not list Impôt sur les Sociétés (IS) despite art. 93 quater(2)(a)(i) assigning companies with CA < 50 000 000 F CFA to IGS; existing corporate IS and patente families are not auto-offset."
      let smtNote :=
        if p.turnover >= smtThreshold then
          ["6000 Book III IGS compliance (CGI 2026 art. C 44(1), (3)): annual turnover >= 10 000 000 F CFA requires OHADA SMT accounting and DSF filing by 15 May."]
        else []
      let excessCredit := pos (p.priorYearWithholdingCredit - grossIgs)
      let creditNote :=
        if excessCredit > 0 then
          [s!"6000 Book III IGS withholding credit (CGI 2026 art. C 38(4), art. C 39(5)): prior-year invoice withholding credit exceeds gross IGS by {excessCredit} F CFA (non-refundable under Book III IGS)."]
        else []
      let excludedTaxesNote :=
        "6000 Book III IGS non-discharged levies (CGI 2026 art. C 38(3)): service fees, payroll charges, lease registration, property tax, and invoice withholdings remain separately applicable."
      { charges := [igsCharge] ++ licCharges ++ penCharges,
        notes := [repealedArt55Note, scopeNote] ++ smtNote ++ creditNote ++ [excludedTaxesNote] }

def evalGlobal (g : CanonGlobal) : EvalResult :=
  match book3Obj g with
  | none => { charges := [], notes := [] }
  | some j =>
      let co := companyJson g
      let p := parseInput j co g.company.turnover
      evalParsed p

def family : Family :=
  { name := "6000 Impôt Général Synthétique — Livre III (CGI 2026 arts. C 38–C 40, transition art. 55)",
    covers := [],
    run := fun _ g _ => (evalGlobal g).charges }

def unsupported (g : CanonGlobal) : List String :=
  (evalGlobal g).notes

-- ============================================================================
-- Compile-time unit checks on CGI 2026 Book I art. 93 quater & Book III arts. C 38–C 45
-- ============================================================================

private def runCase (pairs : List (String × Lean.Json)) (fallbackRev : Int := 0) : EvalResult :=
  let j := Lean.Json.mkObj pairs
  evalParsed (parseInput j (Lean.Json.mkObj []) fallbackRev)

-- 1. All 10 tariff bands of CGI 2026 Book III art. C 40(1)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard igsTariffClass 499999 == 20000
#guard igsTariffClass 500000 == 30000
#guard igsTariffClass 1000000 == 40000
#guard igsTariffClass 1500000 == 50000
#guard igsTariffClass 2000000 == 60000
#guard igsTariffClass 2500000 == 150000
#guard igsTariffClass 5000000 == 300000
#guard igsTariffClass 10000000 == 500000
#guard igsTariffClass 20000000 == 1000000
#guard igsTariffClass 30000000 == 2000000
#guard igsTariffClass 49999999 == 2000000
#guard igsTariffClass 50000000 == 0

-- 2. Example case: company revenue = 30 000 000 F CFA -> Class 10 = 2 000 000 F CFA
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCase [("revenue", Lean.toJson (30000000 : Int))]).charges.map (·.due) == [2000000]

-- 3. CGA 50 % abatement (art. C 38(2) & art. C 40(4)): 30 000 000 F CFA -> 1 000 000 F CFA
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCase [
  ("revenue", Lean.toJson (30000000 : Int)),
  ("cgaMember", Lean.toJson true)
]).charges.map (·.due) == [1000000]

-- 4. Liberal profession ceiling < 30 000 000 F CFA (art. 93 quater(1)(b)):
--    29 999 999 -> 1 000 000 F CFA; 30 000 000 -> real regime (0 IGS)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCase [
  ("revenue", Lean.toJson (29999999 : Int)),
  ("activity", Lean.toJson "liberal_profession")
]).charges.map (·.due) == [1000000]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCase [
  ("revenue", Lean.toJson (30000000 : Int)),
  ("activity", Lean.toJson "liberal_profession")
]).charges.map (·.due) == []

-- 5. General ceiling >= 50 000 000 F CFA -> real regime (0 IGS)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCase [("revenue", Lean.toJson (50000000 : Int))]).charges.map (·.due) == []

-- 6. Mandatory real-regime sector (art. 93 quater(2)(b)(i)) & 2-year probation (art. C 39(2)) -> 0 IGS
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCase [
  ("revenue", Lean.toJson (20000000 : Int)),
  ("sector", Lean.toJson "microfinance")
]).charges.map (·.due) == []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCase [
  ("revenue", Lean.toJson (20000000 : Int)),
  ("realRegimeProbation", Lean.toJson true)
]).charges.map (·.due) == []

-- 7. Multiple establishments (art. C 42(1)) & prior-year withholding credit (art. C 38(4))
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCase [
  ("revenue", Lean.toJson (15000000 : Int)),
  ("establishments", Lean.toJson (2 : Int)),
  ("priorYearWithholdingCredit", Lean.toJson (300000 : Int))
]).charges.map (·.due) == [700000]

-- 8. Contribution des licences (art. C 30(2)): 1x non-alcoholic, 2x alcoholic + art. C 45 50 % late penalty
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCase [
  ("revenue", Lean.toJson (10000000 : Int)),
  ("licenceClass", Lean.toJson "alcoholic"),
  ("latePayment", Lean.toJson true)
]).charges.map (·.due) == [500000, 1000000, 250000]

end CmGlobal.Y2026.Req63Book3LocalIgs

-- B6 statute tests: begin (F CFA, 2026; annual IGS of one establishment, inputs as read by parseInput; expected values by arithmetic from the anchored thresholds, rates and the art. C 40 (1) tariff (CmGlobal/Anchors.lean) and the quoted CGI 2026 articles; not the model's output)
section B6Req63
open CmGlobal.Y2026.Req63Book3LocalIgs
/- Art. 93 quater (1): IGS for annual turnover "inférieur à" 50 000 000 (a.) / 30 000 000 for liberal professions (b.);
   (2) a.: "égal ou supérieur" -> real regime, no IGS. Art. C 40 (1): 30 000 000 to < 50 000 000 -> 2 000 000;
   20 000 000 to < 30 000 000 -> 1 000 000.
   commercial 49 999 999 -> 2 000 000; 50 000 000 -> none; 50 000 001 -> none
   liberal 29 999 999 -> 1 000 000; 30 000 000 -> none -/
-- provenance: statute (CGI 2026 art. 93 quater (1) a. 50 000 000 F CFA, via anchor anchor_CmGlobal_Y2026_Req63Book3LocalIgs_igsCeilingGeneral; (1) b. 30 000 000 F CFA, via anchor anchor_CmGlobal_Y2026_Req63Book3LocalIgs_igsCeilingLiberal; art. C 40 (1) tariff, via anchor anchor_CmGlobal_Y2026_Req63Book3LocalIgs_igsTariffClass)
#guard (evalParsed (parseInput (Lean.Json.mkObj [("revenue", Lean.toJson (49999999 : Int))]) (Lean.Json.mkObj []) 0)).charges.map (·.due) == [2000000]
#guard (evalParsed (parseInput (Lean.Json.mkObj [("revenue", Lean.toJson (50000000 : Int))]) (Lean.Json.mkObj []) 0)).charges.map (·.due) == []
#guard (evalParsed (parseInput (Lean.Json.mkObj [("revenue", Lean.toJson (50000001 : Int))]) (Lean.Json.mkObj []) 0)).charges.map (·.due) == []
#guard (evalParsed (parseInput (Lean.Json.mkObj [("revenue", Lean.toJson (29999999 : Int)), ("liberalProfession", Lean.toJson true)]) (Lean.Json.mkObj []) 0)).charges.map (·.due) == [1000000]
#guard (evalParsed (parseInput (Lean.Json.mkObj [("revenue", Lean.toJson (30000000 : Int)), ("liberalProfession", Lean.toJson true)]) (Lean.Json.mkObj []) 0)).charges.map (·.due) == []
/- Art. C 38 (2), C 40 (4): the tariff is halved for a member of a Centre de Gestion Agréé. Turnover 10 000 000
   (C 40 (1): 10 000 000 to < 20 000 000 -> 500 000; C 44 accounting threshold met): 500 000 x 50 % = 250 000. -/
-- provenance: statute (CGI 2026 art. C 38 (2) "abattement de 50 % sur le tarif applicable" and C 40 (4) "réduits de moitié", via anchor anchor_CmGlobal_Y2026_Req63Book3LocalIgs_cgaAbatementBps)
#guard (evalParsed (parseInput (Lean.Json.mkObj [("revenue", Lean.toJson (10000000 : Int)), ("cgaMember", Lean.toJson true)]) (Lean.Json.mkObj []) 0)).charges.map (·.due) == [250000]
/- Art. C 45: 50 % penalty on IGS not paid in time. Turnover 5 000 000 (C 40 (1): 5 000 000 to < 10 000 000 ->
   300 000): IGS 300 000, penalty 50 % x 300 000 = 150 000. -/
-- provenance: statute (CGI 2026 art. C 45 pénalité de 50 %, via anchor anchor_CmGlobal_Y2026_Req63Book3LocalIgs_latePenaltyBps)
#guard (evalParsed (parseInput (Lean.Json.mkObj [("revenue", Lean.toJson (5000000 : Int)), ("latePayment", Lean.toJson true)]) (Lean.Json.mkObj []) 0)).charges.map (·.due) == [300000, 150000]
/- Art. C 44 (1), (3): OHADA SMT accounts and the DSF are required from 10 000 000 of annual turnover: no such
   obligation reported at 9 999 999, reported at 10 000 000. -/
-- provenance: statute (CGI 2026 art. C 44 (1), (3) 10 000 000 F CFA, via anchor anchor_CmGlobal_Y2026_Req63Book3LocalIgs_smtThreshold)
#guard ((evalParsed (parseInput (Lean.Json.mkObj [("revenue", Lean.toJson (9999999 : Int))]) (Lean.Json.mkObj []) 0)).notes.any (·.startsWith "6000 Book III IGS compliance")) == false
#guard ((evalParsed (parseInput (Lean.Json.mkObj [("revenue", Lean.toJson (10000000 : Int))]) (Lean.Json.mkObj []) 0)).notes.any (·.startsWith "6000 Book III IGS compliance")) == true
end B6Req63
-- B6 statute tests: end
