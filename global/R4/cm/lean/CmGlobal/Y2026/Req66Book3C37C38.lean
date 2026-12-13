import CmGlobal.Model
import TaxKernel.Keys

/-!
# Cameroon 2026 — CGI Book III Arts. C 37–C 38: Contribution des Licences, CGA Abatement & IGS Withholding


Tax year: 2026 only (effective 1 January 2026 under Loi n° 2025/012 du 17 décembre 2025 portant Loi de Finances
de la République du Cameroun pour l'exercice 2026).

## Official statutory sources verified
1. **French Official CGI 2026 (DGI, edited 1 Jan 2026, published 15 May 2026)**:
   - URL: `https://www.impots.cm/sites/default/files/documents/code%20general%20des%20impots%202026%20site%20dgi%20version%20francaise.pdf`
   - Held PDF: `world/B08-central-africa-fr/cm/law/cgi2026.pdf`
     (SHA256 `374c1d95ba2843dc0d8288cda11b681aed0ebee00bb1730aa9a7d345026025c5`)
   - Held TXT: `world/B08-central-africa-fr/cm/law/cgi2026.txt`
     (SHA256 `cd7ff7d02244d531d22c38b24b87bce1c8f343d5fad171df33637d6a5540ecec`)
   - Book III arts. C 13 (p. 227), C 26–C 38 (pp. 235–237), C 39–C 44 (pp. 237–240);
     Enacted Loi de Finances 2026 arts. C 37–C 38, C 44(1) (pp. 454–456);
     DGI Circular n° 001/MINFI/DGI/LRI/L paras 654–655, 661–662 (p. 858).
2. **English Official CGI 2026 (DGI, edited 1 Jan 2026)**:
   - URL: `https://www.impots.cm/sites/default/files/documents/CODE%20GENERAL%20DES%20IMPOTS%202026%20DGI%20VERSION%20ANGLAISE.pdf`
   - Fetched text SHA256 `375750f60215624d59a29592892604a23266273051359e13ac659de788f20826`
   - Book III Sections C 37–C 38 (pp. 211–212); Enacted Finance Law 2026 Sections C 37–C 38 (p. 324);
     DGI Circular para 581 (p. 581); Law 2024/020 Section C 38(2) (p. 250).

## Enacted Finance Law 2026 provisions modelled (2026 figures, XAF)
1. **Contribution des licences — CGI 2026 Book III arts. C 26–C 36 & LF 2026 art. C 37(1)**:
   - Scope (arts. C 26–C 27): Class 1 = non-alcoholic beverages (`boissons non alcoolisées`);
     Class 2 = alcoholic beverages (`boissons alcoolisées`), firearms/ammunition/explosives
     (`armes à feu, munitions et explosifs`), gambling/entertainment (`jeux de hasard et de divertissement`).
   - Per-establishment annual levy (art. C 29(2)): « La licence est due par établissement ».
   - Mixed activity (art. C 31): turnover declared for the licensed activity (`licenceTurnover`, else turnover).
   - Multiple licence classes in same establishment (art. C 33): highest class applies to all operations.
   - Independent of patente and IGS (art. C 35(1)–(2)).
   - Enacted LF 2026 art. C 37(1) multipliers (FR p. 454; EN p. 324):
     - Patente-regime taxpayers (`contribuables assujettis à la patente`):
       - Class 1: `2 × contribution des patentes`
       - Class 2: `4 × contribution des patentes`
       - Patente schedule (art. C 13, 2026): `< 50 000 000`: 0.494 % (floor 50 000, cap 140 000);
         `50 000 000 .. < 3 000 000 000`: 0.283 % (floor 141 500, cap 4 500 000);
         `>= 3 000 000 000`: 0.159 % (floor 5 000 000, cap 2 500 000 000).
     - IGS-regime taxpayers (`contribuables assujettis à l'Impôt Général Synthétique`):
       - Class 1: `1 × Impôt Général Synthétique`
       - Class 2: `2 × Impôt Général Synthétique`
       - IGS schedule (art. C 40(1), 2026): 10 annual bands from 20 000 (< 500 000) up to 2 000 000 (30 M .. < 50 M).
2. **50 % CGA / AMC abatement — LF 2026 art. C 37(2)**:
   - FR (LF 2026 p. 454): « (2) Les tarifs prévus à l'alinéa 1 du présent article font l'objet d'un abattement de
     50% pour les contribuables adhérents à un Centre de Gestion Agréé (CGA). »
   - EN (LF 2026 p. 324): « The tariffs set out in paragraph (1) above shall be subject to a 50% reduction for
     taxpayers under an Approved Management Centre (AMC). »
   - Applies across all taxpayers in art. C 37(1) (both patente-regime and IGS-regime taxpayers).
   - DGI Circular para 655 (FR p. 858) cumulative administrative verification conditions:
     taxpayer in active DGI file (`dgiActiveTaxpayer`, default `true`) and CGA promoter active (`cgaPromoterActive`,
     default `true`).
3. **IGS invoice withholdings — LF 2026 art. C 38(1), (2), (4) & DGI Circular paras 661–662 (FR pp. 454–455, 858)**:
   - Art. C 38(1): IGS is in discharge (`libératoire`) of patente, VAT, and IRPP (BIC, BA, BNC); payment enables
     imputation of withholdings suffered against taxes due for the following fiscal year.
   - Art. C 38(2): IGS taxpayers remain liable for service fees, `contributions des licences`, invoice withholdings
     by authorized entities (`retenues à la source des impôts et taxes sur leurs facturations aux entités habilitées`),
     and payroll charges.
   - Art. C 38(4) & Circular paras 661–662: income tax prepayments withheld on IGS taxpayers' tax-exclusive invoices:
     - `2 %` HT (`200 bps`) on invoices billed to authorized private enterprises (`entreprises privées`);
     - `5 %` HT (`500 bps`) on invoices billed to the State, CTD, and public establishments in public procurement
       (`commande publique`).
     - Credited against annual IGS due for the following fiscal year (not against quarterly IGS instalments).

## Consolidation & bilingual text discrepancies documented (arts. C 37–C 38)
- **FR Consolidated CGI 2026 art. C 37 (p. 236)**: omits LF 2026 art. C 37(2) (50 % CGA abatement on licence
  tariffs) and retains the superseded `"Impôt Libératoire"` column header.
- **FR Consolidated CGI 2026 art. C 38 (p. 237)**: erroneously inserts LF 2026 art. C 37(2) as art. C 38(2) even
  though art. C 38(1) contains no tariff table, shifts paragraphs (2)–(4) to (3)–(5), omits the second sentence of
  LF 2026 art. C 38(1), and drops `"sur leurs facturations aux entités habilitées à retenir à la source"`.
- **EN Consolidated CGI 2026 Section C 37 (p. 211)**: omits the entire Section C 37(1) tariff table, leaving only
  paragraph (2) (50 % AMC reduction).
- **EN Finance Law 2026 (p. 324) & EN Consolidated CGI 2026 Section C 38(2) (p. 212)**: mistranslate French
  `"contributions des licences"` as `"Business licences"` (patente), contradicting Section C 38(1)'s discharge of
  the business licence (cf. Law 2024/020 EN p. 250 `"liquor licence fee"`).
- **DGI Circular para 654 (FR p. 858 / EN para 581 p. 581)**: states that art. C 37(2)'s 50 % CGA reduction applies
  only to IGS taxpayers, narrower than enacted LF 2026 art. C 37(2).
- **Art. C 40(4) & art. C 44(1) vs misplaced FR Consolidated art. C 38(2)**: on IGS itself, art. C 40(4) restricts
  the 50 % CGA abatement to IGS taxpayers subject to accounting obligations (`CA >= 10 000 000 F CFA`, art. C 44(1)).

## Provision conditions checklist
1. Licensed activity class (`licenceClass` / `licenceClasses` / `c37LicenceClass` / `c37LicenceClasses`): input flag.
2. Taxpayer regime (`regime`: `"auto"`, `"patente"`, `"igs"`): modelled from art. 93 quater & art. C 39(1)–(2)
   ceilings (`50 M` general / `30 M` liberal profession), mandatory real-regime sectors, and probation flag.
3. Turnover / licensed-activity turnover (art. C 29(3), C 31): modelled (`licenceTurnover`, `turnover`, `revenue`,
   falling back to `company.revenue` then `g.company.turnover`).
4. Number of establishments (art. C 29(2)): modelled (`establishments`, default `1`).
5. Multiple classes in same establishment (art. C 33): modelled (highest class applies).
6. CGA / AMC membership (LF 2026 art. C 37(2)): input flag (`cgaMember` / `amcMember` / `c37CgaMember`, falling
   back to `company.cgaMember`).
7. Active DGI taxpayer & CGA promoter verification (DGI Circular para 655): input flags (`dgiActiveTaxpayer`,
   `cgaPromoterActive`, both default `true`).
8. IGS invoice withholdings (art. C 38(2), (4) & Circular para 661): modelled via `igsPrivateInvoices` (2 % HT)
   and `igsPublicInvoices` (5 % HT), emitted with `bearer := .withheld`.
9. Service fees, payroll charges, art. 74 natural-person declaration, quarterly vs next-year imputation timing:
   not modelled as separate levies (documented in `unsupported` notes).

## Input keys
Opt-in payload object under `company` or root JSON:
`cmBook3C37C38` | `book3C37C38` | `book3LocalC37C38` | `localLicenceC37` | `municipalLicence`
or direct keys on `company`:
`c37LicenceClass` | `c37LicenceClasses` | `c37LicenceRegime` | `c37CgaMember` |
`igsPrivateInvoices` | `igsPublicInvoices` | `c38InvoicePrivate` | `c38InvoicePublic`.

Fields inside the payload (or direct equivalents on `company`):
- `licenceClass` / `c37LicenceClass` (String): `"class1"` / `"non_alcoholic"` / `"boissons_non_alcoolisees"` or
  `"class2"` / `"alcoholic"` / `"boissons_alcooliques"` / `"firearms"` / `"armes"` / `"gambling"` / `"jeux"`.
- `licenceClasses` / `c37LicenceClasses` (Array of String): multiple classes in one establishment (art. C 33 max).
- `regime` / `c37LicenceRegime` (String, default `"auto"`): `"auto"`, `"patente"`, or `"igs"`.
- `licenceTurnover` / `turnover` / `revenue` / `annualRevenue` (Int, XAF): turnover for art. C 13 / C 40(1).
- `activity` (String, default `"commercial"`), `liberalProfession` (Bool, default `false`), `sector` (String),
  `mandatoryRealRegime` (Bool, default `false`), `realRegimeProbation` (Bool, default `false`).
- `establishments` (Int, default `1`): art. C 29(2) establishment count.
- `cgaMember` / `amcMember` / `c37CgaMember` (Bool, default `false`): LF 2026 art. C 37(2) 50 % CGA abatement.
- `dgiActiveTaxpayer` (Bool, default `true`), `cgaPromoterActive` (Bool, default `true`): Circular para 655 checks.
- `patenteAmount` / `igsAmount` (Int, XAF, optional): explicit base tax override if already determined.
- `igsPrivateInvoices` / `privateInvoices` / `c38InvoicePrivate` (Int, XAF): HT invoices to private withholding
  entities (2 % withholding, art. C 38(4) & Circular para 661).
- `igsPublicInvoices` / `publicInvoices` / `c38InvoicePublic` (Int, XAF): HT invoices to State/CTD/public
  procurement (5 % withholding, art. C 38(4) & Circular para 661).
-/

namespace CmGlobal.Y2026.Req66Book3C37C38
open TaxKernel TaxKernel.Global

/-- Art. 93 quater(1)(a) & art. C 39(1): general IGS turnover ceiling (50 000 000 F CFA). -/
def igsCeilingGeneral : Int := 50000000

/-- Art. 93 quater(1)(b) & art. C 39(1): liberal-profession IGS turnover ceiling (30 000 000 F CFA). -/
def igsCeilingLiberal : Int := 30000000

/-- Art. C 44(1): OHADA SMT accounting threshold relevant to art. C 40(4) IGS CGA abatement (10 000 000 F CFA). -/
def smtThreshold : Int := 10000000

/-- LF 2026 art. C 37(2): 50 % CGA / AMC abatement on contribution des licences tariffs (5000 bps). -/
def cgaAbatementBps : Int := 5000

/-- Art. C 38(4) & DGI Circular para 661: 2 % HT income tax prepayment withheld by private entities (200 bps). -/
def privateWithholdingBps : Int := 200

/-- Art. C 38(4) & DGI Circular para 661: 5 % HT income tax prepayment withheld in public procurement (500 bps). -/
def publicWithholdingBps : Int := 500

def licencePatenteTaxName : String :=
  "Contribution des licences — contribuable patente (LF 2026 art. C 37)"

def licenceIgsTaxName : String :=
  "Contribution des licences — contribuable IGS (LF 2026 art. C 37)"

def privateWithholdingTaxName : String :=
  "Retenue à la source sur facturations IGS — entreprises privées 2 % (CGI 2026 art. C 38(2), (4))"

def publicWithholdingTaxName : String :=
  "Retenue à la source sur facturations IGS — commande publique 5 % (CGI 2026 art. C 38(2), (4))"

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

/-- Direct company keys that opt a company row into CGI 2026 Book III arts. C 37–C 38 evaluation. -/
def directTriggerKeys : List String :=
  [ "c37LicenceClass", "c37LicenceClasses", "c37LicenceRegime", "c37CgaMember",
    "igsPrivateInvoices", "igsPublicInvoices", "c38InvoicePrivate", "c38InvoicePublic" ]

def hasDirectTrigger (co : Lean.Json) : Bool :=
  directTriggerKeys.any (hasKey co)

/-- Locate the Book III arts. C 37–C 38 JSON payload; returns `none` for rows without C 37/C 38 inputs. -/
def c37c38Obj (g : CanonGlobal) : Option Lean.Json :=
  if g.entity != .company then none
  else
    let co := companyJson g
    objVal? co "cmBook3C37C38"
      <|> objVal? co "book3C37C38"
      <|> objVal? co "book3LocalC37C38"
      <|> objVal? co "localLicenceC37"
      <|> objVal? co "municipalLicence"
      <|> objVal? g.raw "cmBook3C37C38"
      <|> objVal? g.raw "book3C37C38"
      <|> objVal? g.raw "book3LocalC37C38"
      <|> objVal? g.raw "localLicenceC37"
      <|> objVal? g.raw "municipalLicence"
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

def strArrayField (j : Lean.Json) (k : String) : List String :=
  match j.getObjVal? k with
  | .ok (.arr xs) =>
    xs.toList.filterMap fun x =>
      match x with
      | .str s => some s
      | _ => none
  | _ => []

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

/-- CGI 2026 Book III arts. C 26–C 27: licence class (`0` none, `1` non-alcoholic, `2` alcoholic/firearms/gambling). -/
def parseLicenceClass (s : String) : Nat :=
  match s.toLower with
  | "1" | "class1" | "classe1" | "non_alcoholic" | "boissons_non_alcoolisees" | "boissons_non_alcoolisées" => 1
  | "2" | "class2" | "classe2" | "alcoholic" | "boissons_alcoolisees" | "boissons_alcoolisées"
  | "firearms" | "armes" | "weapons" | "explosives" | "gambling" | "jeux" | "entertainment" => 2
  | _ => 0

/-- Art. C 33: when multiple licensed activities occur in one establishment, the highest licence class applies. -/
def highestLicenceClass (single : String) (multi : List String) : Nat :=
  let all := parseLicenceClass single :: multi.map parseLicenceClass
  all.foldl max 0

/-- CGI 2026 Book III art. C 13: statutory contribution des patentes schedule (XAF) by turnover size tier. -/
def patenteSchedule (turnover : Int) : Int :=
  let t := pos turnover
  if t < 50000000 then
    min 140000 (max 50000 (t * 4940 / 1000000))
  else if t < 3000000000 then
    min 4500000 (max 141500 (t * 2830 / 1000000))
  else
    min 2500000000 (max 5000000 (t * 1590 / 1000000))

/-- CGI 2026 Book III art. C 40(1): 10-band annual IGS tariff schedule (XAF) for `0 < turnover < 50 000 000`. -/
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

/-- LF 2026 art. C 37(1): multiplier on patente (`2` for class 1, `4` for class 2). -/
def patenteLicenceMultiplier (cls : Nat) : Int :=
  match cls with
  | 1 => 2
  | 2 => 4
  | _ => 0

/-- LF 2026 art. C 37(1): multiplier on IGS (`1` for class 1, `2` for class 2). -/
def igsLicenceMultiplier (cls : Nat) : Int :=
  match cls with
  | 1 => 1
  | 2 => 2
  | _ => 0

/-- LF 2026 art. C 37(2): apply 50 % CGA / AMC abatement to a licence tariff amount. -/
def applyCgaAbatement (amount : Int) : Int :=
  let a := pos amount
  a - (a * cgaAbatementBps / 10000)

inductive RegimeMode where
  | auto
  | patente
  | igs
  deriving Repr, BEq

def parseRegimeMode (s : String) : RegimeMode :=
  match s.toLower with
  | "patente" | "real" | "reel" | "réel" | "business_licence" => .patente
  | "igs" | "synthetique" | "synthétique" => .igs
  | _ => .auto

structure ParsedInput where
  turnover : Int
  licenceClass : Nat
  multiClassApplied : Bool
  regimeMode : RegimeMode
  liberalProfession : Bool
  mandatoryRealRegime : Bool
  realRegimeProbation : Bool
  establishments : Int
  cgaMember : Bool
  dgiActiveTaxpayer : Bool
  cgaPromoterActive : Bool
  patenteOverride : Int
  igsOverride : Int
  privateInvoices : Int
  publicInvoices : Int
  deriving Repr

def parseInput (j : Lean.Json) (co : Lean.Json) (fallbackTurnover : Int) : ParsedInput :=
  let turnover :=
    match firstInt? j ["licenceTurnover", "annualTurnover", "annualRevenue", "revenue", "turnover"] with
    | some v => v
    | none =>
      match firstInt? co ["revenue", "annualRevenue", "turnover"] with
      | some v => v
      | none => pos fallbackTurnover
  let singleCls := firstStr j ["licenceClass", "c37LicenceClass"] ""
  let multiCls :=
    let a := strArrayField j "licenceClasses"
    if a.isEmpty then strArrayField j "c37LicenceClasses" else a
  let licenceClass := highestLicenceClass singleCls multiCls
  let distinctNonZero :=
    ((parseLicenceClass singleCls :: multiCls.map parseLicenceClass).filter (· > 0)).eraseDups
  let multiClassApplied := distinctNonZero.length > 1
  let regimeMode := parseRegimeMode (firstStr j ["regime", "c37LicenceRegime"] "auto")
  let actStr := firstStr j ["activity", "cmIgsActivity", "igsActivity"]
    (firstStr co ["activity", "cmIgsActivity", "igsActivity"] "commercial")
  let liberalProfession :=
    firstBool j ["liberalProfession"] (firstBool co ["liberalProfession"] false) || isLiberalActivity actStr
  let sector := firstStr j ["sector"] (firstStr co ["sector"] "")
  let mandatoryRealRegime :=
    firstBool j ["mandatoryRealRegime", "investmentApproval", "dgiDerogation"]
      (firstBool co ["mandatoryRealRegime", "investmentApproval", "dgiDerogation"] false)
      || isMandatoryRealSector sector
  let realRegimeProbation :=
    firstBool j ["realRegimeProbation"] (firstBool co ["realRegimeProbation"] false)
  let rawEst :=
    match firstInt? j ["establishments", "licenceEstablishments"] with
    | some n => if n <= 0 then 1 else n
    | none => 1
  let cgaMember :=
    firstBool j ["cgaMember", "amcMember", "c37CgaMember"]
      (firstBool co ["cgaMember", "amcMember", "c37CgaMember"] false)
  let dgiActiveTaxpayer := firstBool j ["dgiActiveTaxpayer"] true
  let cgaPromoterActive := firstBool j ["cgaPromoterActive"] true
  let patenteOverride :=
    match firstInt? j ["patenteAmount", "patenteOverride"] with
    | some v => v
    | none => 0
  let igsOverride :=
    match firstInt? j ["igsAmount", "igsOverride"] with
    | some v => v
    | none => 0
  let privateInvoices :=
    match firstInt? j ["igsPrivateInvoices", "privateInvoices", "c38InvoicePrivate"] with
    | some v => v
    | none => 0
  let publicInvoices :=
    match firstInt? j ["igsPublicInvoices", "publicInvoices", "c38InvoicePublic"] with
    | some v => v
    | none => 0
  { turnover, licenceClass, multiClassApplied, regimeMode, liberalProfession, mandatoryRealRegime,
    realRegimeProbation, establishments := rawEst, cgaMember, dgiActiveTaxpayer, cgaPromoterActive,
    patenteOverride, igsOverride, privateInvoices, publicInvoices }

structure EvalResult where
  charges : List Charge
  notes : List String

def evalParsed (p : ParsedInput) : EvalResult :=
  let ceiling := if p.liberalProfession then igsCeilingLiberal else igsCeilingGeneral
  let autoIsIgs :=
    !p.mandatoryRealRegime && !p.realRegimeProbation && p.turnover > 0 && p.turnover < ceiling
  let useIgs :=
    match p.regimeMode with
    | .igs => true
    | .patente => false
    | .auto => autoIsIgs
  let cgaEligible := p.cgaMember && p.dgiActiveTaxpayer && p.cgaPromoterActive
  let consolidationBaseNote :=
    "5200/6000 Book III arts. C 37–C 38 enacted LF 2026 vs consolidated texts (Loi n° 2025/012 arts. C 37–C 38): "
      ++ "enacted Finance Law 2026 applies the art. C 37(1) licence tariff table (patente 2x/4x; IGS 1x/2x) together with "
      ++ "the art. C 37(2) 50 % CGA/AMC abatement to all covered licence taxpayers; FR Consolidated CGI 2026 omits "
      ++ "art. C 37(2) and pastes it into art. C 38(2), EN Consolidated CGI 2026 omits the art. C 37(1) tariff table, "
      ++ "and EN LF 2026 / Consolidated CGI art. C 38(2) mistranslate 'contributions des licences' as 'Business licences'."
  -- 1. Contribution des licences (CGI 2026 Book III arts. C 26–C 36 & LF 2026 art. C 37(1)–(2))
  let (licCharges, licNotes) :=
    if p.licenceClass == 0 then
      ([], [])
    else if useIgs then
      let unitIgs :=
        if p.igsOverride > 0 then p.igsOverride
        else if p.turnover > 0 && p.turnover < ceiling && !p.mandatoryRealRegime && !p.realRegimeProbation then
          igsTariffClass p.turnover
        else 0
      let mult := igsLicenceMultiplier p.licenceClass
      if unitIgs <= 0 || mult <= 0 then
        ([], ["5200 Book III art. C 37 (IGS licence): turnover is outside IGS eligibility or zero and no igsAmount override was supplied; licence due = 0"])
      else
        let grossTariff := unitIgs * mult * p.establishments
        let reliefFn : Int → Int := if cgaEligible then applyCgaAbatement else id
        let clsLabel := if p.licenceClass == 1 then "Classe 1 (boissons non alcoolisées)" else "Classe 2 (boissons alcoolisées / armes / jeux)"
        let stat :=
          if cgaEligible then
            s!"Loi de Finances 2026 (Loi n° 2025/012) art. C 37(1)–(2) & CGI 2026 Livre III arts. C 26–C 35: contribution des licences ({clsLabel}, contribuable IGS, {mult} × IGS × {p.establishments} établissement(s), abattement CGA de 50 % appliqué)"
          else
            s!"Loi de Finances 2026 (Loi n° 2025/012) art. C 37(1) & CGI 2026 Livre III arts. C 26–C 35: contribution des licences ({clsLabel}, contribuable IGS, {mult} × IGS × {p.establishments} établissement(s))"
        let c :=
          charge Oecd.useOfGoods licenceIgsTaxName grossTariff reliefFn id
            (event := "annual_licence_c37") (level := .local) (bearer := .entity) (statute := stat)
        let extraNotes :=
          (if p.cgaMember && !cgaEligible then
            ["5200 Book III art. C 37(2) & DGI Circular para 655: 50 % CGA abatement denied because cumulative active-file conditions (dgiActiveTaxpayer, cgaPromoterActive) are not satisfied."]
           else [])
          ++ (if p.multiClassApplied then
            ["5200 Book III art. C 33: multiple licence classes reported for the same establishment; highest class (Class 2) applied to all operations."]
           else [])
          ++ (if cgaEligible && p.turnover > 0 && p.turnover < smtThreshold then
            ["6000 Book III art. C 40(4) & art. C 44(1) vs FR Consolidated art. C 38(2): the 50 % CGA abatement on contribution des licences (LF 2026 art. C 37(2)) has no 10 M turnover floor, whereas the 50 % CGA abatement on IGS itself (art. C 40(4)) requires accounting obligations (CA >= 10 000 000 F CFA under art. C 44(1))."]
           else [])
        ([c], extraNotes)
    else
      -- Patente-regime taxpayer
      let unitPatente :=
        if p.patenteOverride > 0 then p.patenteOverride
        else if p.turnover > 0 then patenteSchedule p.turnover
        else 0
      let mult := patenteLicenceMultiplier p.licenceClass
      if unitPatente <= 0 || mult <= 0 then
        ([], ["5200 Book III art. C 37 (patente licence): positive turnover or patenteAmount override required to compute patente-based contribution des licences"])
      else
        let grossTariff := unitPatente * mult * p.establishments
        let reliefFn : Int → Int := if cgaEligible then applyCgaAbatement else id
        let clsLabel := if p.licenceClass == 1 then "Classe 1 (boissons non alcoolisées)" else "Classe 2 (boissons alcoolisées / armes / jeux)"
        let stat :=
          if cgaEligible then
            s!"Loi de Finances 2026 (Loi n° 2025/012) art. C 37(1)–(2) & CGI 2026 Livre III arts. C 13, C 26–C 35: contribution des licences ({clsLabel}, contribuable patente, {mult} × patente × {p.establishments} établissement(s), abattement CGA de 50 % appliqué)"
          else
            s!"Loi de Finances 2026 (Loi n° 2025/012) art. C 37(1) & CGI 2026 Livre III arts. C 13, C 26–C 35: contribution des licences ({clsLabel}, contribuable patente, {mult} × patente × {p.establishments} établissement(s))"
        let c :=
          charge Oecd.useOfGoods licencePatenteTaxName grossTariff reliefFn id
            (event := "annual_licence_c37") (level := .local) (bearer := .entity) (statute := stat)
        let extraNotes :=
          (if cgaEligible then
            ["5200 Book III art. C 37(2) vs DGI Circular para 654: enacted LF 2026 art. C 37(2) grants the 50 % CGA abatement to all tariffs in art. C 37(1) (including patente-regime taxpayers), whereas DGI Circular para 654 (EN para 581) limits administrative guidance to IGS taxpayers."]
           else if p.cgaMember && !cgaEligible then
            ["5200 Book III art. C 37(2) & DGI Circular para 655: 50 % CGA abatement denied because cumulative active-file conditions (dgiActiveTaxpayer, cgaPromoterActive) are not satisfied."]
           else [])
          ++ (if p.multiClassApplied then
            ["5200 Book III art. C 33: multiple licence classes reported for the same establishment; highest class (Class 2) applied to all operations."]
           else [])
        ([c], extraNotes)
  -- 2. IGS invoice withholdings (LF 2026 art. C 38(1), (2), (4) & DGI Circular paras 661–662)
  let igsEligibleForWithholding :=
    useIgs || (p.regimeMode == .auto && p.turnover == 0 && !p.mandatoryRealRegime && !p.realRegimeProbation)
  let hasInvoices := p.privateInvoices > 0 || p.publicInvoices > 0
  let (whCharges, whNotes) :=
    if !hasInvoices then
      ([], [])
    else if !igsEligibleForWithholding then
      ([], ["6000 Book III art. C 38(2), (4): IGS invoice withholding (2 % private / 5 % public procurement) applies only to IGS-regime taxpayers; entity is outside IGS regime."])
    else
      let privCharges :=
        if p.privateInvoices > 0 then
          [charge Oecd.other privateWithholdingTaxName p.privateInvoices id
            (fun b => b * privateWithholdingBps / 10000)
            (event := "igs_invoice_withholding_private") (level := .local) (bearer := .withheld)
            (statute := "Loi de Finances 2026 art. C 38(1), (2), (4) & Circulaire DGI n° 001 paras 661–662: retenue à la source d'acompte d'impôt sur le revenu de 2 % HT sur facturations des contribuables IGS aux entreprises privées habilitées (imputable sur l'IGS de l'exercice suivant)")]
        else []
      let pubCharges :=
        if p.publicInvoices > 0 then
          [charge Oecd.other publicWithholdingTaxName p.publicInvoices id
            (fun b => b * publicWithholdingBps / 10000)
            (event := "igs_invoice_withholding_public") (level := .local) (bearer := .withheld)
            (statute := "Loi de Finances 2026 art. C 38(1), (2), (4) & Circulaire DGI n° 001 paras 661–662: retenue à la source d'acompte d'impôt sur le revenu de 5 % HT sur facturations des contribuables IGS à l'État, CTD et établissements publics dans le cadre de la commande publique (imputable sur l'IGS de l'exercice suivant)")]
        else []
      let timingNote :=
        ["6000 Book III art. C 38(1), (4) & DGI Circular para 662: income tax prepayments withheld on IGS taxpayers' invoices (2 % private / 5 % public procurement) are imputable only against annual IGS due for the following fiscal year, not against quarterly IGS instalments."]
      (privCharges ++ pubCharges, timingNote)
  let allCharges := licCharges ++ whCharges
  let allNotes :=
    if allCharges.isEmpty && licNotes.isEmpty && whNotes.isEmpty then []
    else consolidationBaseNote :: (licNotes ++ whNotes)
  { charges := allCharges, notes := allNotes }

def evalGlobal (g : CanonGlobal) : EvalResult :=
  match c37c38Obj g with
  | none => { charges := [], notes := [] }
  | some j => evalParsed (parseInput j (companyJson g) g.company.turnover)

def family : Family :=
  { name := "5200/6000 Contribution des licences & retenues IGS — Livre III (LF 2026 arts. C 37–C 38)",
    covers := [],
    run := fun _ g _ => (evalGlobal g).charges }

def unsupported (g : CanonGlobal) : List String :=
  (evalGlobal g).notes

-- ============================================================================
-- Compile-time unit checks on CGI 2026 Book III arts. C 13, C 26–C 38 & LF 2026
-- ============================================================================

private def runCase (pairs : List (String × Lean.Json)) (coPairs : List (String × Lean.Json) := [])
    (fallbackRev : Int := 0) : EvalResult :=
  evalParsed (parseInput (Lean.Json.mkObj pairs) (Lean.Json.mkObj coPairs) fallbackRev)

-- 1. Statutory patente schedule (art. C 13) matching Other.lean
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard patenteSchedule 20000000 == 98800
#guard patenteSchedule 5000000 == 50000       -- small-tier floor
#guard patenteSchedule 40000000 == 140000     -- small-tier cap
#guard patenteSchedule 50000000 == 141500     -- medium-tier floor
#guard patenteSchedule 1000000000 == 2830000  -- medium-tier proportional
#guard patenteSchedule 3000000000 == 5000000  -- large-tier floor
#guard patenteSchedule 12000000000 == 19080000

-- 2. Patente-regime contribution des licences at CA = 20 000 000 (patente = 98 800):
--    Class 1 = 2 × 98 800 = 197 600; Class 2 = 4 × 98 800 = 395 200
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCase [
  ("revenue", Lean.toJson (20000000 : Int)),
  ("regime", Lean.toJson "patente"),
  ("licenceClass", Lean.toJson "class1")
]).charges.map (·.due) == [197600]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCase [
  ("revenue", Lean.toJson (20000000 : Int)),
  ("regime", Lean.toJson "patente"),
  ("licenceClass", Lean.toJson "class2")
]).charges.map (·.due) == [395200]

-- 3. LF 2026 art. C 37(2) 50 % CGA abatement on patente-regime licences (vs FR Consolidated omission & Circular para 654):
--    Class 1 -> 98 800; Class 2 -> 197 600
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCase [
  ("revenue", Lean.toJson (20000000 : Int)),
  ("regime", Lean.toJson "patente"),
  ("licenceClass", Lean.toJson "class1"),
  ("cgaMember", Lean.toJson true)
]).charges.map (·.due) == [98800]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCase [
  ("revenue", Lean.toJson (20000000 : Int)),
  ("regime", Lean.toJson "patente"),
  ("licenceClass", Lean.toJson "class2"),
  ("cgaMember", Lean.toJson true)
]).charges.map (·.due) == [197600]

-- 4. IGS-regime contribution des licences at CA = 20 000 000 (IGS = 1 000 000):
--    Class 1 = 1 × 1 000 000 = 1 000 000; Class 2 = 2 × 1 000 000 = 2 000 000
--    With LF 2026 art. C 37(2) 50 % CGA abatement: Class 1 = 500 000; Class 2 = 1 000 000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCase [
  ("revenue", Lean.toJson (20000000 : Int)),
  ("licenceClass", Lean.toJson "non_alcoholic")
]).charges.map (·.due) == [1000000]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCase [
  ("revenue", Lean.toJson (20000000 : Int)),
  ("licenceClass", Lean.toJson "alcoholic")
]).charges.map (·.due) == [2000000]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCase [
  ("revenue", Lean.toJson (20000000 : Int)),
  ("licenceClass", Lean.toJson "non_alcoholic"),
  ("cgaMember", Lean.toJson true)
]).charges.map (·.due) == [500000]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCase [
  ("revenue", Lean.toJson (20000000 : Int)),
  ("licenceClass", Lean.toJson "alcoholic"),
  ("cgaMember", Lean.toJson true)
]).charges.map (·.due) == [1000000]

-- 5. Art. C 33 (multiple classes -> highest class applies) & art. C 29(2) (per establishment)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCase [
  ("revenue", Lean.toJson (20000000 : Int)),
  ("licenceClasses", Lean.toJson (["non_alcoholic", "gambling"] : List String)),
  ("establishments", Lean.toJson (2 : Int)),
  ("cgaMember", Lean.toJson true)
]).charges.map (·.due) == [2000000]

-- 6. DGI Circular para 655: inactive taxpayer or inactive CGA promoter denies 50 % abatement
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCase [
  ("revenue", Lean.toJson (20000000 : Int)),
  ("licenceClass", Lean.toJson "class2"),
  ("cgaMember", Lean.toJson true),
  ("dgiActiveTaxpayer", Lean.toJson false)
]).charges.map (·.due) == [2000000]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCase [
  ("revenue", Lean.toJson (20000000 : Int)),
  ("licenceClass", Lean.toJson "class2"),
  ("cgaMember", Lean.toJson true),
  ("cgaPromoterActive", Lean.toJson false)
]).charges.map (·.due) == [2000000]

-- 7. Auto regime switches to patente at CA >= 50 000 000 (e.g. CA = 200 000 000 -> patente = 566 000):
--    Class 2 = 4 × 566 000 = 2 264 000; with 50 % CGA = 1 132 000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCase [
  ("revenue", Lean.toJson (200000000 : Int)),
  ("licenceClass", Lean.toJson "class2")
]).charges.map (·.due) == [2264000]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCase [
  ("revenue", Lean.toJson (200000000 : Int)),
  ("licenceClass", Lean.toJson "class2"),
  ("cgaMember", Lean.toJson true)
]).charges.map (·.due) == [1132000]

-- 8. Art. C 38(2), (4) & DGI Circular para 661: IGS invoice withholdings (2 % private, 5 % public procurement)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCase [
  ("revenue", Lean.toJson (20000000 : Int)),
  ("igsPrivateInvoices", Lean.toJson (10000000 : Int)),
  ("igsPublicInvoices", Lean.toJson (10000000 : Int))
]).charges.map (·.due) == [200000, 500000]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCase [
  ("revenue", Lean.toJson (20000000 : Int)),
  ("igsPrivateInvoices", Lean.toJson (10000000 : Int))
]).charges.map (·.bearer) == [.withheld]

-- 9. Bare company row without C 37/C 38 inputs is silent (no regression on existing company rows)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (evalGlobal {
  id := "CM_loc37",
  entity := .company,
  household := { id := "CM_loc37" },
  company := { turnover := 0, profit := 3000000, payroll := 0 },
  raw := (Lean.Json.parse "{\"company\": {\"revenue\": 20000000, \"profit\": 3000000}}").toOption.getD Lean.Json.null
}).charges.isEmpty

end CmGlobal.Y2026.Req66Book3C37C38

-- B6 statute tests: begin (F CFA, 2026; inputs as read by parseInput, regime chosen by turnover; expected values by arithmetic from the anchored thresholds, rates and the art. C 40 (1) tariff (CmGlobal/Anchors.lean) and the quoted LF 2026 / CGI 2026 articles; not the model's output)
section B6Req66
open CmGlobal.Y2026.Req66Book3C37C38
/- Art. C 38 (4) as enacted by LF 2026: income-tax prepayments withheld on invoices of IGS taxpayers, 2 % HT to private
   enterprises, 5 % HT in public procurement; only for IGS taxpayers (art. 93 quater (1): turnover below 50 000 000,
   30 000 000 for liberal professions).
   turnover 49 999 999, private invoices 1 000 000: 2 % = 20 000; turnover 50 000 000: real regime, nothing withheld
   liberal 29 999 999: 20 000; liberal 30 000 000: nothing
   turnover 20 000 000, public invoices 1 000 000: 5 % = 50 000; private 2 000 000 + public 2 000 000: 40 000 and 100 000 -/
-- provenance: statute (LF 2026 art. C 38 (4) 2 % / 5 % HT, via anchors anchor_CmGlobal_Y2026_Req66Book3C37C38_privateWithholdingBps / _publicWithholdingBps; CGI 2026 art. 93 quater (1) 50 000 000 / 30 000 000 F CFA, via anchors anchor_CmGlobal_Y2026_Req66Book3C37C38_igsCeilingGeneral / _igsCeilingLiberal)
#guard (evalParsed (parseInput (Lean.Json.mkObj [("revenue", Lean.toJson (49999999 : Int)), ("igsPrivateInvoices", Lean.toJson (1000000 : Int))]) (Lean.Json.mkObj []) 0)).charges.map (·.due) == [20000]
#guard (evalParsed (parseInput (Lean.Json.mkObj [("revenue", Lean.toJson (50000000 : Int)), ("igsPrivateInvoices", Lean.toJson (1000000 : Int))]) (Lean.Json.mkObj []) 0)).charges.map (·.due) == []
#guard (evalParsed (parseInput (Lean.Json.mkObj [("revenue", Lean.toJson (29999999 : Int)), ("liberalProfession", Lean.toJson true), ("igsPrivateInvoices", Lean.toJson (1000000 : Int))]) (Lean.Json.mkObj []) 0)).charges.map (·.due) == [20000]
#guard (evalParsed (parseInput (Lean.Json.mkObj [("revenue", Lean.toJson (30000000 : Int)), ("liberalProfession", Lean.toJson true), ("igsPrivateInvoices", Lean.toJson (1000000 : Int))]) (Lean.Json.mkObj []) 0)).charges.map (·.due) == []
#guard (evalParsed (parseInput (Lean.Json.mkObj [("revenue", Lean.toJson (20000000 : Int)), ("igsPublicInvoices", Lean.toJson (1000000 : Int))]) (Lean.Json.mkObj []) 0)).charges.map (·.due) == [50000]
#guard (evalParsed (parseInput (Lean.Json.mkObj [("revenue", Lean.toJson (20000000 : Int)), ("igsPrivateInvoices", Lean.toJson (2000000 : Int)), ("igsPublicInvoices", Lean.toJson (2000000 : Int))]) (Lean.Json.mkObj []) 0)).charges.map (·.due) == [40000, 100000]
/- LF 2026 art. C 37 (1): contribution des licences of an IGS taxpayer = 1 x IGS (class 1) or 2 x IGS (class 2);
   (2): 50 % abatement for CGA / AMC members. Turnover 10 000 000 (C 40 (1): IGS 500 000), class 2: 2 x 500 000 =
   1 000 000; CGA member: 1 000 000 - 50 % = 500 000. -/
-- provenance: statute (LF 2026 art. C 37 (1) and (2) abattement de 50 %, via anchor anchor_CmGlobal_Y2026_Req66Book3C37C38_cgaAbatementBps; art. C 40 (1) tariff, via anchor anchor_CmGlobal_Y2026_Req66Book3C37C38_igsTariffClass)
#guard (evalParsed (parseInput (Lean.Json.mkObj [("revenue", Lean.toJson (10000000 : Int)), ("licenceClass", Lean.toJson "2")]) (Lean.Json.mkObj []) 0)).charges.map (·.due) == [1000000]
#guard (evalParsed (parseInput (Lean.Json.mkObj [("revenue", Lean.toJson (10000000 : Int)), ("licenceClass", Lean.toJson "2"), ("cgaMember", Lean.toJson true)]) (Lean.Json.mkObj []) 0)).charges.map (·.due) == [500000]
/- Art. C 44 (1): the 10 000 000 accounting threshold; the model reports, for a CGA member below it, that the licence
   abatement of C 37 (2) has no such floor: reported at 9 999 999, not at 10 000 000. -/
-- provenance: statute (CGI 2026 art. C 44 (1) 10 000 000 F CFA, via anchor anchor_CmGlobal_Y2026_Req66Book3C37C38_smtThreshold)
#guard ((evalParsed (parseInput (Lean.Json.mkObj [("revenue", Lean.toJson (9999999 : Int)), ("licenceClass", Lean.toJson "1"), ("cgaMember", Lean.toJson true)]) (Lean.Json.mkObj []) 0)).notes.any (·.startsWith "6000 Book III art. C 40(4)")) == true
#guard ((evalParsed (parseInput (Lean.Json.mkObj [("revenue", Lean.toJson (10000000 : Int)), ("licenceClass", Lean.toJson "1"), ("cgaMember", Lean.toJson true)]) (Lean.Json.mkObj []) 0)).notes.any (·.startsWith "6000 Book III art. C 40(4)")) == false
end B6Req66
-- B6 statute tests: end
