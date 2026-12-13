import CmGlobal.Model
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Cameroon 2026: Monthly CIT instalment (`acompte mensuel d'impôt sur les sociétés`) and regulated-margin regimes (CGI arts. 21(1)–(4), 21 bis, 23, 23 bis, C 82, C 83)

Model fix mfx43 for tax year 2026 only (wired into `CmGlobal.Y2026.plan`).

## Official source
* *Code Général des Impôts — Édition 2026* (Direction Générale des Impôts, République du Cameroun,
  French text, updated to 1 January 2026, incorporating Loi de Finances 2026).
  - Official URL: `https://www.impots.cm/sites/default/files/documents/CODE%20GENERAL%20DES%20IMPOTS%202026%20SITE%20DGI%20VERSION%20FRANCAISE.pdf`
  - Held copy: `exchange/law/CM/CM_CGI_2026.pdf`
  - SHA-256: `374c1d95ba2843dc0d8288cda11b681aed0ebee00bb1730aa9a7d345026025c5`
  - Index date: 2026-11-27.
* Tax year in force: 2026 (percentage rates; no annual indexation; thresholds in XAF unchanged in 2026 edition).
* Government levels: Central (DGI national IS instalment, `level := .central`) and local nationwide uniform
  10 % Communal Additional Centimes (CAC, Livre II arts. C 82 & C 83(1), `level := .local`).

## Verbatim statutory provisions (CGI 2026, pp. 28–31, 49, 381)
* **Art. 21(1)(a)** (régime du réel, general):
  « un acompte représentant 2 % du chiffre d’affaires réalisé au cours de chaque mois est payé au plus tard le 15
  du mois suivant. Cet acompte est majoré de 10% au titre des centimes additionnels communaux. »
  -> 2 % (`200` bps) principal + 10 % CAC (`0.2 %`) = 2.2 % of monthly turnover.
* **Art. 21(1)(b)** (production — secteurs à marge administrée):
  « Pour les entreprises de production relevant des secteurs à marge administrée un acompte représentant 2% du
  chiffre d’affaires réalisé après abattement de 50%. Cet acompte est majoré de 10% au titre des centimes
  additionnels communaux. Il s’agit des entreprises des secteurs ci-après: - secteur de la minoterie ;
  - secteur pharmaceutique ; - secteur des engrais. »
  -> 50 % abatement, 2 % principal (= 1 % gross turnover) + 10 % CAC (= 0.1 %) = 1.1 % of gross turnover.
* **Art. 21(1)(c)** (distribution — produits à marge administrée):
  « Pour les entreprises de distribution des produits à marge administrée un acompte représentant 14 % de la
  marge brute est payé au plus tard le 15 du mois suivant. Cet acompte est majoré de 10 % au titre des centimes
  additionnels communaux. Il s’agit des entreprises de distribution des : - produits pétroliers et gaz domestique;
  - produits de la minoterie ; - produits pharmaceutiques; - produits de la presse ; - engrais. »
  -> 14 % (`1400` bps) principal + 10 % CAC (`1.4 %`) = 15.4 % of gross margin (including gratuities and
  commissions per art. 23).
* **Art. 21(1)(c)** (ordinary-regime election for regulated-margin sectors):
  « Les contribuables relevant des secteurs à marge administrée peuvent toutefois opter pour le régime de droit
  commun lorsque celui-ci leur est plus favorable. Ils doivent à cet effet en informer leur Centre des Impôts de
  rattachement par simple lettre au plus tard le 31 janvier. Dans ce cas, l’acompte est calculé au taux de 2,2 %
  appliqué au chiffre d’affaires. L’option est irrévocable jusqu’à la fin de l’exercice. L’administration fiscale
  procède en tant que de besoin aux contrôles et vérifications de l’effectivité des marges pratiquées. »
  - Break-even gross-margin ratio: `15.4 % * M = 2.2 % * CA` <=> `M / CA = 1 / 7` (approx. 14.2857 %).
  - Statutory drafting points parameterised explicitly:
    1. Rate reading (`optionRateReading`): `"cac_inclusive"` (default: 2 % principal + 0.2 % CAC = 2.2 %,
       harmonised with art. 21(1)(a)) vs `"literal_plus_cac"` (2.2 % principal + 0.22 % CAC = 2.42 % under
       art. C 83(1)).
    2. Ex-ante irrevocability vs favourable-outcome condition (`enforceFavorableCondition`): `false` (default:
       timely 31 January election applies irrevocably, with note if ex-post less favourable) vs `true` (election
       applied only where `optionTotal < marginTotal`).
* **Art. 21(1)(d)** (Impôt Général Synthétique, IGS — art. 93 quater annual turnover < 50 000 000 F CFA,
  or < 30 000 000 F CFA for liberal professions):
  2 % + 10 % CAC (2.2 %) of monthly turnover, or 14 % + 10 % CAC (15.4 %) of gross margin for distribution
  of art. 21(1)(c) products.
* **Art. 21(1)(e)** (unregistered enterprises — ne relevant pas du fichier d’un centre des impôts):
  10 % (`1000` bps) of monthly turnover; 20 % (`2000` bps) for forestry enterprises without valid exploitation
  authorisation. No CAC stated.
* **Art. 21(1)(f) & art. 23 bis** (non-resident digital sector):
  3 % (`300` bps) of gross revenues generated in Cameroon, declared and paid monthly by the 15th. No CAC stated.
* **Art. 21(2)** (public procurement withholding on invoices < 5 000 000 F CFA):
  5 % (`500` bps) + 10 % CAC (`0.5 %`) = 5.5 %, withheld at source regardless of taxpayer regime. Invoices
  >= 5 000 000 F CFA fall back to the regular art. 21(1) instalment rate.
* **Art. 21(3)–(4)** (précompte credit & excess carry-forward / cessation refund):
  Précompte paid on purchases and prior excess credits are credited against the monthly instalment due; any
  unabsorbed excess carries forward to subsequent months or is refundable on cessation of activity.
* **Art. 21 bis (nouveau)** (telecommunications and related digital services):
  Monthly instalment paid on cash receipts (`encaissements effectivement réalisés`) at 2 % + 10 % CAC (2.2 %).
* **Livre II, arts. C 82 & C 83(1), (3)** (p. 381):
  10 % communal additional centimes on the principal of IS; CAC follow the treatment of their base.

## Conditions matrix
| Condition | Status |
|---|---|
| Entity is a company (`g.entity == .company`) with explicit instalment input | Modelled |
| Tax regime (`real`, `igs`, `unregistered`, `non_resident_digital`) | Input flag (default `real`) |
| Activity (`general`, `production`, `distribution`) | Input flag (default `general`) |
| Exhaustive production sectors art. 21(1)(b): `milling`, `pharmaceuticals`, `fertilizers` | Modelled (non-qualifying -> 2.2 % + note) |
| Exhaustive distribution categories art. 21(1)(c): `petroleum_and_domestic_gas`, `milling`, `pharmaceuticals`, `press`, `fertilizers` | Modelled (non-qualifying -> 2.2 % + note) |
| Art. 23 gratuities & commissions added to distributor gross margin | Input fields (`monthlyGratuities`, `monthlyCommissions`) |
| Art. 21(1)(c) election for ordinary regime (`electOrdinaryRegime` / `ordinaryRegimeOption`) | Input flag (default `false`) |
| Art. 21(1)(c) 31 January notification (`electedByJan31` / `notifiedByJan31`) | Input flag (default `true`; `false` invalidates option) |
| Art. 21(1)(c) favourable-outcome test (`enforceFavorableCondition`) | Input flag (default `false`; `true` gates on `optionTotal < marginTotal`) |
| Art. 21(1)(c) 2.2 % rate reading (`optionRateReading`: `cac_inclusive` vs `literal_plus_cac`) | Input flag (default `cac_inclusive`) |
| Art. 21(1)(e) forestry without valid exploitation authorisation (`forestryNoAuthorization`) | Input flag (default `false`) |
| Art. 21 bis telecom cash-receipts basis (`telecomCashBasis`, `monthlyCashReceipts`, `sector = "telecom"`) | Input fields |
| Art. 21(2) public procurement invoice < 5 000 000 F CFA (`publicProcurementInvoiceAmount`) | Input field (5 % + 10 % CAC withheld) |
| Art. 21(3)–(4) précompte & prior excess credits (`precompteCredit`, `priorExcessCredit`, `cessationOfActivity`) | Input fields |
| Reconciliation of monthly instalments against annual IS liability / minimum (arts. 21(3), 22(2), 23) | Not modelled in this family (annual IS family computes annual liability separately) |
| Administrative audit/verification of actual margins (`contrôles et vérifications de l'effectivité des marges`) | Not modelled |

## New input keys
Nested object `cmCitInstalment` or `citInstalment` on `company` or top-level JSON (or direct keys on `company`):
- `monthlyTurnover` / `monthlyRevenue` (Int, XAF): single-month turnover (multiplied by `months`)
- `annualTurnover` / `annualRevenue` (Int, XAF): annual turnover fallback scaled by `months / 12` (falls back to `company.turnover` / `company.revenue` when nested object is provided)
- `monthlyGrossMargin` (Int, XAF): single-month gross margin (multiplied by `months`)
- `monthlyGratuities` / `monthlyCommissions` (Int, XAF): art. 23 additions to monthly gross margin (multiplied by `months`)
- `annualGrossMargin` / `grossMargin` (Int, XAF): annual gross margin fallback scaled by `months / 12`
- `monthlyCashReceipts` (Int, XAF): art. 21 bis telecom cash receipts (multiplied by `months`)
- `months` / `citInstalmentMonths` (Int, default `1`): number of instalment months computed (`1` for one month, `12` for full-year aggregate)
- `regime` / `citInstalmentRegime` (String): `"real"` (default), `"igs"`, `"unregistered"`, `"non_resident_digital"`
- `activity` (String): `"general"` (default), `"production"`, `"distribution"`
- `sector` / `administeredMarginSector` / `regulatedMarginSector` (String): statutory sector key (`"milling"`, `"pharmaceuticals"`, `"fertilizers"`, `"petroleum_and_domestic_gas"`, `"press"`, `"telecom"`, or French equivalents)
- `electOrdinaryRegime` / `ordinaryRegimeOption` (Bool, default `false`): art. 21(1)(c) election for ordinary 2.2 % turnover regime
- `electedByJan31` / `notifiedByJan31` (Bool, default `true`): simple-letter notice to tax centre by 31 January
- `enforceFavorableCondition` (Bool, default `false`): if `true`, apply election only when ordinary total < margin total
- `optionRateReading` (String, default `"cac_inclusive"`): `"cac_inclusive"` (2 % + 0.2 % CAC = 2.2 %) or `"literal_plus_cac"` (2.2 % + 0.22 % CAC = 2.42 %)
- `forestryNoAuthorization` (Bool, default `false`): art. 21(1)(e) 20 % rate for unregistered forestry without authorisation
- `telecomCashBasis` (Bool, default `false`): art. 21 bis cash-receipts basis
- `nonResidentDigitalRevenue` (Int, XAF): art. 21(1)(f) / art. 23 bis monthly Cameroon gross digital revenue (multiplied by `months`)
- `publicProcurementInvoiceAmount` (Int, XAF): art. 21(2) public procurement invoice amount (< 5 000 000 F CFA -> 5 % + 10 % CAC withheld)
- `precompteCredit` (Int, XAF): art. 21(3) précompte on purchases credited against instalment principal
- `priorExcessCredit` (Int, XAF): art. 21(4) prior-month excess instalment carry-forward credited against principal
- `cessationOfActivity` (Bool, default `false`): art. 21(4) cessation refund flag for unabsorbed excess
- `liberalProfession` (Bool, default `false`): art. 93 quater IGS threshold check (30 M vs 50 M F CFA)
-/

namespace CmGlobal.Y2026.Req43CitInstalment
open TaxKernel TaxKernel.Global

/-- Art. 21(1)(a), (b), (d), art. 21 bis: 2 % principal rate (200 bps). -/
def generalRateBps : Int := 200

/-- Art. 21(1)(b): 50 % turnover abatement for regulated-margin production (5000 bps). -/
def productionAbatementBps : Int := 5000

/-- Art. 21(1)(c), (d): 14 % principal rate on gross margin for regulated-margin distribution (1400 bps). -/
def distributionMarginRateBps : Int := 1400

/-- Art. 21(1)(c) literal reading: 2.2 % principal rate (220 bps) before separate 10 % CAC. -/
def literalOptionRateBps : Int := 220

/-- Art. 21(1)(e): 10 % rate for unregistered enterprises (1000 bps). -/
def unregisteredRateBps : Int := 1000

/-- Art. 21(1)(e): 20 % rate for unregistered forestry enterprises without valid exploitation authorisation (2000 bps). -/
def unregisteredForestryRateBps : Int := 2000

/-- Art. 21(1)(f) & art. 23 bis: 3 % rate on Cameroon gross revenues of non-resident digital enterprises (300 bps). -/
def nonResidentDigitalRateBps : Int := 300

/-- Art. 21(2): 5 % withholding rate on public procurement invoices strictly below 5 000 000 F CFA (500 bps). -/
def publicProcurementRateBps : Int := 500

/-- Art. 21(2): invoice ceiling below which the 5 % public procurement withholding rate applies (5 000 000 F CFA). -/
def publicProcurementThreshold : Int := 5000000

/-- Livre II arts. C 82 & C 83(1): 10 % communal additional centimes (CAC) on IS principal (1000 bps). -/
def cacRateBps : Int := 1000

/-- Art. 93 quater (1): annual turnover ceiling for IGS regime (50 000 000 F CFA; 30 000 000 F CFA for liberal professions). -/
def igsThresholdGeneral : Int := 50000000
def igsThresholdLiberal : Int := 30000000

def instalmentTaxName : String :=
  "Acompte mensuel d'impôt sur les sociétés (CGI art. 21)"

def instalmentCacName : String :=
  "Centimes additionnels communaux (Acompte mensuel IS)"

def procurementTaxName : String :=
  "Acompte IS retenu à la source — commande publique (CGI art. 21(2))"

def procurementCacName : String :=
  "Centimes additionnels communaux (Acompte IS commande publique)"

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

/-- Direct company keys that explicitly opt a row into monthly CIT instalment calculation. -/
def directTriggerKeys : List String :=
  [ "monthlyTurnover", "monthlyRevenue", "monthlyGrossMargin", "monthlyCashReceipts",
    "citInstalmentRegime", "citInstalmentMonths", "administeredMarginSector",
    "regulatedMarginSector", "publicProcurementInvoiceAmount", "nonResidentDigitalRevenue" ]

def hasDirectTrigger (co : Lean.Json) : Bool :=
  directTriggerKeys.any (hasKey co)

/-- Locate the instalment JSON payload, returning `none` for rows without explicit instalment inputs. -/
def instalmentObj (g : CanonGlobal) : Option Lean.Json :=
  if g.entity != .company then none
  else
    let co := companyJson g
    objVal? co "cmCitInstalment"
      <|> objVal? co "citInstalment"
      <|> objVal? g.raw "cmCitInstalment"
      <|> objVal? g.raw "citInstalment"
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

/-- L057 (reviewer D5 2026-12-12): the statutory sector of art. 21 (`sector` / `administeredMarginSector` /
`regulatedMarginSector`, any case, English or French key words); was a String tested by the three predicates below.
`none` is no sector given; `other` a sector outside the art. 21(1)(b)-(c) lists (general rate, reported). -/
inductive CmSector where
  | milling | pharmaceuticals | fertilizers | petroleumGas | press | telecom | none | other (text : String)
  deriving Repr, BEq, Inhabited
def CmSector.ofString (s : String) : CmSector :=
  match s.toLower with
  | "milling" | "minoterie" => .milling
  | "pharmaceuticals" | "pharma" | "pharmaceutique" => .pharmaceuticals
  | "fertilizers" | "fertilisers" | "engrais" => .fertilizers
  | "petroleum_and_domestic_gas" | "petroleum" | "domestic_gas" | "produits_petroliers" | "gaz_domestique" => .petroleumGas
  | "press" | "presse" => .press
  | "telecom" | "telecommunications" | "télécommunications" => .telecom
  | "" => .none
  | _ => .other s

/-- Exhaustive art. 21(1)(b) production sectors eligible for the 50 % turnover abatement (1.1 % effective). -/
def CmSector.production : CmSector → Bool
  | .milling | .pharmaceuticals | .fertilizers => true
  | _ => false

/-- Exhaustive art. 21(1)(c) distribution product categories eligible for the 14 % gross-margin instalment (15.4 % effective). -/
def CmSector.distribution : CmSector → Bool
  | .petroleumGas | .milling | .pharmaceuticals | .press | .fertilizers => true
  | _ => false

def isProductionRegulatedSector (s : String) : Bool := (CmSector.ofString s).production
def isDistributionRegulatedSector (s : String) : Bool := (CmSector.ofString s).distribution
def isTelecomSector (s : String) : Bool := CmSector.ofString s == CmSector.telecom

-- provenance: regression (the typed reading accepts the same key words as the String predicates it replaces)
#guard ["milling", "Minoterie", "pharma", "ENGRAIS", "petroleum", "gaz_domestique", "presse", "telecom", "cement", ""].map
  (fun s => ((CmSector.ofString s).production, (CmSector.ofString s).distribution, isTelecomSector s)) ==
  [(true, true, false), (true, true, false), (true, true, false), (true, true, false), (false, true, false),
   (false, true, false), (false, true, false), (false, false, true), (false, false, false), (false, false, false)]


def rateOf (bps : Int) (base : Int) : Int :=
  divR .down (bps * pos base) BP

def cacOf (principal : Int) : Int :=
  divR .down (cacRateBps * pos principal) BP

def scaleAnnual (annual : Int) (months : Int) : Int :=
  if months == 12 then pos annual
  else divR .down (pos annual * pos months) 12

/-- The instalment regime (CGI 2026 art. 21(1)): `real` (default), `igs` (art. 93 quater), `unregistered` (art. 21(1)(e)),
`non_resident_digital` (art. 21(1)(f)). L057 (reviewer D4 2026-12-12): was a String matched on literals; a value outside the
list is `other`, computed as the real regime (as before). -/
inductive CitRegime where
  | real | igs | unregistered | nonResidentDigital | other (text : String)
  deriving Repr, BEq, Inhabited

def CitRegime.ofString : String → CitRegime
  | "real" => .real | "igs" => .igs | "unregistered" => .unregistered | "non_resident_digital" => .nonResidentDigital
  | s => .other s

/-- The activity for art. 21(1)(b)-(d): `general` (default), `production`, `distribution`. L057 (reviewer D4 2026-12-12): was
a String; a value outside the list is `other`, computed as general (as before). -/
inductive CitActivity where
  | general | production | distribution | other (text : String)
  deriving Repr, BEq, Inhabited

def CitActivity.ofString : String → CitActivity
  | "general" => .general | "production" => .production | "distribution" => .distribution | s => .other s

structure ParsedInput where
  months : Int
  regime : CitRegime
  activity : CitActivity
  sector : CmSector
  /-- the sector as given (printed in the notes and citations only) -/
  sectorText : String
  turnoverBase : Int
  marginBase : Int
  cashReceiptsBase : Int
  hasCashReceipts : Bool
  nonResidentDigitalBase : Int
  procurementInvoice : Int
  electOrdinary : Bool
  electedByJan31 : Bool
  enforceFavorable : Bool
  literalPlusCac : Bool
  forestryNoAuth : Bool
  telecomCashBasis : Bool
  totalCredit : Int
  cessation : Bool
  annualTurnoverRef : Int
  liberalProfession : Bool
  hasExplicitMainKey : Bool
  deriving Repr

def parseInput (j : Lean.Json) (co : Lean.Json) (fallbackTurnover : Int) : ParsedInput :=
  let monthsRaw :=
    match firstInt? j ["months", "citInstalmentMonths"] with
    | some m => if m <= 0 then 1 else m
    | none => 1
  let rawRegime := (firstStr j ["regime", "citInstalmentRegime"] "").toLower
  let regime := CitRegime.ofString <|
    if rawRegime != "" then rawRegime
    else if TaxKernel.K.«nonResidentDigitalRevenue».hasEntry j then "non_resident_digital"
    else "real"
  let sector := firstStr j ["sector", "administeredMarginSector", "regulatedMarginSector"] ""
  let rawActivity := (firstStr j ["activity", "citInstalmentActivity"] "").toLower
  let activity := CitActivity.ofString <|
    if rawActivity != "" then rawActivity
    else if isDistributionRegulatedSector sector && TaxKernel.K.«monthlyGrossMargin».hasEntry j then "distribution"
    else if isDistributionRegulatedSector sector && (TaxKernel.K.«annualGrossMargin».hasEntry j || TaxKernel.K.«grossMargin».hasEntry j || TaxKernel.K.«grossMargin».hasEntry co) then "distribution"
    else "general"
  let annualTurnoverFromObj :=
    match firstInt? j ["annualTurnover", "annualRevenue"] with
    | some v => v
    | none =>
      match firstInt? co ["turnover", "revenue"] with
      | some v => v
      | none => pos fallbackTurnover
  let turnoverBase :=
    match firstInt? j ["monthlyTurnover", "monthlyRevenue"] with
    | some m => m * monthsRaw
    | none => scaleAnnual annualTurnoverFromObj monthsRaw
  let gratuities :=
    match firstInt? j ["monthlyGratuities"] with
    | some v => v * monthsRaw
    | none =>
      match firstInt? j ["annualGratuities", "gratuities"] with
      | some v => scaleAnnual v monthsRaw
      | none => 0
  let commissions :=
    match firstInt? j ["monthlyCommissions"] with
    | some v => v * monthsRaw
    | none =>
      match firstInt? j ["annualCommissions", "commissions"] with
      | some v => scaleAnnual v monthsRaw
      | none => 0
  let marginCore :=
    match firstInt? j ["monthlyGrossMargin"] with
    | some m => m * monthsRaw
    | none =>
      match firstInt? j ["annualGrossMargin", "grossMargin"] with
      | some v => scaleAnnual v monthsRaw
      | none =>
        match firstInt? co ["grossMargin"] with
        | some v => scaleAnnual v monthsRaw
        | none => 0
  let marginBase := marginCore + gratuities + commissions
  let (cashReceiptsBase, hasCashReceipts) :=
    match firstInt? j ["monthlyCashReceipts"] with
    | some m => (m * monthsRaw, true)
    | none =>
      match firstInt? j ["annualCashReceipts", "cashReceipts"] with
      | some v => (scaleAnnual v monthsRaw, true)
      | none => (0, false)
  let nonResidentDigitalBase :=
    match firstInt? j ["nonResidentDigitalRevenue"] with
    | some m => m * monthsRaw
    | none => turnoverBase
  let procurementInvoice := pos (TaxKernel.K.«publicProcurementInvoiceAmount».int j 0)
  let electOrdinary := firstBool j ["electOrdinaryRegime", "ordinaryRegimeOption"] false
  let electedByJan31 := firstBool j ["electedByJan31", "notifiedByJan31"] true
  let enforceFavorable := TaxKernel.K.«enforceFavorableCondition».bool j false
  let literalPlusCac := (TaxKernel.K.«optionRateReading».str j "cac_inclusive").toLower == "literal_plus_cac"
  let forestryNoAuth := TaxKernel.K.«forestryNoAuthorization».bool j false
  let telecomCashBasis := TaxKernel.K.«telecomCashBasis».bool j false || isTelecomSector sector || hasCashReceipts
  let totalCredit := pos (TaxKernel.K.«precompteCredit».int j 0) + pos (TaxKernel.K.«priorExcessCredit».int j 0)
  let cessation := TaxKernel.K.«cessationOfActivity».bool j false
  let hasMonthlyTurnover := TaxKernel.K.«monthlyTurnover».hasEntry j || TaxKernel.K.«monthlyRevenue».hasEntry j
  let annualTurnoverRef :=
    if hasMonthlyTurnover && monthsRaw > 0 then divR .down (turnoverBase * 12) monthsRaw
    else if annualTurnoverFromObj > 0 then annualTurnoverFromObj
    else if monthsRaw > 0 then divR .down (turnoverBase * 12) monthsRaw
    else 0
  let liberalProfession := TaxKernel.K.«liberalProfession».bool j false
  let mainKeys : List String :=
    [ "monthlyTurnover", "monthlyRevenue", "annualTurnover", "annualRevenue",
      "monthlyGrossMargin", "annualGrossMargin", "grossMargin",
      "monthlyCashReceipts", "annualCashReceipts", "cashReceipts",
      "nonResidentDigitalRevenue", "months", "citInstalmentMonths",
      "regime", "citInstalmentRegime", "activity", "citInstalmentActivity",
      "sector", "administeredMarginSector", "regulatedMarginSector",
      "electOrdinaryRegime", "ordinaryRegimeOption", "telecomCashBasis" ]
  let hasExplicitMainKey := mainKeys.any (hasKey j)
  { months := monthsRaw, regime, activity, sector := CmSector.ofString sector, sectorText := sector, turnoverBase, marginBase,
    cashReceiptsBase, hasCashReceipts, nonResidentDigitalBase, procurementInvoice,
    electOrdinary, electedByJan31, enforceFavorable, literalPlusCac,
    forestryNoAuth, telecomCashBasis, totalCredit, cessation,
    annualTurnoverRef, liberalProfession, hasExplicitMainKey }

structure EvalResult where
  charges : List Charge
  notes : List String

def periodEvent (months : Int) : String :=
  if months == 1 then "month" else s!"{months} months"

def emitWithCac (ev : String) (base : Int) (relief : Int → Int) (rateBps : Int) (credit : Int)
    (statute : String) (cacStatute : String) : List Charge × Int :=
  let relieved := relief base
  let principal := rateOf rateBps relieved
  let principalCharge :=
    charge Oecd.cit instalmentTaxName base relief (rateOf rateBps)
      (credit := credit) (refundable := false) (event := ev) (level := .central) (bearer := .entity)
      (statute := statute)
  let cacCharge :=
    charge Oecd.cit instalmentCacName principal id cacOf
      (credit := 0) (refundable := false) (event := ev) (level := .local) (bearer := .entity)
      (statute := cacStatute)
  let excess := pos (credit - principal)
  ([principalCharge, cacCharge], excess)

def emitNoCac (ev : String) (base : Int) (rateBps : Int) (credit : Int)
    (statute : String) : List Charge × Int :=
  let principal := rateOf rateBps base
  let principalCharge :=
    charge Oecd.cit instalmentTaxName base id (rateOf rateBps)
      (credit := credit) (refundable := false) (event := ev) (level := .central) (bearer := .entity)
      (statute := statute)
  let excess := pos (credit - principal)
  ([principalCharge], excess)

def evalDistribution (p : ParsedInput) (ev : String) (regimeTag : String) : List Charge × Int × List String :=
  let marginPrincipal := rateOf distributionMarginRateBps p.marginBase
  let marginCac := cacOf marginPrincipal
  let marginTotal := marginPrincipal + marginCac
  let optBps := if p.literalPlusCac then literalOptionRateBps else generalRateBps
  let optPrincipal := rateOf optBps p.turnoverBase
  let optCac := cacOf optPrincipal
  let optTotal := optPrincipal + optCac
  let emitMargin (extraNotes : List String) : List Charge × Int × List String :=
    let (cs, ex) := emitWithCac ev p.marginBase id distributionMarginRateBps p.totalCredit
      s!"CGI 2026 art. 21(1)({regimeTag}), art. 23: acompte mensuel IS pour entreprises de distribution des produits à marge administrée ({p.sectorText}) : 14 % de la marge brute (gratifications et commissions incluses)"
      "CGI 2026 art. 21(1)(c), Livre II arts. C 82 & C 83(1): centimes additionnels communaux de 10 % sur le principal de l'acompte IS (taux effectif 15,4 % de la marge brute)"
    (cs, ex, extraNotes)
  let emitOption (extraNotes : List String) : List Charge × Int × List String :=
    let (statute, cacStatute) :=
      if p.literalPlusCac then
        ("CGI 2026 art. 21(1)(c): option pour le régime de droit commun notifiée au plus tard le 31 janvier (lecture littérale 2,2 % du chiffre d'affaires en principal)",
         "CGI 2026 Livre II arts. C 82 & C 83(1): centimes additionnels communaux de 10 % sur le principal de 2,2 % (taux effectif 2,42 % du chiffre d'affaires)")
      else
        ("CGI 2026 art. 21(1)(c) & art. 21(1)(a): option pour le régime de droit commun notifiée au plus tard le 31 janvier — 2 % du chiffre d'affaires en principal (taux 2,2 % CAC inclus)",
         "CGI 2026 art. 21(1)(a), (c), Livre II arts. C 82 & C 83(1): centimes additionnels communaux de 10 % (0,2 % du chiffre d'affaires, soit 2,2 % au total)")
    let (cs, ex) := emitWithCac ev p.turnoverBase id optBps p.totalCredit statute cacStatute
    (cs, ex, extraNotes)
  if !p.electOrdinary then
    let notes :=
      if p.marginBase <= 0 && p.turnoverBase > 0 then
        ["1200 acompte mensuel IS (CGI 2026 art. 21(1)(c)): distribution à marge administrée sans marge brute déclarée (marge retenue = 0)"]
      else []
    emitMargin notes
  else if !p.electedByJan31 then
    emitMargin
      ["1200 acompte mensuel IS (CGI 2026 art. 21(1)(c)): option pour le régime de droit commun irrecevable hors délai (simple lettre exigée au plus tard le 31 janvier); taux de 14 % + 10 % CAC sur la marge brute maintenu"]
  else if p.enforceFavorable && !(optTotal < marginTotal) then
    emitMargin
      [s!"1200 acompte mensuel IS (CGI 2026 art. 21(1)(c)): option pour le régime de droit commun non retenue (enforceFavorableCondition=true : {optTotal} F CFA n'est pas inférieur à {marginTotal} F CFA sur la marge brute)"]
  else
    let favNote :=
      if optTotal > marginTotal then
        [s!"1200 acompte mensuel IS (CGI 2026 art. 21(1)(c)): option irrévocable jusqu'à la fin de l'exercice appliquée alors que le régime de droit commun ({optTotal} F CFA) excède l'acompte sur la marge brute ({marginTotal} F CFA)"]
      else []
    let rateNote :=
      if p.literalPlusCac then
        ["1200 acompte mensuel IS (CGI 2026 art. 21(1)(c) & art. C 83(1)): lecture littérale retenue (optionRateReading=literal_plus_cac : 2,2 % principal + 10 % CAC = 2,42 % du chiffre d'affaires)"]
      else []
    emitOption (favNote ++ rateNote)

def evalProcurement (p : ParsedInput) : List Charge :=
  if p.procurementInvoice <= 0 then []
  else if p.procurementInvoice < publicProcurementThreshold then
    let principal := rateOf publicProcurementRateBps p.procurementInvoice
    [ charge Oecd.cit procurementTaxName p.procurementInvoice id (rateOf publicProcurementRateBps)
        (event := "public_procurement") (level := .central) (bearer := .withheld)
        (statute := "CGI 2026 art. 21(2): acompte retenu à la source au taux de 5 % pour les factures de la commande publique de montant inférieur à 5 000 000 F CFA, quel que soit le régime d'imposition"),
      charge Oecd.cit procurementCacName principal id cacOf
        (event := "public_procurement") (level := .local) (bearer := .withheld)
        (statute := "CGI 2026 art. 21(2), Livre II arts. C 82 & C 83(1): centimes additionnels communaux de 10 % sur la retenue commande publique (taux effectif 5,5 %)") ]
  else
    let principal := rateOf generalRateBps p.procurementInvoice
    [ charge Oecd.cit procurementTaxName p.procurementInvoice id (rateOf generalRateBps)
        (event := "public_procurement") (level := .central) (bearer := .withheld)
        (statute := "CGI 2026 art. 21(2) & art. 21(1)(a): facture de la commande publique >= 5 000 000 F CFA soumise au taux ordinaire de 2 %"),
      charge Oecd.cit procurementCacName principal id cacOf
        (event := "public_procurement") (level := .local) (bearer := .withheld)
        (statute := "CGI 2026 art. 21(1)(a), Livre II arts. C 82 & C 83(1): centimes additionnels communaux de 10 % (taux effectif 2,2 %)") ]

def evalParsed (p : ParsedInput) : EvalResult :=
  let ev := periodEvent p.months
  let hasMainBase :=
    p.turnoverBase > 0 || p.marginBase > 0 || p.cashReceiptsBase > 0 || p.nonResidentDigitalBase > 0
  let (mainCharges, excessCredit, mainNotes) : List Charge × Int × List String :=
    if p.procurementInvoice > 0 && (!hasMainBase || !p.hasExplicitMainKey) then
      ([], 0, [])
    else
      match p.regime with
      | .nonResidentDigital =>
          let (cs, ex) := emitNoCac ev p.nonResidentDigitalBase nonResidentDigitalRateBps p.totalCredit
            "CGI 2026 art. 21(1)(f) & art. 23 bis: acompte mensuel de 3 % des revenus bruts générés au Cameroun par les entreprises non résidentes du secteur numérique (sans CAC)"
          (cs, ex, [])
      | .unregistered =>
          if p.forestryNoAuth then
            let (cs, ex) := emitNoCac ev p.turnoverBase unregisteredForestryRateBps p.totalCredit
              "CGI 2026 art. 21(1)(e): acompte de 20 % du chiffre d'affaires mensuel pour les entreprises forestières non immatriculées ne justifiant pas d'une autorisation d'exploitation (sans CAC)"
            (cs, ex, [])
          else
            let (cs, ex) := emitNoCac ev p.turnoverBase unregisteredRateBps p.totalCredit
              "CGI 2026 art. 21(1)(e): acompte de 10 % du chiffre d'affaires mensuel pour les entreprises ne relevant pas du fichier d'un centre des impôts (sans CAC)"
            (cs, ex, [])
      | .igs =>
          let thresh := if p.liberalProfession then igsThresholdLiberal else igsThresholdGeneral
          let threshNote :=
            if p.annualTurnoverRef >= thresh then
              [s!"1200 acompte mensuel IS (CGI 2026 art. 93 quater): chiffre d'affaires annuel ({p.annualTurnoverRef} F CFA) égal ou supérieur au plafond IGS ({thresh} F CFA); régime du réel applicable en principe"]
            else []
          if p.activity == .distribution && p.sector.distribution then
            let (cs, ex, ns) := evalDistribution p ev "d"
            (cs, ex, threshNote ++ ns)
          else
            let sectorNote :=
              if p.activity == .distribution && p.sector != CmSector.none then
                [s!"1200 acompte mensuel IS (CGI 2026 art. 21(1)(c)-(d)): secteur '{p.sectorText}' hors liste limitative des produits à marge administrée; taux général de 2 % + 10 % CAC appliqué"]
              else []
            let (cs, ex) := emitWithCac ev p.turnoverBase id generalRateBps p.totalCredit
              "CGI 2026 art. 21(1)(d): acompte mensuel IGS de 2 % du chiffre d'affaires réalisé au cours du mois"
              "CGI 2026 art. 21(1)(d), Livre II arts. C 82 & C 83(1): centimes additionnels communaux de 10 % (taux effectif 2,2 %)"
            (cs, ex, threshNote ++ sectorNote)
      | _ =>
          -- Régime du réel (art. 21(1)(a)-(c) & art. 21 bis)
          if p.telecomCashBasis then
            let base := if p.hasCashReceipts then p.cashReceiptsBase else p.turnoverBase
            let cashNote :=
              if !p.hasCashReceipts then
                ["1200 acompte mensuel IS (CGI 2026 art. 21 bis): entreprise de télécommunications sans encaissements distincts (monthlyCashReceipts absent; chiffre d'affaires utilisé par défaut)"]
              else []
            let (cs, ex) := emitWithCac ev base id generalRateBps p.totalCredit
              "CGI 2026 art. 21 bis (nouveau): acompte mensuel IS des entreprises de télécommunications et services numériques assimilés : 2 % des encaissements effectivement réalisés"
              "CGI 2026 art. 21 bis, Livre II arts. C 82 & C 83(1): centimes additionnels communaux de 10 % (taux effectif 2,2 % des encaissements)"
            (cs, ex, cashNote)
          else if p.activity == .production then
            if p.sector.production then
              let optNote :=
                if p.electOrdinary then
                  ["1200 acompte mensuel IS (CGI 2026 art. 21(1)(b)-(c)): l'option pour le régime de droit commun (2,2 %) n'est pas plus favorable que le régime production à marge administrée (1,1 %); taux de 1,1 % maintenu"]
                else []
              let abated (b : Int) : Int := divR .down ((BP - productionAbatementBps) * pos b) BP
              let (cs, ex) := emitWithCac ev p.turnoverBase abated generalRateBps p.totalCredit
                s!"CGI 2026 art. 21(1)(b): acompte mensuel IS pour entreprises de production des secteurs à marge administrée ({p.sectorText}) : 2 % du chiffre d'affaires après abattement de 50 % (soit 1 % en principal)"
                "CGI 2026 art. 21(1)(b), Livre II arts. C 82 & C 83(1): centimes additionnels communaux de 10 % sur le principal (taux effectif 1,1 % du chiffre d'affaires brut)"
              (cs, ex, optNote)
            else
              let sectorNote :=
                [s!"1200 acompte mensuel IS (CGI 2026 art. 21(1)(b)): secteur de production '{p.sectorText}' hors liste limitative (minoterie, pharmaceutique, engrais); taux général de 2 % + 10 % CAC appliqué"]
              let (cs, ex) := emitWithCac ev p.turnoverBase id generalRateBps p.totalCredit
                "CGI 2026 art. 21(1)(a): acompte mensuel IS de 2 % du chiffre d'affaires réalisé au cours du mois"
                "CGI 2026 art. 21(1)(a), Livre II arts. C 82 & C 83(1): centimes additionnels communaux de 10 % (taux effectif 2,2 %)"
              (cs, ex, sectorNote)
          else if p.activity == .distribution then
            if p.sector.distribution then
              evalDistribution p ev "c"
            else
              let sectorNote :=
                [s!"1200 acompte mensuel IS (CGI 2026 art. 21(1)(c)): secteur de distribution '{p.sectorText}' hors liste limitative (produits pétroliers et gaz domestique, minoterie, pharmaceutique, presse, engrais); taux général de 2 % + 10 % CAC appliqué"]
              let (cs, ex) := emitWithCac ev p.turnoverBase id generalRateBps p.totalCredit
                "CGI 2026 art. 21(1)(a): acompte mensuel IS de 2 % du chiffre d'affaires réalisé au cours du mois"
                "CGI 2026 art. 21(1)(a), Livre II arts. C 82 & C 83(1): centimes additionnels communaux de 10 % (taux effectif 2,2 %)"
              (cs, ex, sectorNote)
          else
            let (cs, ex) := emitWithCac ev p.turnoverBase id generalRateBps p.totalCredit
              "CGI 2026 art. 21(1)(a): acompte mensuel IS de 2 % du chiffre d'affaires réalisé au cours du mois (régime du réel)"
              "CGI 2026 art. 21(1)(a), Livre II arts. C 82 & C 83(1): centimes additionnels communaux de 10 % (taux effectif 2,2 %)"
            (cs, ex, [])
  let procCharges := evalProcurement p
  let creditNotes :=
    if excessCredit > 0 then
      if p.cessation then
        [s!"1200 acompte mensuel IS (CGI 2026 art. 21(4)): excédent de précompte / crédit d'acompte de {excessCredit} F CFA remboursable en cas de cessation d'activité"]
      else
        [s!"1200 acompte mensuel IS (CGI 2026 art. 21(4)): excédent de précompte / crédit d'acompte de {excessCredit} F CFA reportable sur les acomptes des mois suivants"]
    else []
  let reconcilNote :=
    if !mainCharges.isEmpty then
      ["1200 acompte mensuel IS (CGI 2026 art. 21(3)): les acomptes mensuels constituent une avance imputable sur l'IS annuel liquidé au titre de l'exercice (non déduite automatiquement de la famille IS annuelle)"]
    else []
  { charges := mainCharges ++ procCharges, notes := mainNotes ++ creditNotes ++ reconcilNote }

def evalGlobal (g : CanonGlobal) : EvalResult :=
  match instalmentObj g with
  | none => { charges := [], notes := [] }
  | some j =>
      let co := companyJson g
      let p := parseInput j co g.company.turnover
      evalParsed p

def family : Family :=
  { name := "1200 acompte mensuel d'impôt sur les sociétés (CGI art. 21(1), 2026)",
    covers := [],
    run := fun _ g _ => (evalGlobal g).charges }

def unsupported (g : CanonGlobal) : List String :=
  (evalGlobal g).notes

-- ============================================================================
-- Compile-time unit checks on CGI 2026 arts. 21(1)-(4), 21 bis, 23, C 82, C 83
-- ============================================================================

private def runCase (pairs : List (String × Lean.Json)) (fallbackRev : Int := 0) : EvalResult :=
  let j := Lean.Json.mkObj pairs
  evalParsed (parseInput j (Lean.Json.mkObj []) fallbackRev)

-- 1. Art. 21(1)(a) General 2 % + 10 % CAC = 2.2 % (1 month on 50 000 000 F CFA -> 1 000 000 + 100 000 = 1 100 000)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCase [("monthlyTurnover", Lean.toJson (50000000 : Int))]).charges.map (·.due) == [1000000, 100000]

-- 2. Art. 21(1)(a) Full 12 months on 500 000 000 F CFA annual revenue -> 10 000 000 + 1 000 000 = 11 000 000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCase [("months", Lean.toJson (12 : Int))] 500000000).charges.map (·.due) == [10000000, 1000000]

-- 3. Art. 21(1)(b) Production regulated margin (milling, pharmaceuticals, fertilizers): 50 % abatement -> 1 % + 0.1 % = 1.1 %
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCase [
  ("monthlyTurnover", Lean.toJson (50000000 : Int)),
  ("activity", Lean.toJson "production"),
  ("sector", Lean.toJson "milling")
]).charges.map (·.due) == [500000, 50000]

-- Non-qualifying production sector falls back to 2.2 %
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCase [
  ("monthlyTurnover", Lean.toJson (50000000 : Int)),
  ("activity", Lean.toJson "production"),
  ("sector", Lean.toJson "cement")
]).charges.map (·.due) == [1000000, 100000]

-- 4. Art. 21(1)(c) Distribution regulated margin: 14 % + 10 % CAC = 15.4 % of gross margin
-- 10 % margin (50M margin on 500M turnover): 7 000 000 + 700 000 = 7 700 000 (< 11 000 000 ordinary)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCase [
  ("annualTurnover", Lean.toJson (500000000 : Int)),
  ("annualGrossMargin", Lean.toJson (50000000 : Int)),
  ("months", Lean.toJson (12 : Int)),
  ("activity", Lean.toJson "distribution"),
  ("sector", Lean.toJson "petroleum_and_domestic_gas")
]).charges.map (·.due) == [7000000, 700000]

-- Exact break-even (1/7 margin: 100M margin on 700M turnover): 15.4 % of 100M == 2.2 % of 700M == 15 400 000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCase [
  ("annualTurnover", Lean.toJson (700000000 : Int)),
  ("annualGrossMargin", Lean.toJson (100000000 : Int)),
  ("months", Lean.toJson (12 : Int)),
  ("activity", Lean.toJson "distribution"),
  ("sector", Lean.toJson "pharmaceuticals")
]).charges.map (·.due) == [14000000, 1400000]

-- 5. Art. 21(1)(c) Ordinary-regime election (20 % margin: 100M margin on 500M turnover):
-- Without election: 14 000 000 + 1 400 000 = 15 400 000
-- With Jan 31 election (cac_inclusive): 10 000 000 + 1 000 000 = 11 000 000
-- With Jan 31 election (literal_plus_cac): 11 000 000 + 1 100 000 = 12 100 000 (2.42 %)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCase [
  ("annualTurnover", Lean.toJson (500000000 : Int)),
  ("annualGrossMargin", Lean.toJson (100000000 : Int)),
  ("months", Lean.toJson (12 : Int)),
  ("activity", Lean.toJson "distribution"),
  ("sector", Lean.toJson "pharmaceuticals"),
  ("electOrdinaryRegime", Lean.toJson true),
  ("electedByJan31", Lean.toJson true)
]).charges.map (·.due) == [10000000, 1000000]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCase [
  ("annualTurnover", Lean.toJson (500000000 : Int)),
  ("annualGrossMargin", Lean.toJson (100000000 : Int)),
  ("months", Lean.toJson (12 : Int)),
  ("activity", Lean.toJson "distribution"),
  ("sector", Lean.toJson "pharmaceuticals"),
  ("electOrdinaryRegime", Lean.toJson true),
  ("electedByJan31", Lean.toJson true),
  ("optionRateReading", Lean.toJson "literal_plus_cac")
]).charges.map (·.due) == [11000000, 1100000]

-- Late election (after 31 Jan): invalidated, stays on 14 % + 10 % CAC = 15 400 000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCase [
  ("annualTurnover", Lean.toJson (500000000 : Int)),
  ("annualGrossMargin", Lean.toJson (100000000 : Int)),
  ("months", Lean.toJson (12 : Int)),
  ("activity", Lean.toJson "distribution"),
  ("sector", Lean.toJson "pharmaceuticals"),
  ("electOrdinaryRegime", Lean.toJson true),
  ("electedByJan31", Lean.toJson false)
]).charges.map (·.due) == [14000000, 1400000]

-- Election when ordinary is less favourable (10 % margin: 11M vs 7.7M):
-- Default (enforceFavorableCondition=false): irrevocable election applies -> 11M
-- enforceFavorableCondition=true: rejected -> stays on 7.7M
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCase [
  ("annualTurnover", Lean.toJson (500000000 : Int)),
  ("annualGrossMargin", Lean.toJson (50000000 : Int)),
  ("months", Lean.toJson (12 : Int)),
  ("activity", Lean.toJson "distribution"),
  ("sector", Lean.toJson "press"),
  ("electOrdinaryRegime", Lean.toJson true)
]).charges.map (·.due) == [10000000, 1000000]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCase [
  ("annualTurnover", Lean.toJson (500000000 : Int)),
  ("annualGrossMargin", Lean.toJson (50000000 : Int)),
  ("months", Lean.toJson (12 : Int)),
  ("activity", Lean.toJson "distribution"),
  ("sector", Lean.toJson "press"),
  ("electOrdinaryRegime", Lean.toJson true),
  ("enforceFavorableCondition", Lean.toJson true)
]).charges.map (·.due) == [7000000, 700000]

-- 6. Art. 21(1)(e) Unregistered: 10 % general, 20 % forestry without authorisation (no CAC)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCase [
  ("monthlyTurnover", Lean.toJson (10000000 : Int)),
  ("regime", Lean.toJson "unregistered")
]).charges.map (·.due) == [1000000]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCase [
  ("monthlyTurnover", Lean.toJson (10000000 : Int)),
  ("regime", Lean.toJson "unregistered"),
  ("forestryNoAuthorization", Lean.toJson true)
]).charges.map (·.due) == [2000000]

-- 7. Art. 21(1)(f) & art. 23 bis Non-resident digital: 3 % (no CAC)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCase [
  ("nonResidentDigitalRevenue", Lean.toJson (20000000 : Int)),
  ("regime", Lean.toJson "non_resident_digital")
]).charges.map (·.due) == [600000]

-- 8. Art. 21 bis Telecom cash-receipts basis: 2 % + 10 % CAC on monthlyCashReceipts (not billed turnover)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCase [
  ("monthlyTurnover", Lean.toJson (100000000 : Int)),
  ("monthlyCashReceipts", Lean.toJson (60000000 : Int)),
  ("sector", Lean.toJson "telecom")
]).charges.map (·.due) == [1200000, 120000]

-- 9. Art. 21(2) Public procurement withholding: < 5M -> 5 % + 0.5 % CAC; >= 5M -> 2 % + 0.2 % CAC
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCase [
  ("publicProcurementInvoiceAmount", Lean.toJson (4000000 : Int))
]).charges.map (·.due) == [200000, 20000]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCase [
  ("publicProcurementInvoiceAmount", Lean.toJson (5000000 : Int))
]).charges.map (·.due) == [100000, 10000]

-- 10. Art. 21(3)-(4) Précompte credit reducing principal due (excess noted for carry-forward)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCase [
  ("monthlyTurnover", Lean.toJson (50000000 : Int)),
  ("precompteCredit", Lean.toJson (400000 : Int))
]).charges.map (·.due) == [600000, 100000]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (runCase [
  ("monthlyTurnover", Lean.toJson (50000000 : Int)),
  ("precompteCredit", Lean.toJson (1500000 : Int))
]).charges.map (·.due) == [0, 100000]


-- B5 statute tests: begin (F CFA; expected values by arithmetic from the anchored rates and thresholds (Anchors.lean) and the quoted CGI 2026 articles; not the model's output)
-- provenance: statute (CGI 2026 art. 21 (2): acompte retenu à la source "au taux de 5 %" on public-procurement invoices "de montant inférieur à 5 000 000 F CFA", otherwise the art. 21 (1) (a) rate of 2 %; Livre II arts. C 82 and C 83 (1): centimes additionnels communaux 10 % of the principal, both rounded down to the franc, via anchors anchor_CmGlobal_Y2026_Req43CitInstalment_publicProcurementThreshold, anchor_CmGlobal_Y2026_Req43CitInstalment_publicProcurementRateBps, anchor_CmGlobal_Y2026_Req43CitInstalment_generalRateBps): invoices 1 000 000 / 4 999 999 / 5 000 001 / 20 000 000
#guard (runCase [("publicProcurementInvoiceAmount", Lean.toJson (1000000 : Int))]).charges.map (·.due) == [50000, 5000]
#guard (runCase [("publicProcurementInvoiceAmount", Lean.toJson (4999999 : Int))]).charges.map (·.due) == [249999, 24999]
#guard (runCase [("publicProcurementInvoiceAmount", Lean.toJson (5000001 : Int))]).charges.map (·.due) == [100000, 10000]
#guard (runCase [("publicProcurementInvoiceAmount", Lean.toJson (20000000 : Int))]).charges.map (·.due) == [400000, 40000]
-- provenance: statute (CGI 2026 art. 21 (1) (f) and art. 23 bis: acompte mensuel "de 3 %" of the gross revenue earned in Cameroon by non-resident digital enterprises, without CAC, via anchor anchor_CmGlobal_Y2026_Req43CitInstalment_nonResidentDigitalRateBps): monthly revenue 10 000 000 / 33 333 333
#guard (runCase [("nonResidentDigitalRevenue", Lean.toJson (10000000 : Int))]).charges.map (·.due) == [300000]
#guard (runCase [("nonResidentDigitalRevenue", Lean.toJson (33333333 : Int))]).charges.map (·.due) == [999999]
-- B5 statute tests: end

end CmGlobal.Y2026.Req43CitInstalment

-- B6 statute tests: begin (F CFA, 2026; inputs read by parseInput as on the `cmCitInstalment` object; expected values by arithmetic from the anchored rates and thresholds (CmGlobal/Anchors.lean) and the quoted CGI 2026 articles; not the model's output)
section B6Req43
open CmGlobal.Y2026.Req43CitInstalment
/- Art. 21 (1) (a): acompte 2 % of the month's turnover, "majoré de 10 % au titre des centimes additionnels communaux" (C 83 (1)).
   one month of 10 000 000: 2 % = 200 000; CAC 10 % x 200 000 = 20 000
   twelve months of 10 000 000 (120 000 000): 2 400 000; CAC 240 000 -/
-- provenance: statute (CGI 2026 art. 21 (1) (a) "un acompte représentant 2 % du chiffre d'affaires", via anchor anchor_CmGlobal_Y2026_Req43CitInstalment_generalRateBps; Livre II arts. C 82, C 83 (1) CAC 10 %)
#guard (evalParsed (parseInput (Lean.Json.mkObj [("monthlyTurnover", Lean.toJson (10000000 : Int))]) (Lean.Json.mkObj []) 0)).charges.map (·.due) == [200000, 20000]
#guard (evalParsed (parseInput (Lean.Json.mkObj [("monthlyTurnover", Lean.toJson (10000000 : Int)), ("months", Lean.toJson (12 : Int))]) (Lean.Json.mkObj []) 0)).charges.map (·.due) == [2400000, 240000]
/- Art. 21 (1) (c): distributors of administered-margin products (presse) pay 14 % of the gross margin + 10 % CAC;
   art. 23: gratuities and commissions are part of the margin.
   margin 10 000 000: 14 % = 1 400 000; CAC 140 000
   margin 10 000 000 + commissions 1 000 000: 14 % x 11 000 000 = 1 540 000; CAC 154 000 -/
-- provenance: statute (CGI 2026 art. 21 (1) (c) "un acompte représentant 14 % de la marge brute", via anchor anchor_CmGlobal_Y2026_Req43CitInstalment_distributionMarginRateBps; art. 23; C 83 (1) CAC 10 %)
#guard (evalParsed (parseInput (Lean.Json.mkObj [("sector", Lean.toJson "press"), ("monthlyGrossMargin", Lean.toJson (10000000 : Int))]) (Lean.Json.mkObj []) 0)).charges.map (·.due) == [1400000, 140000]
#guard (evalParsed (parseInput (Lean.Json.mkObj [("sector", Lean.toJson "press"), ("monthlyGrossMargin", Lean.toJson (10000000 : Int)), ("monthlyCommissions", Lean.toJson (1000000 : Int))]) (Lean.Json.mkObj []) 0)).charges.map (·.due) == [1540000, 154000]
/- Art. 21 (1) (c), option for the ordinary regime notified by 31 January: "l'acompte est calculé au taux de 2,2 %
   appliqué au chiffre d'affaires". Turnover 100 000 000, margin 10 000 000 (press), option elected:
   literal reading (input optionRateReading = literal_plus_cac): 2,2 % x 100 000 000 = 2 200 000; CAC 10 % = 220 000
   default reading (2,2 % CAC included = 2 % + 0,2 %): 2 000 000; CAC 200 000 -/
-- provenance: statute (CGI 2026 art. 21 (1) (c) "au taux de 2,2 % appliqué au chiffre d'affaires", via anchor anchor_CmGlobal_Y2026_Req43CitInstalment_literalOptionRateBps; art. 21 (1) (a) 2 %, via anchor anchor_CmGlobal_Y2026_Req43CitInstalment_generalRateBps)
#guard (evalParsed (parseInput (Lean.Json.mkObj [("sector", Lean.toJson "press"), ("monthlyTurnover", Lean.toJson (100000000 : Int)), ("monthlyGrossMargin", Lean.toJson (10000000 : Int)), ("electOrdinaryRegime", Lean.toJson true), ("optionRateReading", Lean.toJson "literal_plus_cac")]) (Lean.Json.mkObj []) 0)).charges.map (·.due) == [2200000, 220000]
#guard (evalParsed (parseInput (Lean.Json.mkObj [("sector", Lean.toJson "press"), ("monthlyTurnover", Lean.toJson (100000000 : Int)), ("monthlyGrossMargin", Lean.toJson (10000000 : Int)), ("electOrdinaryRegime", Lean.toJson true)]) (Lean.Json.mkObj []) 0)).charges.map (·.due) == [2000000, 200000]
/- Art. 93 quater (1)-(2): the IGS covers an annual turnover "inférieur à" 50 000 000 (30 000 000 for liberal
   professions); "égal ou supérieur" belongs to the real regime. An IGS line with annual turnover 49 999 999 carries no
   art. 93 quater note; at 50 000 000 it is reported as belonging to the real regime; liberal: 29 999 999 / 30 000 000.
   The IGS instalment itself (art. 21 (1) (d)): annual 60 000 000 for one month = 5 000 000 x 2 % = 100 000; CAC 10 000. -/
-- provenance: statute (CGI 2026 art. 93 quater (1) a. 50 000 000 F CFA, via anchor anchor_CmGlobal_Y2026_Req43CitInstalment_igsThresholdGeneral; (1) b. 30 000 000 F CFA for liberal professions, via anchor anchor_CmGlobal_Y2026_Req43CitInstalment_igsThresholdLiberal; art. 21 (1) (d) 2 % + 10 % CAC)
#guard ((evalParsed (parseInput (Lean.Json.mkObj [("regime", Lean.toJson "igs"), ("annualTurnover", Lean.toJson (49999999 : Int))]) (Lean.Json.mkObj []) 0)).notes.any (·.startsWith "1200 acompte mensuel IS (CGI 2026 art. 93 quater)")) == false
#guard ((evalParsed (parseInput (Lean.Json.mkObj [("regime", Lean.toJson "igs"), ("annualTurnover", Lean.toJson (50000000 : Int))]) (Lean.Json.mkObj []) 0)).notes.any (·.startsWith "1200 acompte mensuel IS (CGI 2026 art. 93 quater)")) == true
#guard ((evalParsed (parseInput (Lean.Json.mkObj [("regime", Lean.toJson "igs"), ("liberalProfession", Lean.toJson true), ("annualTurnover", Lean.toJson (29999999 : Int))]) (Lean.Json.mkObj []) 0)).notes.any (·.startsWith "1200 acompte mensuel IS (CGI 2026 art. 93 quater)")) == false
#guard ((evalParsed (parseInput (Lean.Json.mkObj [("regime", Lean.toJson "igs"), ("liberalProfession", Lean.toJson true), ("annualTurnover", Lean.toJson (30000000 : Int))]) (Lean.Json.mkObj []) 0)).notes.any (·.startsWith "1200 acompte mensuel IS (CGI 2026 art. 93 quater)")) == true
#guard (evalParsed (parseInput (Lean.Json.mkObj [("regime", Lean.toJson "igs"), ("annualTurnover", Lean.toJson (60000000 : Int))]) (Lean.Json.mkObj []) 0)).charges.map (·.due) == [100000, 10000]
/- Art. 21 (2): the 5 % withholding is for invoices "de montant inférieur à 5 000 000 F CFA"; an invoice of exactly
   5 000 000 takes the art. 21 (1) (a) 2 %: 100 000; CAC 10 000. Art. 21 (1) (f), 23 bis: 3 % without CAC on twelve
   months of 1 000 000 digital revenue = 3 % x 12 000 000 = 360 000. -/
-- provenance: statute (CGI 2026 art. 21 (2), via anchors anchor_CmGlobal_Y2026_Req43CitInstalment_publicProcurementThreshold / _publicProcurementRateBps; art. 21 (1) (f) and 23 bis 3 %, via anchor anchor_CmGlobal_Y2026_Req43CitInstalment_nonResidentDigitalRateBps)
#guard (evalParsed (parseInput (Lean.Json.mkObj [("publicProcurementInvoiceAmount", Lean.toJson (5000000 : Int))]) (Lean.Json.mkObj []) 0)).charges.map (·.due) == [100000, 10000]
#guard (evalParsed (parseInput (Lean.Json.mkObj [("publicProcurementInvoiceAmount", Lean.toJson (4000000 : Int))]) (Lean.Json.mkObj []) 0)).charges.map (·.due) == [200000, 20000]
#guard (evalParsed (parseInput (Lean.Json.mkObj [("nonResidentDigitalRevenue", Lean.toJson (1000000 : Int)), ("months", Lean.toJson (12 : Int))]) (Lean.Json.mkObj []) 0)).charges.map (·.due) == [360000]
/- The same at the direct users evalProcurement (art. 21 (2)) and evalDistribution (art. 21 (1) (c)):
   invoice 4 999 999: 5 % = 249 999,95 -> 249 999 and CAC 24 999; invoice 5 000 000: 2 % = 100 000 and 10 000;
   margin 10 000 000 (press): 1 400 000 and 140 000; option, literal reading, turnover 100 000 000: 2 200 000 and 220 000. -/
-- provenance: statute (CGI 2026 art. 21 (2), via anchors anchor_CmGlobal_Y2026_Req43CitInstalment_publicProcurementThreshold / _publicProcurementRateBps; art. 21 (1) (c), via anchors anchor_CmGlobal_Y2026_Req43CitInstalment_distributionMarginRateBps / _literalOptionRateBps; C 83 (1) CAC 10 % rounded down)
#guard (evalProcurement (parseInput (Lean.Json.mkObj [("publicProcurementInvoiceAmount", Lean.toJson (4999999 : Int))]) (Lean.Json.mkObj []) 0)).map (·.due) == [249999, 24999]
#guard (evalProcurement (parseInput (Lean.Json.mkObj [("publicProcurementInvoiceAmount", Lean.toJson (5000000 : Int))]) (Lean.Json.mkObj []) 0)).map (·.due) == [100000, 10000]
#guard (evalDistribution (parseInput (Lean.Json.mkObj [("sector", Lean.toJson "press"), ("monthlyGrossMargin", Lean.toJson (10000000 : Int))]) (Lean.Json.mkObj []) 0) "month" "c").1.map (·.due) == [1400000, 140000]
#guard (evalDistribution (parseInput (Lean.Json.mkObj [("sector", Lean.toJson "press"), ("monthlyTurnover", Lean.toJson (100000000 : Int)), ("monthlyGrossMargin", Lean.toJson (10000000 : Int)), ("electOrdinaryRegime", Lean.toJson true), ("optionRateReading", Lean.toJson "literal_plus_cac")]) (Lean.Json.mkObj []) 0) "month" "c").1.map (·.due) == [2200000, 220000]
end B6Req43
-- B6 statute tests: end
