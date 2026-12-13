import FrGlobal.Y2026.Social
import TaxKernel.Keys
import TaxKernel.KeyRead
import FrGlobal.FamilyIds

/-!
# FR 2026: Artiste-auteur social security regime (CSS L. 382-1 to L. 382-14, IRCEC RAAP)

## Official 2026 sources (read and hashed in `modelfix/law_cache/mfx02/`)
1. CSS art. L. 382-1 (consolidated text, loi n° 2025-1403 art. 8, `france-law.git` blob `61c244131fc9`):
   « Les artistes auteurs d'œuvres littéraires et dramatiques, musicales et chorégraphiques, audiovisuelles
   et cinématographiques, graphiques et plastiques, ainsi que photographiques [...] sont affiliés
   obligatoirement au régime général de sécurité sociale pour les assurances sociales [...] ».
2. CSS art. L. 136-1-1 (`france-law.git` blob `9db96cffffca`) & art. L. 136-8 (`c99f180e1344`):
   CSG 9,20 % (dont 6,80 % déductible), assiette 98,25 % jusqu'à 4 PASS (192 240 €) puis 100 % au-delà
   pour les traitements et salaires / droits d'auteur ; 100 % de l'assiette sociale pour les BNC.
   Ordonnance n° 96-50 art. 14 : CRDS 0,50 % sur la même assiette.
3. URSSAF Sécurité sociale des artistes-auteurs — Taux de cotisations 2026
   (`https://www.secu-artistes-auteurs.fr/artiste-auteur/mon-activite-artistique/cotisations-et-contributions-sociales/taux-de-cotisations`,
   SHA-256 `74de332c3dc346885ebade4d4245c7da43347b39753e42953afc19d055853b64`):
   - Assurance vieillesse plafonnée : « 6,90 % - 0,75 % de prise en charge de l'État = 6,15 % » dans la limite du PASS 2026 (48 060 €).
   - Assurance vieillesse déplafonnée : « 0,40 % - 0,40 % de prise en charge de l'État = 0 % ».
   - CSG : « 9,20 % » (dont 6,80 % déductible) ; CRDS : « 0,50 % ».
   - Contribution à la formation professionnelle (CFP, Code du travail L. 6331-65) : « 0,35 % ».
   - Aucune cotisation maladie, allocations familiales ni part patronale salariée (la contribution diffuseur de 1,10 %
     est à la charge du diffuseur, CSS L. 382-4, non à la charge de l'artiste-auteur).
4. URSSAF Sécurité sociale des artistes-auteurs — Assiette sociale 2026
   (`https://www.secu-artistes-auteurs.fr/artiste-auteur/mon-activite-artistique/cotisations-et-contributions-sociales/assiette-sociale`,
   SHA-256 `0b7384cabab54a65a86488406c8ca317557dff40ce3f2b1a9a99619d3fb38f24`):
   - Traitements et salaires (droits d'auteur) : « montant brut des droits d'auteur » ; CSG/CRDS sur 98,25 % jusqu'à 4 PASS.
   - BNC (déclaration contrôlée) : « bénéfice imposable majoré de 15 % » ; CSG/CRDS sur 100 % de l'assiette sociale.
   - Micro-BNC : « chiffre d'affaires diminué de l'abattement fiscal de 34 % puis majoré de 15 % » (= 75,90 % du CA) ; CSG/CRDS sur 100 %.
5. IRCEC — Retraite complémentaire obligatoire RAAP 2026 (updated 24 Feb 2026,
   `https://www.ircec.fr/vos-regimes/raap/cotisations/calcul-taux-cotisations-raap/`,
   SHA-256 `f9a3d6afe804bafea86bdef441e5786b0a2601963e3182425f548ba2c44c63ed`):
   - Seuil d'affiliation obligatoire : 900 × SMIC horaire brut = 10 692 € (dès le 1er euro lorsque atteint).
   - Plafond : 3 PASS = 144 180 €.
   - Taux normal : 8 %. Taux réduit sur option : 4 % si assiette sociale ≤ 3 × 10 692 = 32 076 €.
   - Auteurs du livre (prise en charge Sofia 50 % jusqu'à 2 PASS = 96 120 €) : moitié du taux jusqu'à 96 120 €, 8 % au-delà jusqu'à 144 180 €.
6. PASS 2026 = 48 060 € (arrêté du 22 décembre 2025 ; held `fr_cleiss_indep_2026_adj31.html`).
7. CSS art. L. 133-10 : chaque cotisation est arrondie à l'euro le plus proche (0,50 € compté pour 1 €).

## Documented input keys (checked on adult JSON, then `household`, then top-level)
- Activation (boolean / string / dedicated income):
  - `"frArtisteAuteur": true` (Bool)
  - `"regime": "artiste_auteur"` or `"artiste-auteur"` (String)
  - OR positive `"frArtisteAuteurIncome"` / `"artisticIncome"` / `"droitsAuteur"` (Int, EUR)
- Income amount (annual EUR):
  - If positive `"frArtisteAuteurIncome"` / `"artisticIncome"` / `"droitsAuteur"` is present, uses that
    (leaves salaried `wages` untouched for pluriactifs).
  - Otherwise, when `"frArtisteAuteur": true` (or `"regime"` matches), reads `adult.wages` if positive,
    else `adult.selfEmployment` if positive; when reading `adult.wages`, suppresses employee (`2100`) and
    employer (`2200`/`3000`) salary contributions on that adult's artistic income.
- Category `"frArtisteAuteurCategory"` (or `"artisticIncomeKind"`):
  - `"ts"` (default): traitements et salaires / droits d'auteur (assiette = gross, 98.25 % CSG/CRDS up to 4 PASS).
  - `"bnc"`: BNC déclaration contrôlée (input = bénéfice ; assiette = 115 %, 100 % CSG/CRDS).
  - `"micro_bnc"`: micro-BNC (input = CA ; assiette = 66 % × 115 % = 75.90 %, 100 % CSG/CRDS).
- RAAP options:
  - `"frRaapInclude"` (Bool, default `true` — matches URSSAF 2026 simulator: 4 806 € on 20 000 €).
  - `"frRaapRate"` (Int, `8` default; `4` if reduced 4 % rate elected and assiette ≤ 32 076 €).
  - `"frRaapBookAuthor"` (Bool, default `false`; Sofia 50 % prise en charge up to 2 PASS = 96 120 €).

## Statutory conditions & modelling status
- Mandatory affiliation to artiste-auteur regime (CSS L. 382-1): input flag.
- PASS 2026 (48 060 €), 3 PASS RAAP cap (144 180 €), 4 PASS CSG 98.25 % cap (192 240 €): modelled.
- State prise en charge (0.75 pt vieillesse plafonnée, 0.40 pt vieillesse déplafonnée): modelled.
- TS vs BNC (+15 %) vs micro-BNC (-34 % +15 %) assiette and CSG/CRDS abatement: modelled.
- IRCEC RAAP threshold (10 692 €), 8 % / 4 % reduced (≤ 32 076 €), Sofia book-author 50 % (≤ 96 120 €): modelled.
- Not modelled: diffuseur 1.10 % contribution (borne by diffuseur, CSS L. 382-4), voluntary RAAP below 10 692 €,
  RACL / RACD supplementary regimes, pluriactivité PASS proratisation across salaried + artistic incomes,
  and automatic IR recomputation of deductible CSG/social contributions when using `wages` as artistic income.
-/

namespace FrGlobal.Y2026.Req02ArtisteAuteur
open TaxKernel TaxKernel.Global Lean

/-- PASS 2026 (arrêté du 22.12.2025): 48 060 €. -/
def pass26 : Int := 48060

/-- 4 × PASS 2026 (CSS L. 136-2 I, 98.25 % CSG/CRDS abatement cap): 192 240 €. -/
def fourPass26 : Int := 4 * pass26

/-- IRCEC RAAP mandatory threshold 2026 (900 × SMIC horaire brut): 10 692 €. -/
def raapSeuil26 : Int := 10692

/-- IRCEC RAAP reduced 4 % rate ceiling 2026 (3 × 10 692 €): 32 076 €. -/
def raapReducedCap26 : Int := 3 * raapSeuil26

/-- IRCEC RAAP Sofia 50 % book-author prise en charge cap 2026 (2 × PASS): 96 120 €. -/
def raapSofiaCap26 : Int := 2 * pass26

/-- IRCEC RAAP contribution ceiling 2026 (3 × PASS): 144 180 €. -/
def raapPlafond26 : Int := 3 * pass26

inductive Category where
  | ts
  | bnc
  | microBnc
  deriving BEq, Repr

/-- Annual social base (assiette sociale) for 2026 (URSSAF artistes-auteurs, CSS L. 382-3). -/
def assiette26 (cat : Category) (gross : Int) : Int :=
  let x := pos gross
  match cat with
  | .ts => x
  | .bnc => divR .halfUp (x * 115) 100
  | .microBnc => divR .halfUp (x * 66 * 115) 10000

/-- Assurance vieillesse plafonnée: 6.90 % - 0.75 pt (État) = 6.15 % capped at PASS 2026 (48 060 €). -/
def viePlaf26 (assiette : Int) : Int :=
  divR .halfUp (min (pos assiette) pass26 * 615) BP

/-- Assurance vieillesse déplafonnée: 0.40 % - 0.40 pt (État) = 0 %. -/
def vieDeplaf26 (_assiette : Int) : Int := 0

/-- CSG 9.20 % (of which 6.80 % deductible): on 98.25 % up to 4 PASS + 100 % above for TS; 100 % for BNC/micro-BNC. -/
def csg26 (cat : Category) (assiette : Int) : Int :=
  let x := pos assiette
  match cat with
  | .ts =>
    let under := min x fourPass26
    let over := pos (x - fourPass26)
    divR .halfUp ((under * 9825 + over * BP) * 920) (BP * BP)
  | .bnc | .microBnc =>
    divR .halfUp (x * 920) BP

/-- CRDS 0.50 %: on 98.25 % up to 4 PASS + 100 % above for TS; 100 % for BNC/micro-BNC. -/
def crds26 (cat : Category) (assiette : Int) : Int :=
  let x := pos assiette
  match cat with
  | .ts =>
    let under := min x fourPass26
    let over := pos (x - fourPass26)
    divR .halfUp ((under * 9825 + over * BP) * 50) (BP * BP)
  | .bnc | .microBnc =>
    divR .halfUp (x * 50) BP

/-- Contribution à la formation professionnelle (CFP, CT L. 6331-65): 0.35 % of assiette sociale. -/
def cfp26 (assiette : Int) : Int :=
  divR .halfUp (pos assiette * 35) BP

/-- IRCEC RAAP 2026 mandatory supplementary pension: 8 % from 1st EUR once assiette ≥ 10 692 €, capped at 3 PASS (144 180 €).
    Supports optional 4 % reduced rate (assiette ≤ 32 076 €) and Sofia 50 % book-author prise en charge up to 2 PASS (96 120 €). -/
def raap26 (includeRaap : Bool) (rateOpt : Int) (bookAuthor : Bool) (assiette : Int) : Int :=
  let x := pos assiette
  if !includeRaap || x < raapSeuil26 then 0
  else
    let capped := min x raapPlafond26
    let baseRate : Int := if rateOpt == 4 && x ≤ raapReducedCap26 then 4 else 8
    if bookAuthor then
      let p1 := min capped raapSofiaCap26
      let p2 := pos (capped - raapSofiaCap26)
      let r1 := baseRate / 2
      divR .halfUp (p1 * r1 + p2 * 8) 100
    else
      divR .halfUp (capped * baseRate) 100

/-- Total artiste-auteur social contributions 2026 (sum of rounded lines, CSS L. 133-10). -/
def total26 (cat : Category) (includeRaap : Bool) (rateOpt : Int) (bookAuthor : Bool) (gross : Int) : Int :=
  let a := assiette26 cat gross
  viePlaf26 a + vieDeplaf26 a + csg26 cat a + crds26 cat a + cfp26 a + raap26 includeRaap rateOpt bookAuthor a

/-! ### JSON input resolution helpers (adult -> household -> top-level) -/

private def adultJsonAt (g : CanonGlobal) (i : Nat) : Json :=
  let arr := match g.household.raw.getObjVal? TaxKernel.K.«adults».name with
    | .ok (.arr xs) => xs
    | _ => match g.raw.getObjVal? TaxKernel.K.«adults».name with
      | .ok (.arr xs) => xs
      | _ => #[]
  arr.getD i Json.null

private def boolOpt (j : Json) (k : String) : Option Bool :=
  match j.getObjVal? k with
  | .ok (.bool b) => some b
  | _ => none

private def intOpt (j : Json) (k : String) : Option Int :=
  match j.getObjVal? k with
  | .ok (.num _) => some (intField j k)
  | _ => none

private def strOpt (j : Json) (k : String) : Option String :=
  match j.getObjVal? k with
  | .ok (.str s) => some s
  | _ => none

private def firstBool (js : List Json) (k : String) (dflt : Bool) : Bool :=
  (js.findSome? fun j => boolOpt j k).getD dflt

private def firstInt (js : List Json) (k : String) (dflt : Int) : Int :=
  (js.findSome? fun j => intOpt j k).getD dflt

private def firstStr (js : List Json) (k : String) (dflt : String) : String :=
  (js.findSome? fun j => strOpt j k).getD dflt

private def isArtisteRegime (s : String) : Bool :=
  let t := s.toLower
  t == "artiste_auteur" || t == "artiste-auteur" || t == "artisteauteur"

private def dedicatedIncome (js : List Json) : Int :=
  let v1 := firstInt js "frArtisteAuteurIncome" 0
  if v1 > 0 then v1
  else
    let v2 := firstInt js "artisticIncome" 0
    if v2 > 0 then v2
    else firstInt js "droitsAuteur" 0

private def parseCategory (js : List Json) : Category :=
  let s := (firstStr js "frArtisteAuteurCategory" (firstStr js "artisticIncomeKind" "ts")).toLower
  if s == "bnc" then .bnc
  else if s == "micro_bnc" || s == "micro-bnc" || s == "microbnc" then .microBnc
  else .ts

private structure AdultSpec where
  index : Nat
  gross : Int
  usesWages : Bool
  cat : Category
  includeRaap : Bool
  raapRate : Int
  bookAuthor : Bool

private def adultSpec? (g : CanonGlobal) (a : Adult) (i : Nat) : Option AdultSpec :=
  let aj := adultJsonAt g i
  let scopes := [aj, g.household.raw, g.raw]
  let flagged := firstBool scopes "frArtisteAuteur" false || isArtisteRegime (firstStr scopes "regime" "")
  let adultDed := dedicatedIncome [aj]
  let sharedDed := if i == 0 then dedicatedIncome [g.household.raw, g.raw] else 0
  let ded := if adultDed > 0 then adultDed else sharedDed
  let (gross, usesWages) :=
    if ded > 0 then (ded, false)
    else if flagged && a.wages > 0 then (a.wages, true)
    else if flagged && a.selfEmployment > 0 then (a.selfEmployment, false)
    else (0, false)
  if gross ≤ 0 then none
  else
    some {
      index := i
      gross := gross
      usesWages := usesWages
      cat := parseCategory scopes
      includeRaap := firstBool scopes "frRaapInclude" true
      raapRate := firstInt scopes "frRaapRate" 8
      bookAuthor := firstBool scopes "frRaapBookAuthor" false
    }

/-- Active artiste-auteur specs for 2026 household cases (empty for companies, non-2026, or non-flagged inputs). -/
private def activeSpecs (g : CanonGlobal) : List AdultSpec :=
  if g.year != 2026 || g.entity == .company then []
  else g.household.adults.zipIdx.filterMap fun (a, i) => adultSpec? g a i

private def chargesForSpec (s : AdultSpec) : List Charge :=
  let a := assiette26 s.cat s.gross
  if a ≤ 0 then [] else
  let ev := s!"adult {s.index + 1}"
  let catNote := match s.cat with
    | .ts => "TS/droits d'auteur (assiette = brut; CSG/CRDS 98,25 % <= 4 PASS)"
    | .bnc => "BNC (assiette = benefice + 15 %; CSG/CRDS 100 %)"
    | .microBnc => "micro-BNC (assiette = CA * 66 % * 115 %; CSG/CRDS 100 %)"
  let raapNote :=
    if !s.includeRaap then "IRCEC RAAP 2026 excluded by frRaapInclude=false"
    else if a < raapSeuil26 then "IRCEC RAAP 2026: assiette < seuil 10 692 EUR (900 SMIC), non obligatoire"
    else if s.bookAuthor then "IRCEC RAAP 2026: auteur du livre, prise en charge Sofia 50 % <= 2 PASS (96 120 EUR), plafond 3 PASS (144 180 EUR)"
    else if s.raapRate == 4 && a ≤ raapReducedCap26 then "IRCEC RAAP 2026: taux reduit 4 % (assiette <= 32 076 EUR), plafond 3 PASS (144 180 EUR)"
    else "IRCEC RAAP 2026: taux normal 8 % des le 1er EUR (seuil 10 692 EUR), plafond 3 PASS (144 180 EUR)"
  [ charge .sscSelf "Assurance vieillesse plafonnée (artiste-auteur)" a pos viePlaf26
      (event := ev) (level := .social) (bearer := .entity)
      (statute := "CSS L. 382-3, D. 382-1, D. 242-4, L. 382-3-1: 6,90 % - 0,75 pt Etat = 6,15 % <= PASS 2026 (48 060 EUR); CSS L. 133-10; " ++ catNote),
    charge .sscSelf "Assurance vieillesse déplafonnée (artiste-auteur, prise en charge État)" a pos vieDeplaf26
      (event := ev) (level := .social) (bearer := .entity)
      (statute := "CSS L. 382-3, D. 382-1, L. 382-3-1: 0,40 % - 0,40 pt prise en charge Etat = 0 %"),
    charge .sscSelf "CSG artiste-auteur (9,20 % dont 6,80 % déductible)" a pos (csg26 s.cat)
      (event := ev) (level := .social) (bearer := .entity)
      (statute := "CSS L. 136-1-1, L. 136-2, L. 136-8: 9,20 % (6,80 % deductible); CSS L. 133-10; " ++ catNote),
    charge .sscSelf "CRDS artiste-auteur (0,50 %)" a pos (crds26 s.cat)
      (event := ev) (level := .social) (bearer := .entity)
      (statute := "Ordonnance 96-50 art. 14: 0,50 %; CSS L. 133-10; " ++ catNote),
    charge .sscSelf "Contribution à la formation professionnelle (artiste-auteur, 0,35 %)" a pos cfp26
      (event := ev) (level := .social) (bearer := .entity)
      (statute := "Code du travail L. 6331-65: 0,35 % de l'assiette sociale; CSS L. 133-10"),
    charge .sscSelf "Retraite complémentaire obligatoire RAAP (IRCEC, artiste-auteur)" a pos
      (raap26 s.includeRaap s.raapRate s.bookAuthor)
      (event := ev) (level := .social) (bearer := .entity)
      (statute := raapNote ++ "; CSS L. 133-10") ]

/-- Charge family for FR 2026 artiste-auteur social contributions (OECD 2300). -/
def family : Family :=
  { name := "2300 Cotisations sociales des artistes-auteurs (CSS L. 382-1)",
    covers := [.sscSelf],
    run := fun _ g _ => (activeSpecs g).flatMap chargesForSpec }

def unsupported (g : CanonGlobal) : List String :=
  let specs := activeSpecs g
  if specs.isEmpty then []
  else
    ["FR2300 artiste-auteur (CSS L. 382-1 to L. 382-14): models 2026 vieillesse plafonnee (6.15 % <= 48 060 EUR), vieillesse deplafonnee (0 % after 0.40 pt State relief), CSG (9.20 %), CRDS (0.50 %), CFP (0.35 %) and IRCEC RAAP (default 8 % >= 10 692 EUR, cap 144 180 EUR); diffuseur 1.10 % contribution (CSS L. 382-4), voluntary RAAP below 10 692 EUR, RACL/RACD, pluriactivite PASS sharing and separate PIT deductible-CSG recomputation are not modelled"]

/-! ### Wiring helper: suppress duplicate salary SSC when `wages` holds artistic income -/

private def zeroWagesMask (g : CanonGlobal) : List Bool :=
  let specs := activeSpecs g
  g.household.adults.zipIdx.map fun (_, i) =>
    specs.any fun s => s.index == i && s.usesWages

private def maskAdults (adults : List Adult) (mask : List Bool) : List Adult :=
  (adults.zip mask).map fun (a, strip) => if strip then { a with wages := 0 } else a

private def maskAdultsJson (j : Json) (mask : List Bool) : Json :=
  match j.getObjVal? TaxKernel.K.«adults».name with
  | .ok (.arr xs) =>
    let xs' := xs.mapIdx fun i aj =>
      if mask.getD i false then aj.setObjVal! TaxKernel.K.«wages».name (Lean.toJson (0 : Int)) else aj
    j.setObjVal! TaxKernel.K.«adults».name (.arr xs')
  | _ => j

private def stripEmployerForArtiste (f : Family) : Family :=
  if f.id != some FrGlobal.FamilyIds.fam22003000EmployerContributions then f
  else
    { f with run := fun args g prev =>
        let mask := zeroWagesMask g
        if !mask.any id then f.run args g prev
        else
          let hh' := { g.household with adults := maskAdults g.household.adults mask }
          f.run args { g with household := hh' } prev }

/-- Attach the 2026 artiste-auteur regime to `FrGlobal.Y2026.model`.
    100 % identity when no artiste-auteur input key is present. -/
def apply (m : GlobalModel) : GlobalModel :=
  { m with
    route := fun g =>
      let c := m.route g
      let mask := zeroWagesMask g
      if !mask.any id then c
      else
        let remainingSalaried := (g.household.adults.zip mask).any fun (a, strip) => !strip && a.wages > 0
        let raw' :=
          if !remainingSalaried then
            c.raw.setObjVal! TaxKernel.K.«__frAaEmpMode».name (Lean.toJson "zero")
          else
            (c.raw.setObjVal! TaxKernel.K.«__frAaEmpMode».name (Lean.toJson "salariedOnly")).setObjVal!
              TaxKernel.K.«__frAaSalariedRaw».name (maskAdultsJson c.raw mask)
        { c with raw := raw' },
    pit := fun args c =>
      let mode := TaxKernel.K.«__frAaEmpMode».str c.raw ""
      let pj := m.pit args c
      if mode == "zero" then
        pj.setObjVal! TaxKernel.K.«employeeSocial».name (Lean.toJson (0 : Int))
      else if mode == "salariedOnly" then
        match c.raw.getObjVal? TaxKernel.K.«__frAaSalariedRaw».name with
        | .ok salRaw =>
          let pjSal := m.pit args { c with raw := salRaw }
          pj.setObjVal! TaxKernel.K.«employeeSocial».name (Lean.toJson (TaxKernel.K.«employeeSocial».int pjSal))
        | .error _ => pj
      else pj,
    families := m.families.map stripEmployerForArtiste ++ [family],
    unsupported := fun args g => m.unsupported args g ++ unsupported g }

/-! ### Statutory verification guards (URSSAF 2026 simulator + boundary checks) -/

-- URSSAF 2026 simulator benchmark: 20 000 € TS (droits d'auteur) -> 4 806 € exact
-- Breakdown: vieillesse plafonnée 1 230 + déplafonnée 0 + CSG 1 808 + CRDS 98 + CFP 70 + RAAP 1 600 = 4 806 €
-- provenance: official-example (cited, unverified)
#guard viePlaf26 20000 == 1230
#guard vieDeplaf26 20000 == 0
#guard csg26 .ts 20000 == 1808
#guard crds26 .ts 20000 == 98
#guard cfp26 20000 == 70
#guard raap26 true 8 false 20000 == 1600
#guard total26 .ts true 8 false 20000 == 4806

-- RAAP threshold boundary (10 692 € = 900 × SMIC horaire brut): below -> 0, at -> 8 % from 1st EUR
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard raap26 true 8 false 10000 == 0 && total26 .ts true 8 false 10000 == 1603
#guard raap26 true 8 false 10692 == 855 && total26 .ts true 8 false 10692 == 2569

-- PASS boundary (48 060 €) and above PASS (60 000 €)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard viePlaf26 48060 == 2956 && total26 .ts true 8 false 48060 == 11549
#guard viePlaf26 60000 == 2956 && total26 .ts true 8 false 60000 == 13684

-- 3 PASS RAAP cap (144 180 €) at 150 000 €
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard raap26 true 8 false 150000 == 11534 && total26 .ts true 8 false 150000 == 29311

-- 4 PASS CSG/CRDS 98.25 % cap (192 240 €) at 200 000 €
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard csg26 .ts 200000 == 18090 && crds26 .ts 200000 == 983 && total26 .ts true 8 false 200000 == 34263

-- BNC (+15 %, 100 % CSG/CRDS) and micro-BNC (-34 % +15 % = 75.9 %, 100 % CSG/CRDS)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard assiette26 .bnc 20000 == 23000 && total26 .bnc true 8 false 20000 == 5567
#guard assiette26 .microBnc 20000 == 15180 && total26 .microBnc true 8 false 20000 == 3674

-- RAAP options: reduced 4 % (<= 32 076 €), Sofia book author 50 % (<= 96 120 €), RAAP excluded
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard total26 .ts true 4 false 20000 == 4006
#guard raap26 true 4 false 32076 == 1283 && raap26 true 4 false 32077 == 2566
#guard total26 .ts true 8 true 20000 == 4006
#guard raap26 true 8 true 100000 == 4155
#guard total26 .ts false 8 false 20000 == 3206

end FrGlobal.Y2026.Req02ArtisteAuteur
