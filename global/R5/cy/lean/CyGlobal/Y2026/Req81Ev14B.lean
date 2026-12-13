import CyGlobal.Model
import CyGlobal.Y2026.Pit.Basic
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Cyprus 2026: personal deduction for electric vehicle capital spending (ITL art. 14B(1)(γ)(iii), Law 244(I)/2025)

Model fix for job `mfx81` (4 Neon, 2026-12-04). Tax year 2026 only (an extra family of `CyGlobal.Y2026.plan`).

## Official statutory sources (held copies verified)
1. **Ο περί Φορολογίας του Εισοδήματος (Τροποποιητικός) (Αρ. 4) Νόμος του 2025 — Law 244(I)/2025**
   (Official Gazette Ε.Ε. Παρ. Ι(Ι), Αρ. 5070, 31.12.2025; URL `http://www.cylaw.org/nomoi/arith/2025_1_244.pdf`;
   held copy `global/R5/cy/law/2025_1_244.txt`,
   SHA-256 `db47f4833cbdecc42abeb3c7fa31772bbf660f1cff959d9f9539e2c96382eac5`):
   * **s. 25**: «Ο παρών Νόμος τίθεται σε ισχύ την 1η Ιανουαρίου 2026.» (Tax year 2026 only.)
   * **s. 6(α)**: extends ITL art. 10(2) third proviso through 2030.
   * **s. 9 (ITL art. 14(2))**: 1/5 ceiling on art. 14 deductions computed before deducting art. 14 and art. 14B
     («προτού αφαιρεθούν από αυτό οι προβλεπόμενες στο παρόν άρθρο και στο άρθρο 14Β εκπτώσεις»).
   * **s. 10 (new ITL art. 14B "Προσωπικές εκπτώσεις")**:
     - **art. 14B(1)**: resident of the Republic («ατόμου που είναι κάτοικος της Δημοκρατίας») whose family income
       («οικογενειακό εισόδημα», defined via CBL 167(I)/2002 under art. 14B(3)(α)) does not exceed:
       * `(α)` €100,000 («τις εκατό χιλιάδες εύρω (€100.000) σε περίπτωση που δεν υπάρχουν τέκνα», spouses/civil partners);
       * `(β)(i)` €100,000 (≤2 children on 31 Dec); `(β)(ii)` €150,000 (3–4 children); `(β)(iii)` €200,000 (≥5 children)
         (proviso 1: applies to single-parent families «μονογονεϊκών οικογενειών»; proviso 2: «“τέκνα”» has no age cap);
       * `(γ)` €40,000 («τις σαράντα χιλιάδες ευρώ (€40.000) στην περίπτωση μονήρους προσώπου», defined in art. 14B(3)(β)).
     - **art. 14B(1)(γ)**: «έως χίλια ευρώ (€1.000) σε κάθε σύζυγο ή σύμβιο ή μονήρες πρόσωπο αναφορικά με-
       (i) το σύνολο των κεφαλαιουχικών δαπανών που πραγματοποιήθηκαν για τη βελτίωση της ενεργειακής απόδοσης
       κύριας κατοικίας που βρίσκεται στην Δημοκρατία· (ii) το σύνολο των κεφαλαιουχικών δαπανών που
       πραγματοποιήθηκαν για τεχνικά συστήματα ενεργειακής απόδοσης της κύριας κατοικίας, συστήματα ανανεώσιμων
       πηγών ενέργειας, καθώς και για μπαταρίες αποθήκευσης ηλεκτρικής ενέργειας· (iii) το σύνολο των
       κεφαλαιουχικών δαπανών που πραγματοποιήθηκαν για ηλεκτρικά οχήματα που εγγράφονται στο Τμήμα Οδικών
       Μεταφορών:»
     - **Proviso (i)**: 4-year carry-forward of expenditure exceeding the €1,000 annual limit («δύναται να μεταφέρεται
       και να χορηγείται ως έκπτωση κατά τα επόμενα τέσσερα (4) έτη, τηρουμένου του εν λόγω περιορισμού»).
     - **Proviso (ii)**: cumulative couple cap («το σύνολο των εκπτώσεων που χορηγούνται στους δύο (2) συζύγους ή
       σύμβιους σωρευτικά, δεν υπερβαίνει τη συνολική δαπάνη»).
     - **Proviso (iii)**: main-residence ownership condition applies to subparagraphs `(i)` and `(ii)` only.
     - **Proviso (iv) (cross-reference drafting fault)**: «οι όροι που αναφέρονται στις υποπαραγράφους (i) έως (iii)
       ερμηνεύονται σύμφωνα με την τρίτη επιφύλαξη του εδαφίου (2) του άρθρου 10:»
     - **Further proviso (public grants)**: «οποιοδήποτε ποσό σχετικής χορηγίας, επιδότησης, επιδόματος ή άλλο σχετικό
       ποσό το οποίο άτομο έλαβε από δημόσιο ταμείο αναφορικά με δαπάνες που εμπίπτουν στις διατάξεις των
       υποπαραγράφων (i) έως (iii) της παρούσας παραγράφου (γ), μειώνει το ποσό της δαπάνης για το οποίο χορηγείται
       έκπτωση δυνάμει της παρούσας παραγράφου.»
     - **art. 14B(2)**: `(α)` timely tax return under ACTL art. 5; `(β)` spousal/civil-partner mutual disclosure consent.
   * **s. 24 (Second Schedule para. 1(γ))**: 2026 PIT brackets (0% ≤€22k, 20% ≤€32k, 25% ≤€42k, 30% ≤€72k, 35% >€72k).

2. **Income Tax Law 118(I)/2002 (consolidation as of 2025-11-09)**
   (URL `http://www.cylaw.org/nomoi/enop/non-ind/2002_1_118/full.html`;
   held copy `global/R5/cy/law/itl_118_2002_as_of_2025-11-09.txt`,
   SHA-256 `0407a74e333e58b04adc41c880e60b0a51fe1725c808db9043dbf5af0136102e`):
   * **art. 10(2) third proviso**: «“κεφαλαιουχικές δαπάνες που διενεργούνται για ηλεκτρικά οχήματα” σημαίνει
     κεφαλαιουχικές δαπάνες για απόκτηση- (i) καινούργιων ηλεκτρικών οχημάτων κατηγορίας Μ2· (ii) καινούργιων
     ηλεκτρικών οχημάτων κατηγορίας Μ3· (iii) καινούργιων ηλεκτρικών οχημάτων κατηγορίας Ν· (iv) καινούργιων
     ηλεκτρικών οχημάτων κατηγορίας Μ, τα οποία εγγράφονται και εγκρίνονται από το Τμήμα Οδικών Μεταφορών ως ταξί·
     και (v) σταθμών φόρτισης ηλεκτρικών οχημάτων κατηγορίας 1 εναλλασσόμενου ρεύματος ή κατηγορίας 2 συνεχούς
     ρεύματος».
   * **art. 10(2) fifth proviso**: «καινούργιο» (new) follows VAT Law art. 3Γ(3).
   * **Effect of proviso (iv) drafting fault**: reading art. 14B(1)(γ) proviso (iv) literally imports the commercial
     fleet definition from art. 10(2) third proviso, excluding ordinary private passenger EVs (category M1 non-taxi)
     and used EVs from the personal deduction.

## Statutory conditions checklist
1. Tax year 2026: **modelled** (wired only into `CyGlobal.Y2026.plan`).
2. Cyprus tax residence per adult (art. 14B(1)): **modelled** (`resident`/`taxResident`, default `true`).
3. Family-income ceilings €40k/€100k/€150k/€200k & relationship status (art. 14B(1)(α)-(γ), (3)(β)): **modelled**
   (uses `CYTax26.familyIncome`, all children `c.childrenUnder 200`, and `evRelationship`/`relationshipStatus`).
4. Annual €1,000 per-person cap shared across art. 14B(1)(γ)(i)-(iii): **modelled** (combines with `cyGreenCapex`).
5. Cumulative couple cap not exceeding total net EV expenditure (proviso (ii)): **modelled** (for shared household
   `evCapitalSpending` or explicit `evHouseholdTotalCapex`).
6. Reduction by public grants/subsidies/allowances (further proviso): **modelled** (`evPublicGrant`).
7. Department of Road Transport registration (art. 14B(1)(γ)(iii)): **input flag** `evRegisteredDot` (Bool, default
   `true`; not required for fixed charging stations).
8. Proviso (iv) -> art. 10(2) third & fifth provisos vehicle category & new-vehicle test: **modelled** via
   `evVehicleCategory`, `evIsNew`, and `ev14BReading` (`"purposive"` default | `"literal"`).
9. Timely return under ACTL art. 5 (art. 14B(2)(α)) & mutual disclosure consent (art. 14B(2)(β)): **input flags**
   `evTimelyFiled`, `evSpousalConsent` (Bool, default `true`).
10. Not modelled: 4-year carry-forward of excess 2026 expenditure to tax years 2027–2030 (proviso (i); no prior-year
    carry-forward exists in 2026 since art. 14B takes effect 1.1.2026), dependent-child status of a single adult
    (art. 14B(3)(β)), and previous-year CBL family-income verification.

## New input keys (all optional; omission or neutral values emit no charges and preserve existing rows)
On `household` or per adult (`household.adults[i]`, or inside an `ev14B` sub-object):
* `evCapitalSpending` (or `ev14B.capitalSpending`): EUR gross EV capital spending in 2026 (neutral = `0`).
  If set on `household` without per-adult amounts, treated as a shared household EV spend pool net of `evPublicGrant`,
  allocated up to the remaining €1,000 cap to the higher-taxable-income resident adult first and any remainder to the
  second eligible adult (enforcing proviso (ii)).
* `evHouseholdTotalCapex` (or `ev14B.householdTotalCapex`): optional EUR total couple EV spend cap when per-adult
  `evCapitalSpending` values are supplied (enforcing proviso (ii)).
* `evPublicGrant` (or `ev14B.publicGrant`): EUR public grant/subsidy/allowance reducing qualifying EV expenditure
  (neutral = `0`, further proviso).
* `evVehicleCategory` (or `ev14B.vehicleCategory`): `"m1_private"` (default) | `"m1"` | `"passenger"` | `"m2"` |
  `"m3"` | `"n"` | `"n1"` | `"n2"` | `"n3"` | `"m_taxi"` | `"taxi"` | `"charging_station"` | `"charger_ac"` |
  `"charger_dc"` | `"non_ev"`.
* `evIsNew` (or `ev14B.isNew`): Bool (default `true`; VAT Law art. 3Γ(3) under literal art. 10(2) fifth proviso).
* `evRegisteredDot` (or `ev14B.registeredDot`): Bool (default `true`; DOT registration under art. 14B(1)(γ)(iii)).
* `ev14BReading` (or `ev14B.reading`): `"purposive"` (default: any DOT-registered EV or charging station qualifies) |
  `"literal"` (strict proviso (iv) -> art. 10(2) third proviso: only new M2/M3/N/M-taxi or AC/DC charging stations).
* `evReplacesCyGreenCapex` (or `ev14B.replacesCyGreenCapex`): Bool (default `false`; if `true`, treats baseline
  `cyGreenCapex` as EV expenditure governed by Req81 qualifiers and literal-reading clawback).
* `evTimelyFiled` (or `ev14B.timelyFiled`): Bool (default `true`, art. 14B(2)(α)).
* `evSpousalConsent` (or `ev14B.spousalConsent`): Bool (default `true`, art. 14B(2)(β)).
* `evRelationship` / `relationshipStatus` (on `household` or `household.ev14B`): `"auto"` (default) | `"single"` |
  `"single_parent"` | `"married"` | `"civil_partner"` | `"cohabiting"`.
-/

namespace CyGlobal.Y2026.Req81Ev14B
open TaxKernel TaxKernel.Global Lean

/-- Per-person annual deduction cap under ITL art. 14B(1)(γ) in cents (€1,000, shared across (i)-(iii)). -/
def capCents : Int := 100000

/-- Family-income ceilings in cents under ITL art. 14B(1)(α)-(γ). -/
def limitSingleCents : Int := 4000000
def limit0to2Cents   : Int := 10000000
def limit3to4Cents   : Int := 15000000
def limit5plusCents  : Int := 20000000

private def subObj (j : Json) (k : String) : Json :=
  match j.getObjVal? k with
  | .ok o => o
  | _ => Json.null

private def centsOpt (j : Json) (k : String) : Option Int :=
  match j.getObjVal? k with
  | .ok (.num _) => some (CYTax26.centsOf j k)
  | _ => none

private def strOpt (j : Json) (k : String) : Option String :=
  match j.getObjVal? k with
  | .ok (.str s) => some s
  | _ => none

private def boolOpt (j : Json) (k : String) : Option Bool :=
  match j.getObjVal? k with
  | .ok (.bool b) => some b
  | _ => none

private def centsSub (j : Json) (k subK : String) : Option Int :=
  match centsOpt j k with
  | some v => some v
  | none => centsOpt (subObj j "ev14B") subK

private def strSub (j : Json) (k subK : String) : Option String :=
  match strOpt j k with
  | some s => some s
  | none => strOpt (subObj j "ev14B") subK

private def boolSub (j : Json) (k subK : String) : Option Bool :=
  match boolOpt j k with
  | some b => some b
  | none => boolOpt (subObj j "ev14B") subK

private def adultResident (a : Json) : Bool :=
  boolOpt a "resident" != some false && boolOpt a "taxResident" != some false

private def posOpt (o : Option Int) : Option Int :=
  match o with
  | some v => if v > 0 then some v else none
  | none => none

private def adultEvCapexOpt (a : Json) : Option Int :=
  posOpt (centsSub a "evCapitalSpending" "capitalSpending")

private def hhEvCapexOpt (raw : Json) : Option Int :=
  posOpt (centsSub raw "evCapitalSpending" "capitalSpending")

private def hhTotalCapexOpt (raw : Json) : Option Int :=
  posOpt (centsSub raw "evHouseholdTotalCapex" "householdTotalCapex")

/-- Non-neutral Req81 modifiers that can affect an existing `cyGreenCapex` input when `evReplacesCyGreenCapex` or
an explicit EV qualifier is set. -/
private def hasNonNeutralModifier (j : Json) : Bool :=
  let negGrant := (centsSub j "evPublicGrant" "publicGrant").getD 0 > 0
  let nonDefaultReading := match strSub j "ev14BReading" "reading" with
    | some s => s != "" && s != "purposive"
    | none => false
  let nonDefaultCat := match strSub j "evVehicleCategory" "vehicleCategory" with
    | some s => s != "" && s != "m1_private" && s != "m1" && s != "passenger"
    | none => false
  let notNew := boolSub j "evIsNew" "isNew" == some false
  let notDot := boolSub j "evRegisteredDot" "registeredDot" == some false
  let replacesGreen := boolSub j "evReplacesCyGreenCapex" "replacesCyGreenCapex" == some true
  let notTimely := boolSub j "evTimelyFiled" "timelyFiled" == some false
  let noConsent := boolSub j "evSpousalConsent" "spousalConsent" == some false
  let nonAutoRel := match strSub j "evRelationship" "relationshipStatus" with
    | some s => s != "" && s != "auto"
    | none => false
  negGrant || nonDefaultReading || nonDefaultCat || notNew || notDot || replacesGreen ||
    notTimely || noConsent || nonAutoRel

/-- True only when a household has positive `evCapitalSpending` (or `ev14B.capitalSpending`), or pairs positive
`cyGreenCapex` with a non-neutral Req81 modifier. Neutral/absent keys return `false`. -/
def hasReq81Input (raw : Json) : Bool :=
  let adults := (TaxKernel.K.«adults».arr raw).toList
  let anyPosReq := (hhEvCapexOpt raw).isSome || adults.any fun a => (adultEvCapexOpt a).isSome
  let anyCyGreen := adults.any fun a => CYTax26.centsOf a "cyGreenCapex" > 0
  let anyMod := hasNonNeutralModifier raw || adults.any hasNonNeutralModifier
  anyPosReq || (anyCyGreen && anyMod)

/-- Normalize vehicle category string to lowercase. -/
private def normCat (s : String) : String := s.trimAscii.toString.toLower

/-- True if the category is an EV charging station (AC cat. 1 or DC cat. 2 under art. 10(2) third proviso (v)). -/
def isChargingStation (category : String) : Bool :=
  let c := normCat category
  c == "charging_station" || c == "charger_ac" || c == "charger_dc" || c == "ac_charger" || c == "dc_charger"

/-- True if the category is an art. 10(2) third proviso (i)-(iv) commercial/taxi EV class. -/
def isArt10CommercialEv (category : String) : Bool :=
  let c := normCat category
  c == "m2" || c == "m3" || c == "n" || c == "n1" || c == "n2" || c == "n3" || c == "m_taxi" || c == "taxi"

/-- True if explicitly non-electric / ineligible. -/
def isIneligibleVehicle (category : String) : Bool :=
  let c := normCat category
  c == "non_ev" || c == "ice" || c == "ineligible"

/-- EV qualification under ITL art. 14B(1)(γ)(iii) and proviso (iv) -> art. 10(2) third & fifth provisos.
* Charging stations (AC cat. 1 / DC cat. 2) qualify under both `"purposive"` and `"literal"` readings without DOT
  vehicle registration.
* Under `"purposive"` (default), any electric vehicle (including private M1 passenger EVs, new or used) registered
  with the Department of Road Transport qualifies.
* Under `"literal"`, proviso (iv) imports art. 10(2) third & fifth provisos: only NEW (`isNew = true`, VAT Law
  art. 3Γ(3)) category M2, M3, N (N1–N3), or M-taxi EVs registered with DOT (or AC/DC charging stations) qualify;
  ordinary private passenger EVs (category M1 non-taxi) and used EVs do NOT qualify. -/
def evQualifies (category : String) (isNew : Bool) (registeredDot : Bool) (reading : String) : Bool :=
  if isIneligibleVehicle category then false
  else if isChargingStation category then true
  else if !registeredDot then false
  else if reading == "literal" then
    isNew && isArt10CommercialEv category
  else
    true

/-- Family-income ceiling (cents), relationship eligibility, and couple flag under ITL art. 14B(1)(α)-(γ) & (3)(β). -/
def relationshipRule (rel : String) (numAdults : Nat) (numChildren : Int) : Bool × Int × Bool :=
  let famLimit : Int :=
    if numChildren ≤ 2 then limit0to2Cents
    else if numChildren ≤ 4 then limit3to4Cents
    else limit5plusCents
  if rel == "cohabiting" then
    (false, limitSingleCents, false)
  else if rel == "single" then
    let lim := if numChildren == 0 then limitSingleCents else famLimit
    (true, lim, false)
  else if rel == "single_parent" then
    (true, famLimit, false)
  else if rel == "married" || rel == "civil_partner" then
    (true, famLimit, true)
  else
    -- `"auto"` (default)
    if numAdults == 1 && numChildren == 0 then (true, limitSingleCents, false)
    else (true, famLimit, numAdults ≥ 2)

/-- Per-adult parsed Req81 inputs and statutory eligibility evaluation. -/
structure AdultEval where
  idx : Nat
  grossEvCents : Int
  publicGrantCents : Int
  netEvCents : Int
  eligibleEvCents : Int
  hbOldCents : Int
  hbNewCents : Int
  category : String
  isNew : Bool
  reading : String
  /-- why the person does not qualify (`none`: qualifies). L057 (reviewer D4 2026-12-12): was a String with `""` for none;
  only its presence is a condition, its text is output (the event label) -/
  disqualReason : Option String
  deriving Repr, Inhabited

/-- Compute `CYTax26` household PIT (whole EUR, matching `CYTax26R.outJson` + `legacyCharges`) for a list of persons. -/
private def householdPitEur (o : CYTax26.Opts) (ps : List CYTax26.Person) : Int :=
  let itCents := CYTax26.sumBy (ps.map (CYTax26.person o)) (·.tax)
  divR .halfUp itCents 100

/-- Choose primary adult index for allocating shared household EV spending (or proviso (ii) cumulative couple cap):
prefers the resident adult with the highest baseline taxable income (ties broken by lowest index). -/
private def primaryAdultIdx (o : CYTax26.Opts) (psBase : List CYTax26.Person) (adultsJ : List Json) : Nat :=
  let scored := psBase.zipIdx.map fun (p, i) =>
    let res := adultResident (adultsJ.getD i Json.null)
    let taxbl := (CYTax26.person o p).taxable
    (i, res, taxbl)
  let best := scored.foldl (fun acc cur =>
    let (_, aRes, aTax) := acc
    let (_, cRes, cTax) := cur
    if cRes && !aRes then cur
    else if cRes == aRes && cTax > aTax then cur
    else acc) (0, false, -1)
  best.1

/-- Intermediate per-adult evaluation before applying proviso (ii) cumulative couple cap. -/
private structure PreEval where
  idx : Nat
  grossEvCents : Int
  grantCents : Int
  netEvCents : Int
  allOk : Bool
  housingOld : Int
  otherGreen : Int
  hbOld : Int
  capAvail : Int
  category : String
  isNew : Bool
  reading : String
  /-- why the person does not qualify (`none`: qualifies). L057 (reviewer D4 2026-12-12): was a String with `""` for none;
  only its presence is a condition, its text is output (the event label) -/
  disqualReason : Option String
  deriving Repr, Inhabited

/-- Replicate `CYTax26.outWith` 2026 base persons (with `kd`, before `hb`) and evaluate old vs statutory `hb`. -/
def evaluate (args : List String) (g : CanonGlobal) :
    CYTax26.Opts × List CYTax26.Person × List AdultEval :=
  let raw := g.household.raw
  let c26 : HouseholdLine := { g.household with year := 2026 }
  let o := CYTax26.optsOf args c26
  let ps0 := CYTax26.people c26
  let fam0 := CYTax26.familyIncome ps0
  let nk : Int := (c26.childrenUnder CYTax26.childAgeLimit : Int)
  let na : Int := (c26.childrenUnder 200 : Int)
  let kdLimit : Int := if na ≤ 2 then limit0to2Cents else if na ≤ 4 then limit3to4Cents else limit5plusCents
  let kdPer : Int :=
    if o.year != 2026 || nk == 0 || fam0 > kdLimit || CYTax26.allNonResidentCy raw then 0 else
    let base : Int := (if nk ≥ 1 then CYTax26.kdFirst else 0) + (if nk ≥ 2 then CYTax26.kdSecond else 0) + CYTax26.kdThirdPlus * pos (nk - 2)
    if ps0.length == 1 then 2 * base else base
  let psBase := ps0.map fun x => { x with kd := kdPer }
  -- Existing `Pit/Basic.lean` 2026 housing & green deduction baseline (`hbOld`).
  let hbLimitOld : Int :=
    if na == 0 then (if ps0.length == 1 then limitSingleCents else limit0to2Cents)
    else if na ≤ 2 then limit0to2Cents else if na ≤ 4 then limit3to4Cents else limit5plusCents
  let hbOkOld := o.year == 2026 && !CYTax26.allNonResidentCy raw && fam0 ≤ hbLimitOld
  let adultsJ := (TaxKernel.K.«adults».arr raw).toList
  let rel : String :=
    (strSub raw "evRelationship" "relationshipStatus").orElse (fun _ => strOpt raw "relationshipStatus") |>.getD "auto"
  let (relOk, statLimit, isCouple) := relationshipRule rel ps0.length na
  let incomeOk := fam0 ≤ statLimit
  let anyAdultReq := adultsJ.any fun a => (adultEvCapexOpt a).isSome
  let hhGrossOpt := hhEvCapexOpt raw
  let hhGrant := pos ((centsSub raw "evPublicGrant" "publicGrant").getD 0)
  let hhTotalCapOpt := hhTotalCapexOpt raw
  let hhCat := (strSub raw "evVehicleCategory" "vehicleCategory").getD "m1_private"
  let hhIsNew := (boolSub raw "evIsNew" "isNew").getD true
  let hhRegDot := (boolSub raw "evRegisteredDot" "registeredDot").getD true
  let hhReading := (strSub raw "ev14BReading" "reading").getD "purposive"
  let hhReplaces := (boolSub raw "evReplacesCyGreenCapex" "replacesCyGreenCapex").getD false
  let hhTimely := (boolSub raw "evTimelyFiled" "timelyFiled").getD true
  let hhConsent := (boolSub raw "evSpousalConsent" "spousalConsent").getD true
  let sharedPoolMode := !anyAdultReq && hhGrossOpt.isSome
  let hhGross := hhGrossOpt.getD 0
  let hhNetPool := pos (hhGross - hhGrant)
  let primIdx := primaryAdultIdx o psBase adultsJ

  -- Step 1: evaluate per-adult eligibility and available €1,000 cap (shared with `cyGreenCapex`).
  let preEvals : List PreEval := psBase.zipIdx.map fun (_, idx) =>
    let a := adultsJ.getD idx Json.null
    let cyInt := pos (CYTax26.centsOf a "cyHomeLoanInterest")
    let cyRent := pos (CYTax26.centsOf a "cyMainResidenceRent")
    let cyGreen := pos (CYTax26.centsOf a "cyGreenCapex")
    let housingOld := if hbOkOld then min CYTax26.hbHousingCap (cyInt + cyRent) else 0
    let greenOld := if hbOkOld then min capCents cyGreen else 0
    let hbOld := housingOld + greenOld
    let replaces := (boolSub a "evReplacesCyGreenCapex" "replacesCyGreenCapex").getD hhReplaces
    -- Treat baseline `cyGreenCapex` as EV expenditure if `evReplacesCyGreenCapex` is true, OR if there is no
    -- separate `evCapitalSpending` and `cyGreenCapex > 0` with a non-neutral Req81 modifier.
    let treatCyAsEv := replaces || (!anyAdultReq && !hhGrossOpt.isSome && cyGreen > 0)
    let otherGreen := if treatCyAsEv then 0 else greenOld
    let capAvail := pos (capCents - otherGreen)
    let grossEv : Int :=
      if anyAdultReq then
        (adultEvCapexOpt a).getD (if replaces then cyGreen else 0)
      else if sharedPoolMode then
        hhGross
      else if treatCyAsEv then
        cyGreen
      else
        0
    let grant : Int :=
      if sharedPoolMode then hhGrant
      else pos ((centsSub a "evPublicGrant" "publicGrant").getD (if idx == primIdx then hhGrant else 0))
    let netEv : Int := if sharedPoolMode then hhNetPool else pos (grossEv - grant)
    let cat := (strSub a "evVehicleCategory" "vehicleCategory").getD hhCat
    let isNew := (boolSub a "evIsNew" "isNew").getD hhIsNew
    let regDot := (boolSub a "evRegisteredDot" "registeredDot").getD hhRegDot
    let reading := (strSub a "ev14BReading" "reading").getD hhReading
    let timely := (boolSub a "evTimelyFiled" "timelyFiled").getD hhTimely
    let consent := (boolSub a "evSpousalConsent" "spousalConsent").getD hhConsent
    let resOk := adultResident a
    let consentOk := !isCouple || consent
    let evOk := evQualifies cat isNew regDot reading
    let allOk := o.year == 2026 && resOk && relOk && incomeOk && evOk && timely && consentOk
    let reason : String :=
      if !resOk then "non-resident (art. 14B(1))"
      else if !relOk then "cohabiting relationship outside spouse/civil partner/single person (art. 14B(1)(γ), (3)(β))"
      else if !incomeOk then s!"family income exceeds ceiling €{statLimit / 100} (art. 14B(1))"
      else if !evOk then
        if isIneligibleVehicle cat then
          s!"vehicle category '{cat}' is not an electric vehicle (art. 14B(1)(γ)(iii))"
        else if !regDot && !isChargingStation cat then
          "EV not registered with Dept. of Road Transport (art. 14B(1)(γ)(iii))"
        else if reading == "literal" && !isNew && isArt10CommercialEv cat then
          s!"used EV ('{cat}') excluded under literal art. 14B(1)(γ) proviso (iv) -> art. 10(2) third & fifth provisos"
        else if reading == "literal" then
          s!"private EV category '{cat}' excluded under literal art. 14B(1)(γ) proviso (iv) -> art. 10(2) third proviso (only new M2/M3/N/M-taxi or AC/DC charging stations)"
        else
          s!"vehicle category '{cat}' does not qualify (art. 14B(1)(γ)(iii))"
      else if !timely then "tax return not filed timely under ACTL art. 5 (art. 14B(2)(α))"
      else if !consentOk then "spousal/civil-partner disclosure consent missing (art. 14B(2)(β))"
      else ""
    { idx, grossEvCents := grossEv, grantCents := grant, netEvCents := netEv, allOk,
      housingOld, otherGreen, hbOld, capAvail, category := cat, isNew, reading, disqualReason := if reason == "" then none else some reason }

  -- Step 2: allocate EV deduction respecting per-person €1,000 cap AND proviso (ii) cumulative couple cap.
  let primPre := preEvals.getD primIdx default
  let poolLimitOpt : Option Int :=
    if sharedPoolMode then some hhNetPool
    else match hhTotalCapOpt with
      | some tot => some (pos (tot - hhGrant))
      | none => none
  let primAlloc : Int :=
    if !primPre.allOk then 0
    else
      let rawWant := min primPre.capAvail primPre.netEvCents
      match poolLimitOpt with
      | some pool => min rawWant pool
      | none => rawWant
  let evals : List AdultEval := preEvals.map fun pe =>
    let eligEv : Int :=
      if !pe.allOk then 0
      else if pe.idx == primIdx then primAlloc
      else
        let rawWant := min pe.capAvail pe.netEvCents
        match poolLimitOpt with
        | some pool => min rawWant (pos (pool - primAlloc))
        | none => rawWant
    let greenNew := min capCents (pe.otherGreen + eligEv)
    let hbNew := pe.housingOld + greenNew
    -- For sharedPoolMode, report the household gross spend on the primary adult and the residual share (or 0 if
    -- fully used / not eligible) on secondary adults so bases are clear and non-duplicative.
    let reportGross :=
      if sharedPoolMode then
        if pe.idx == primIdx then pe.grossEvCents
        else if eligEv > 0 then eligEv
        else 0
      else pe.grossEvCents
    { idx := pe.idx, grossEvCents := reportGross, publicGrantCents := pe.grantCents,
      netEvCents := pe.netEvCents, eligibleEvCents := eligEv,
      hbOldCents := pe.hbOld, hbNewCents := hbNew,
      category := pe.category, isNew := pe.isNew, reading := pe.reading, disqualReason := pe.disqualReason }
  (o, psBase, evals)

/-- Compute incremental 2026 PIT charges for ITL art. 14B(1)(γ)(iii) electric vehicle capital spending.
Uses telescoping household-level deltas so per-adult charges sum exactly to the whole-euro PIT difference. -/
def charges (args : List String) (g : CanonGlobal) : List Charge :=
  if g.household.raw == Json.null || !hasReq81Input g.household.raw then [] else
  let (o, psBase, evals) := evaluate args g
  let psWith (k : Nat) : List CYTax26.Person :=
    psBase.zipIdx.map fun (p, i) =>
      let e := evals.getD i default
      { p with hb := if i < k then e.hbNewCents else e.hbOldCents }
  evals.filterMap fun e =>
    let pitBefore := householdPitEur o (psWith e.idx)
    let pitAfter := householdPitEur o (psWith (e.idx + 1))
    let delta := pitAfter - pitBefore
    if delta == 0 && e.grossEvCents == 0 then none else
    let baseEur := divR .halfUp e.grossEvCents 100
    let relievedEur := divR .halfUp e.eligibleEvCents 100
    let ev :=
      match e.disqualReason with
        | none => s!"adult {e.idx + 1} EV capital spending ({e.category}, {e.reading})"
        | some r => s!"adult {e.idx + 1} EV capital spending ({r})"
    let stat :=
      "ITL art. 14B(1)(γ)(iii), provisos (i)-(iv), further proviso & art. 14B(2) (Law 244(I)/2025 s. 10, eff. 2026-01-01): up to €1,000 per spouse/civil partner/single person for DOT-registered EV capital spending (shared cap with (i)-(ii), net of public grants, couple total capped at expenditure, income ceilings €40k/€100k/€150k/€200k); proviso (iv) cross-references art. 10(2) third proviso (new M2/M3/N/M-taxi or AC/DC chargers)"
    if delta < 0 then
      some (charge .pit "Έκπτωση κεφαλαιουχικών δαπανών ηλεκτρικού οχήματος (άρθρο 14Β(1)(γ)(iii))"
        baseEur (fun _ => relievedEur) (fun _ => 0) (credit := -delta) (refundable := true)
        (event := ev) (statute := stat))
    else if delta > 0 then
      some (charge .pit "Μη έκπτωση κεφαλαιουχικών δαπανών ηλεκτρικού οχήματος (άρθρο 14Β(1)(γ)(iii) / άρθρο 10(2))"
        baseEur (fun _ => relievedEur) (fun _ => delta) (credit := 0) (refundable := false)
        (event := ev) (statute := stat))
    else
      some (charge .pit "Έκπτωση κεφαλαιουχικών δαπανών ηλεκτρικού οχήματος (άρθρο 14Β(1)(γ)(iii))"
        baseEur (fun _ => relievedEur) (fun _ => 0) (credit := 0) (refundable := false)
        (event := ev) (statute := stat))

def family : Family :=
  { name := "1100 έκπτωση κεφαλαιουχικών δαπανών ηλεκτρικών οχημάτων άρθρο 14Β(1)(γ)(iii) (2026)", covers := [],
    run := fun args g _ => charges args g }

def unsupported (g : CanonGlobal) : List String :=
  if g.household.raw == Json.null || !hasReq81Input g.household.raw then [] else
  ["1100 ITL art. 14B(1)(γ)(iii) & proviso (iv) (Law 244(I)/2025 s. 10): proviso (iv) directs interpretation to art. 10(2) third proviso (new M2/M3/N/M-taxi EVs and AC/DC charging stations only, excluding private M1 passenger EVs and used EVs; selectable via ev14BReading = purposive | literal); 4-year carry-forward of excess 2026 expenditure to 2027-2030 (proviso (i)), dependent-child status of a single adult (art. 14B(3)(β)), and previous-year CBL family-income verification are not modelled"]

-- Unit guards: vehicle qualification (purposive vs literal art. 10(2) third proviso), relationship ceilings, and input detection
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard evQualifies "m1_private" true true "purposive" == true
#guard evQualifies "m1_private" true true "literal" == false
#guard evQualifies "m1_private" false true "purposive" == true
#guard evQualifies "m1_private" true false "purposive" == false
#guard evQualifies "m2" true true "literal" == true
#guard evQualifies "m3" true true "literal" == true
#guard evQualifies "n1" true true "literal" == true
#guard evQualifies "m_taxi" true true "literal" == true
#guard evQualifies "m_taxi" false true "literal" == false
#guard evQualifies "m_taxi" true false "literal" == false
#guard evQualifies "charging_station" false false "literal" == true
#guard evQualifies "charger_ac" true false "purposive" == true
#guard evQualifies "non_ev" true true "purposive" == false

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard relationshipRule "auto" 1 0 == (true, 4000000, false)
#guard relationshipRule "auto" 1 1 == (true, 10000000, false)
#guard relationshipRule "auto" 2 0 == (true, 10000000, true)
#guard relationshipRule "auto" 2 3 == (true, 15000000, true)
#guard relationshipRule "auto" 2 5 == (true, 20000000, true)
#guard relationshipRule "cohabiting" 2 0 == (false, 4000000, false)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard hasReq81Input (Json.mkObj [("evCapitalSpending", 0), ("adults", Json.arr #[Json.mkObj [("wages", 35000)]])]) == false
#guard hasReq81Input (Json.mkObj [("adults", Json.arr #[Json.mkObj [("wages", 35000), ("cyGreenCapex", 1000)]])]) == false
#guard hasReq81Input (Json.mkObj [("evCapitalSpending", 1000), ("adults", Json.arr #[Json.mkObj [("wages", 35000)]])]) == true
#guard hasReq81Input (Json.mkObj [("ev14BReading", "literal"), ("adults", Json.arr #[Json.mkObj [("wages", 35000), ("cyGreenCapex", 1000)]])]) == true

end CyGlobal.Y2026.Req81Ev14B

-- B7 statute tests: begin (euro cents, tax year 2026; expected values by arithmetic from the anchored art. 14B amounts (CyGlobal/Anchors.lean) and the quoted provisions; not the model's output)
section B7Ev
open Lean
/-- a resident household of 2026: adults with wages (euros), each with `key` = `amount`, and children of the given ages -/
private def b7hh (wages : List Nat) (kids : List Nat) (key : String) (amount : Nat) : TaxKernel.Global.CanonGlobal :=
  match TaxKernel.Global.parseGlobal (Json.mkObj [("id", "c"), ("year", (2026 : Nat)), ("household", Json.mkObj [
    ("adults", Json.arr (wages.map (fun (w : Nat) => Json.mkObj [("age", toJson (40 : Nat)), ("wages", toJson w), (key, toJson amount)])).toArray),
    ("children", Json.arr (kids.map (fun (a : Nat) => Json.mkObj [("age", toJson a)])).toArray)])]) with
  | .ok g => g
  | .error _ => default
private def b7ev (r : CYTax26.Opts × List CYTax26.Person × List CyGlobal.Y2026.Req81Ev14B.AdultEval) : List Int :=
  r.2.2.map (·.eligibleEvCents)
/- ITL art. 14Β(1) (Ν. 244(Ι)/2025 art. 10, from 2026), family-income ceilings as in (α)-(γ) (€40 000 single person,
   €100 000 up to two children, €150 000 three or four, €200 000 five or more); (γ)(iii): up to €1 000 to each spouse or
   single person for capital spending on electric vehicles registered with the Road Transport Department; proviso (ii):
   the spouses' deductions together not above the total spending.
   Single, wages 30 000, EV spending 1 500: 1 000 (100 000 cents); 800: 80 000; wages 40 000: 100 000; 40 001: 0.
   Couple with two children, wages 50 000 + 50 000, 1 200 each: 100 000 each (together 2 000 <= 2 400 spent);
   50 000 + 50 001: 0 each. Three children: 100 000 + 50 000: 100 000 each; +1: 0. -/
-- provenance: statute (ITL art. 14Β(1) (γ)(iii), (γ), via anchors anchor_CyGlobal_Y2026_Req81Ev14B_capCents / _limitSingleCents)
#guard b7ev (CyGlobal.Y2026.Req81Ev14B.evaluate [] (b7hh [30000] [] "evCapitalSpending" 1500)) == [100000]
#guard b7ev (CyGlobal.Y2026.Req81Ev14B.evaluate [] (b7hh [30000] [] "evCapitalSpending" 800)) == [80000]
#guard b7ev (CyGlobal.Y2026.Req81Ev14B.evaluate [] (b7hh [40000] [] "evCapitalSpending" 1500)) == [100000]
#guard b7ev (CyGlobal.Y2026.Req81Ev14B.evaluate [] (b7hh [40001] [] "evCapitalSpending" 1500)) == [0]
-- provenance: statute (ITL art. 14Β(1) (β)(i)-(ii), (γ)(iii), via anchors anchor_CyGlobal_Y2026_Req81Ev14B_limit0to2Cents / _limit3to4Cents)
#guard b7ev (CyGlobal.Y2026.Req81Ev14B.evaluate [] (b7hh [50000, 50000] [5, 8] "evCapitalSpending" 1200)) == [100000, 100000]
#guard b7ev (CyGlobal.Y2026.Req81Ev14B.evaluate [] (b7hh [50000, 50001] [5, 8] "evCapitalSpending" 1200)) == [0, 0]
#guard b7ev (CyGlobal.Y2026.Req81Ev14B.evaluate [] (b7hh [100000, 50000] [5, 8, 12] "evCapitalSpending" 1200)) == [100000, 100000]
#guard b7ev (CyGlobal.Y2026.Req81Ev14B.evaluate [] (b7hh [100000, 50001] [5, 8, 12] "evCapitalSpending" 1200)) == [0, 0]
end B7Ev
-- B7 statute tests: end
