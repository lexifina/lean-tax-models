import CyGlobal.Model
import CyGlobal.Y2026.Pit.Basic
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Cyprus 2026: performing home-loan interest deduction (ITL art. 14B(1)(β)(i) & 14B(3)(ε), Law 244(I)/2025)

Tax year in force: **2026** (Law 244(I)/2025 s. 25: «Ο παρών Νόμος τίθεται σε ισχύ την 1η Ιανουαρίου 2026.»).
Jurisdiction level: national (Republic of Cyprus, Income Tax Law 118(I)/2002).
Added to `CyGlobal.Y2026.plan.extra` (tax year 2026 only; 2025 is unchanged by `CyGlobal.dated_line_2025`).

## Official source
* **Income Tax (Amendment) (No. 4) Law of 2025 — Law 244(I)/2025** (*Ο περί Φορολογίας του Εισοδήματος
  (Τροποποιητικός) (Αρ. 4) Νόμος του 2025*, Official Gazette Ε.Ε., Παρ. Ι(Ι), Αρ. 5070, 31.12.2025):
  - Official URL: `http://www.cylaw.org/nomoi/arith/2025_1_244.pdf`
  - Held copies: `global/R5/cy/law/2025_1_244.txt` and
    `exchange/law/CY/lw2_cy_law_244_I_2025.txt`
  - SHA-256: `db47f4833cbdecc42abeb3c7fa31772bbf660f1cff959d9f9539e2c96382eac5`

## Verbatim statutory provisions (2026)
* **s. 9 (ITL art. 14(2))**: the 1/5 cap on art. 14 deductions is computed before subtracting art. 14 and art. 14B
  deductions («προτού αφαιρεθούν από αυτό οι προβλεπόμενες στο παρόν άρθρο και στο άρθρο 14Β εκπτώσεις»).
* **s. 10 (ITL art. 14B(1))**: available to a tax resident of the Republic («κάτοικος της Δημοκρατίας») whose family
  income («οικογενειακό εισόδημα», defined via CBL 167(I)/2002 per art. 14B(3)(α)) does not exceed:
  - `(α)` **€100,000** («τις εκατό χιλιάδες ευρώ (€100.000) στην περίπτωση που δεν υπάρχουν τέκνα», spouses/civil partners);
  - `(β)(i)` **€100,000** («τις εκατό χιλιάδες ευρώ (€100.000) στην περίπτωση που τα τέκνα ... δεν υπερβαίνουν τα δύο (2)»);
  - `(β)(ii)` **€150,000** («τις εκατό πενήντα χιλιάδες ευρώ (€150.000) στην περίπτωση που τα τέκνα είναι τρία (3) ή τέσσερα (4)»);
  - `(β)(iii)` **€200,000** («τις διακόσιες χιλιάδες ευρώ (€200.000) στην περίπτωση που τα τέκνα είναι πέντε (5) ή περισσότερα»);
    (proviso 1 applies to single-parent families «μονογονεϊκών οικογενειών»; proviso 2 counts all children on 31 Dec
    «τα νόμιμα τέκνα, προγονούς, εκτός γάμου τέκνα και νόμιμα υιοθετημένα τέκνα» without an age ceiling);
  - `(γ)` **€40,000** («τις σαράντα χιλιάδες ευρώ (€40.000) στην περίπτωση μονήρους προσώπου»).
* **ITL art. 14B(1)(β)**: «έως δύο χιλιάδες ευρώ (€ 2.000) σε κάθε σύζυγο ή σύμβιο ή μονήρες πρόσωπο αναφορικά με-
  (i) δαπάνη για τόκους που καταβάλλονται σε σχέση με εξυπηρετούμενο δάνειο για αγορά ή ανέγερση κύριας κατοικίας
  που βρίσκεται στη Δημοκρατία· ή (ii) δαπάνη για ενοίκιο που καταβάλλεται σε σχέση με την χρήση κύριας κατοικίας
  που βρίσκεται στη Δημοκρατία:»
  - Proviso 1: main residence owned by at least one spouse/civil partner/single person and loan in the name of at
    least one («αποτελεί ιδιοκτησία τουλάχιστον ενός ...» and «επ’ ονόματι τουλάχιστον ενός ...»).
  - Proviso 2: reduced by any public grant, subsidy, allowance or related sum («χορηγίας, επιδότησης, επιδόματος ή
    άλλο σχετικό ποσό ... από δημόσιο ταμείο»).
* **ITL art. 14B(2)**: `(α)` timely tax return under ACTL art. 5; `(β)` mutual disclosure consent of spouses/civil partners.
* **ITL art. 14B(3)(ε)** (statutory drafting mismatch): «ο όρος “μη εξυπηρετούμενο δάνειο” περιλαμβάνει και δάνειο
  το οποίο έτυχε αναδιάρθρωσης και του οποίου οι δόσεις πληρώνονται ανελλιπώς.» The operative grant in art. 14B(1)(β)(i)
  uses «εξυπηρετούμενο δάνειο» (performing loan), which is undefined; art. 14B(3)(ε) instead defines «μη εξυπηρετούμενο
  δάνειο» (non-performing loan) to include a restructured loan whose instalments are paid regularly.
* **s. 24 (Second Schedule para 1(γ))**: 2026 PIT scale: 0–€22,000 0%; €22,001–€32,000 20%; €32,001–€42,000 25%;
  €42,001–€72,000 30%; >€72,000 35%.

## Provision conditions and modelling status
1. Tax residency in the Republic (art. 14B(1)): **modelled** per adult (`resident` / `taxResident`, default `true`).
2. Family income thresholds €40k/€100k/€150k/€200k (art. 14B(1)(α)–(γ), (3)(α)): **modelled** (same-year gross family
   income as proxy for CBL 167(I)/2002 gross family income; all household children counted per second proviso).
3. Relationship status: spouse, civil partner, single parent, or single person living alone (art. 14B(1)(β), (3)(β)):
   **modelled** via `homeLoanRelationship` / `relationshipStatus` (`"auto"` | `"single"` | `"single_parent"` |
   `"married"` | `"civil_partner"` | `"cohabiting"`).
4. Combined €2,000 cap per eligible individual across interest (i) and rent (ii) (art. 14B(1)(β)): **modelled**.
5. Performing vs restructured vs non-performing loan and art. 14B(3)(ε) literal vs purposive reading: **modelled** via
   `homeLoanStatus` (`"performing"` [default] | `"restructured_performing"` | `"non_performing"`) and
   `homeLoan14BReading` (`"purposive"` [default] | `"literal"`).
6. Public grant / subsidy reduction (Proviso 2): **modelled** via `homeLoanPublicGrant` (EUR).
7. Main residence in Cyprus (art. 14B(1)(β)(i)): **input flag** `homeLoanInCyprus` (Bool, default `true`).
8. Proviso 1 ownership and loan-name conditions: **input flags** `homeLoanOwnedByEligible`, `homeLoanInEligibleName`
   (Bool, default `true`).
9. Timely return under ACTL art. 5 (art. 14B(2)(α)) & mutual disclosure consent (art. 14B(2)(β)): **input flags**
   `homeLoanTimelyFiled`, `homeLoanSpousalConsent` (Bool, default `true`).
10. Not modelled: whether a lone adult is a dependent child of another taxpayer (art. 14B(3)(β)), ACTL art. 48A rent
    bar (Proviso 3), previous-year vs current-year CBL family-income verification, and factual main-residence status.

## New input keys (all optional; neutral values produce identical output to omission)
On `household` (standard schema level) or per adult (`household.adults[i]`, or inside `homeLoan14B` sub-object):
* `homeLoanInterest` (or `homeLoan14B.interest`): EUR paid in 2026 on a home loan for purchase/construction of the main
  residence (neutral = `0`). When supplied at `household` level for a couple without per-adult amounts, allocated up to
  €2,000 net to the higher-taxable-income resident adult and the remainder to the second adult.
* `homeLoanStatus` (or `homeLoan14B.loanStatus`): `"performing"` (default) | `"restructured_performing"` | `"non_performing"`.
* `homeLoan14BReading` (or `homeLoan14B.reading`): `"purposive"` (default: regularly paid restructured loan qualifies) |
  `"literal"` (art. 14B(3)(ε) classifies a regularly paid restructured loan as non-performing, disqualifying it).
* `homeLoanPublicGrant` (or `homeLoan14B.publicGrant`): EUR public grant/subsidy/allowance reducing eligible interest (neutral = `0`).
* `homeLoanInCyprus` (or `homeLoan14B.inCyprus`): Bool (default `true`).
* `homeLoanOwnedByEligible` (or `homeLoan14B.ownedByEligible`): Bool (default `true`).
* `homeLoanInEligibleName` (or `homeLoan14B.inEligibleName`): Bool (default `true`).
* `homeLoanTimelyFiled` (or `homeLoan14B.timelyFiled`): Bool (default `true`).
* `homeLoanSpousalConsent` (or `homeLoan14B.spousalConsent`): Bool (default `true`).
* `homeLoanRelationship` / `relationshipStatus` (on `household` or `household.homeLoan14B`):
  `"auto"` (default) | `"single"` | `"single_parent"` | `"married"` | `"civil_partner"` | `"cohabiting"`.

This family computes the exact whole-euro PIT delta relative to the 1.x `CYTax26` line (avoiding any double counting
with `cyHomeLoanInterest`, while allowing Req77 qualifiers or literal art. 14B(3)(ε) reading to adjust or claw back
`cyHomeLoanInterest` when supplied together).
-/

namespace CyGlobal.Y2026.Req77HomeLoan14B
open TaxKernel TaxKernel.Global Lean

/-- Combined EUR 2,000 cap in cents (ITL art. 14B(1)(β)). -/
def capCents : Int := 200000

/-- Family income ceilings in cents (ITL art. 14B(1)(α)-(γ)). -/
def limitSingleCents : Int := 4000000
def limit0to2Cents : Int := 10000000
def limit3to4Cents : Int := 15000000
def limit5plusCents : Int := 20000000

private def subObj (j : Json) (k : String) : Json :=
  match j.getObjVal? k with
  | .ok o@(.obj _) => o
  | _ => Json.null

private def posCentsOpt (j : Json) (k : String) : Option Int :=
  match j.getObjVal? k with
  | .ok (.num _) =>
    let v := CYTax26.centsOf j k
    if v > 0 then some v else none
  | _ => none

private def strOpt (j : Json) (k : String) : Option String :=
  match j.getObjVal? k with
  | .ok (.str s) => if s == "" then none else some s
  | _ => none

private def boolOpt (j : Json) (k : String) : Option Bool :=
  match j.getObjVal? k with
  | .ok (.bool b) => some b
  | _ => none

private def firstSome {α : Type} : List (Option α) → Option α
  | [] => none
  | some x :: _ => some x
  | none :: rest => firstSome rest

private def adultResident (a : Json) : Bool :=
  (a.getObjValAs? Bool "resident").toOption != some false &&
    (a.getObjValAs? Bool "taxResident").toOption != some false

private def adultReqInterestOpt (a : Json) : Option Int :=
  firstSome [posCentsOpt a "homeLoanInterest", posCentsOpt (subObj a "homeLoan14B") "interest"]

private def hhReqInterestOpt (raw : Json) : Option Int :=
  firstSome [posCentsOpt raw "homeLoanInterest", posCentsOpt (subObj raw "homeLoan14B") "interest"]

private def hasNonNeutralModifier (j : Json) : Bool :=
  let sub := subObj j "homeLoan14B"
  let grantPos := (firstSome [posCentsOpt j "homeLoanPublicGrant", posCentsOpt sub "publicGrant"]).isSome
  let statusNonDef :=
    match firstSome [strOpt j "homeLoanStatus", strOpt sub "loanStatus"] with
    | some s => s != "performing"
    | none => false
  let readingNonDef :=
    match firstSome [strOpt j "homeLoan14BReading", strOpt sub "reading"] with
    | some s => s != "purposive"
    | none => false
  let relNonDef :=
    match firstSome [strOpt j "homeLoanRelationship", strOpt sub "relationship", strOpt sub "relationshipStatus"] with
    | some s => s != "auto"
    | none => false
  let anyFalse :=
    [firstSome [boolOpt j "homeLoanInCyprus", boolOpt sub "inCyprus"],
     firstSome [boolOpt j "homeLoanOwnedByEligible", boolOpt sub "ownedByEligible"],
     firstSome [boolOpt j "homeLoanInEligibleName", boolOpt sub "inEligibleName"],
     firstSome [boolOpt j "homeLoanTimelyFiled", boolOpt sub "timelyFiled"],
     firstSome [boolOpt j "homeLoanSpousalConsent", boolOpt sub "spousalConsent"]].any (· == some false)
  grantPos || statusNonDef || readingNonDef || relNonDef || anyFalse

/-- True only when a household has positive `homeLoanInterest` (or `homeLoan14B.interest`), or pairs positive
`cyHomeLoanInterest` with a non-neutral Req77 modifier, mixed residency, or cohabiting status.
Neutral values (`homeLoanInterest: 0`, `taxResident: true`, etc.) return `false`. -/
def hasReq77Input (raw : Json) : Bool :=
  let adults := (TaxKernel.K.«adults».arr raw).toList
  let anyPosReq := (hhReqInterestOpt raw).isSome || adults.any fun a => (adultReqInterestOpt a).isSome
  let anyCyInt := adults.any fun a => CYTax26.centsOf a "cyHomeLoanInterest" > 0
  let anyMod := hasNonNeutralModifier raw || adults.any hasNonNeutralModifier
  let mixedResCyInterest :=
    !CYTax26.allNonResidentCy raw &&
    adults.any fun a => !adultResident a && CYTax26.centsOf a "cyHomeLoanInterest" > 0
  let cohabCyInterest :=
    strOpt raw "relationshipStatus" == some "cohabiting" && anyCyInt
  anyPosReq || (anyCyInt && anyMod) || mixedResCyInterest || cohabCyInterest

/-- Loan status qualification under ITL art. 14B(1)(β)(i) & 14B(3)(ε).
Under `"purposive"` (default), both `"performing"` and `"restructured_performing"` qualify.
Under `"literal"`, art. 14B(3)(ε) places a regularly paid restructured loan inside `"μη εξυπηρετούμενο δάνειο"`
(non-performing loan), so `"restructured_performing"` does not qualify. -/
def loanQualifies (status reading : String) : Bool :=
  if status == "" || status == "performing" then true
  else if status == "restructured_performing" then reading != "literal"
  else false

/-- Family income ceiling (cents) and relationship eligibility under ITL art. 14B(1)(α)-(γ) & (3)(β). -/
def relationshipRule (rel : String) (numAdults : Nat) (numChildren : Int) : Bool × Int × Bool :=
  let famLimit : Int :=
    if numChildren ≤ 2 then limit0to2Cents
    else if numChildren ≤ 4 then limit3to4Cents
    else limit5plusCents
  if rel == "cohabiting" then
    -- Neither spouse/civil partner (art. 14B(1)(β)) nor single person living alone (art. 14B(3)(β)).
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

/-- Per-adult parsed Req77 inputs and statutory eligibility evaluation. -/
structure AdultEval where
  idx : Nat
  grossInterestCents : Int
  publicGrantCents : Int
  netInterestCents : Int
  eligibleInterestCents : Int
  hbOldCents : Int
  hbNewCents : Int
  loanStatus : String
  reading : String
  /-- why the person does not qualify (`none`: qualifies). L057 (reviewer D4 2026-12-12): was a String with `""` for none;
  only its presence is a condition, its text is output (the event label) -/
  disqualReason : Option String
  deriving Repr, Inhabited

/-- Compute `CYTax26` household PIT (whole EUR, matching `CYTax26R.outJson` + `legacyCharges`) for a list of persons. -/
private def householdPitEur (o : CYTax26.Opts) (ps : List CYTax26.Person) : Int :=
  let itCents := CYTax26.sumBy (ps.map (CYTax26.person o)) (·.tax)
  divR .halfUp itCents 100

/-- Choose primary adult index for allocating a household-level `homeLoanInterest` when no per-adult interest is set:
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
  let hhSub := subObj raw "homeLoan14B"
  let relStr := (firstSome [strOpt raw "homeLoanRelationship", strOpt raw "relationshipStatus",
    strOpt hhSub "relationship", strOpt hhSub "relationshipStatus"]).getD "auto"
  let (relOk, statLimit, isCouple) := relationshipRule relStr ps0.length na
  let incomeOk := fam0 ≤ statLimit
  let anyAdultReqInt := adultsJ.any fun a => (adultReqInterestOpt a).isSome
  let hhInt := (hhReqInterestOpt raw).getD 0
  let hhGrant := (firstSome [posCentsOpt raw "homeLoanPublicGrant", posCentsOpt hhSub "publicGrant"]).getD 0
  let primIdx := primaryAdultIdx o psBase adultsJ
  let secIdx := if primIdx == 0 then 1 else 0
  let evals : List AdultEval := psBase.zipIdx.map fun (_, idx) =>
    let a := adultsJ.getD idx Json.null
    let aSub := subObj a "homeLoan14B"
    let cyInt := pos (CYTax26.centsOf a "cyHomeLoanInterest")
    let rent := pos (CYTax26.centsOf a "cyMainResidenceRent")
    let green := min CYTax26.hbGreenCap (pos (CYTax26.centsOf a "cyGreenCapex"))
    let housingOld := min capCents (cyInt + rent)
    let hbOld := if hbOkOld then housingOld + green else 0
    let (grossInt, grant) : Int × Int :=
      match adultReqInterestOpt a with
      | some v =>
        let gA := (firstSome [posCentsOpt a "homeLoanPublicGrant", posCentsOpt aSub "publicGrant",
          if ps0.length == 1 then some hhGrant else none]).getD 0
        (v, gA)
      | none =>
        if !anyAdultReqInt && hhInt > 0 then
          if ps0.length == 1 then
            (hhInt, hhGrant)
          else
            let pGrant := min hhGrant hhInt
            let pGross := min (capCents + pGrant) hhInt
            if idx == primIdx then (pGross, pGrant)
            else if idx == secIdx then (pos (hhInt - pGross), 0)
            else (0, 0)
        else
          let gA := (firstSome [posCentsOpt a "homeLoanPublicGrant", posCentsOpt aSub "publicGrant",
            if ps0.length == 1 && hhGrant > 0 then some hhGrant else none]).getD 0
          (cyInt, gA)
    let netInt := pos (grossInt - grant)
    let status := (firstSome [strOpt a "homeLoanStatus", strOpt aSub "loanStatus",
      strOpt raw "homeLoanStatus", strOpt hhSub "loanStatus"]).getD "performing"
    let reading := (firstSome [strOpt a "homeLoan14BReading", strOpt aSub "reading",
      strOpt raw "homeLoan14BReading", strOpt hhSub "reading"]).getD "purposive"
    let inCyprus := (firstSome [boolOpt a "homeLoanInCyprus", boolOpt aSub "inCyprus",
      boolOpt raw "homeLoanInCyprus", boolOpt hhSub "inCyprus"]).getD true
    let owned := (firstSome [boolOpt a "homeLoanOwnedByEligible", boolOpt aSub "ownedByEligible",
      boolOpt raw "homeLoanOwnedByEligible", boolOpt hhSub "ownedByEligible"]).getD true
    let inName := (firstSome [boolOpt a "homeLoanInEligibleName", boolOpt aSub "inEligibleName",
      boolOpt raw "homeLoanInEligibleName", boolOpt hhSub "inEligibleName"]).getD true
    let timely := (firstSome [boolOpt a "homeLoanTimelyFiled", boolOpt aSub "timelyFiled",
      boolOpt raw "homeLoanTimelyFiled", boolOpt hhSub "timelyFiled"]).getD true
    let consent := (firstSome [boolOpt a "homeLoanSpousalConsent", boolOpt aSub "spousalConsent",
      boolOpt raw "homeLoanSpousalConsent", boolOpt hhSub "spousalConsent"]).getD true
    let resOk := adultResident a
    let lOk := loanQualifies status reading
    let consentOk := !isCouple || consent
    let allOk := o.year == 2026 && relOk && resOk && incomeOk && lOk && inCyprus && owned && inName && timely && consentOk
    let qualInt := if allOk then netInt else 0
    -- Rent stays governed by `Pit/Basic.lean`'s baseline `hbOkOld`; combined housing cap is €2,000 per eligible individual.
    let rentEligible := if hbOkOld then rent else 0
    let housingNew := min capCents (qualInt + rentEligible)
    let hbNew := housingNew + (if hbOkOld then green else 0)
    let eligibleInt := pos (housingNew - rentEligible)
    let reason : String :=
      if !resOk then "non-resident (art. 14B(1))"
      else if !relOk then "cohabiting relationship outside spouse/civil partner/single person (art. 14B(1)(β), (3)(β))"
      else if !incomeOk then s!"family income exceeds ceiling €{statLimit / 100} (art. 14B(1))"
      else if !lOk then
        if status == "restructured_performing" && reading == "literal" then
          "restructured loan classified as non-performing under literal art. 14B(3)(ε)"
        else s!"loan status '{status}' is not a performing loan (art. 14B(1)(β)(i))"
      else if !inCyprus then "main residence not in Cyprus (art. 14B(1)(β)(i))"
      else if !owned then "main residence ownership proviso unmet (art. 14B(1)(β) proviso 1)"
      else if !inName then "loan name proviso unmet (art. 14B(1)(β) proviso 1)"
      else if !timely then "tax return not filed timely under ACTL art. 5 (art. 14B(2)(α))"
      else if !consentOk then "spousal/civil-partner disclosure consent missing (art. 14B(2)(β))"
      else ""
    { idx, grossInterestCents := grossInt, publicGrantCents := grant, netInterestCents := netInt,
      eligibleInterestCents := eligibleInt, hbOldCents := hbOld, hbNewCents := hbNew,
      loanStatus := status, reading, disqualReason := if reason == "" then none else some reason }
  (o, psBase, evals)

/-- Compute incremental 2026 PIT charges for ITL art. 14B(1)(β)(i) home-loan interest.
Uses telescoping household-level deltas so per-adult charges always sum exactly to the whole-euro PIT difference. -/
def charges (args : List String) (g : CanonGlobal) : List Charge :=
  if g.household.raw == Json.null || !hasReq77Input g.household.raw then [] else
  let (o, psBase, evals) := evaluate args g
  let psWith (k : Nat) : List CYTax26.Person :=
    psBase.zipIdx.map fun (p, i) =>
      let e := evals.getD i default
      { p with hb := if i < k then e.hbNewCents else e.hbOldCents }
  evals.filterMap fun e =>
    let pitBefore := householdPitEur o (psWith e.idx)
    let pitAfter := householdPitEur o (psWith (e.idx + 1))
    let delta := pitAfter - pitBefore
    if delta == 0 && e.grossInterestCents == 0 then none else
    let baseEur := divR .halfUp e.grossInterestCents 100
    let relievedEur := divR .halfUp e.eligibleInterestCents 100
    let ev :=
      match e.disqualReason with
        | none => s!"adult {e.idx + 1} home-loan interest ({e.loanStatus}, {e.reading})"
        | some r => s!"adult {e.idx + 1} home-loan interest ({r})"
    let stat :=
      "ITL art. 14B(1)(β)(i), (2), (3)(ε) (Law 244(I)/2025 s. 10, eff. 2026-01-01): up to €2,000 performing home-loan interest deduction (combined with rent), net of public grants, subject to family-income ceilings (€40k/€100k/€150k/€200k); art. 14B(3)(ε) defines non-performing rather than performing loan"
    if delta < 0 then
      some (charge .pit "Έκπτωση τόκων εξυπηρετούμενου στεγαστικού δανείου (άρθρο 14Β(1)(β)(i))"
        baseEur (fun _ => relievedEur) (fun _ => 0) (credit := -delta) (refundable := true)
        (event := ev) (statute := stat))
    else if delta > 0 then
      some (charge .pit "Μη έκπτωση τόκων στεγαστικού δανείου (άρθρο 14Β(1)(β)(i) / 14Β(3)(ε))"
        baseEur (fun _ => relievedEur) (fun _ => delta) (credit := 0) (refundable := false)
        (event := ev) (statute := stat))
    else
      some (charge .pit "Έκπτωση τόκων εξυπηρετούμενου στεγαστικού δανείου (άρθρο 14Β(1)(β)(i))"
        baseEur (fun _ => relievedEur) (fun _ => 0) (credit := 0) (refundable := false)
        (event := ev) (statute := stat))

def family : Family :=
  { name := "1100 έκπτωση τόκων εξυπηρετούμενου δανείου άρθρο 14Β(1)(β)(i) (2026)", covers := [],
    run := fun args g _ => charges args g }

def unsupported (g : CanonGlobal) : List String :=
  if g.household.raw == Json.null || !hasReq77Input g.household.raw then [] else
  ["1100 ITL art. 14B(1)(β)(i) & (3)(ε) (Law 244(I)/2025 s. 10): art. 14B(1)(β)(i) requires a performing loan (εξυπηρετούμενο δάνειο), whereas art. 14B(3)(ε) defines non-performing loan (μη εξυπηρετούμενο δάνειο) to include a restructured loan whose instalments are paid regularly (selectable via homeLoan14BReading = purposive | literal); dependent-child status of a single adult (14B(3)(β)), ACTL art. 48A rent compliance, and prior-year CBL family-income verification are not modelled"]

-- Unit guards on statutory conditions, zero-key neutrality, and the art. 14B(3)(ε) drafting mismatch
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard loanQualifies "performing" "purposive" == true
#guard loanQualifies "performing" "literal" == true
#guard loanQualifies "restructured_performing" "purposive" == true
#guard loanQualifies "restructured_performing" "literal" == false
#guard loanQualifies "non_performing" "purposive" == false
#guard loanQualifies "non_performing" "literal" == false

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard relationshipRule "auto" 1 0 == (true, 4000000, false)
#guard relationshipRule "auto" 1 1 == (true, 10000000, false)
#guard relationshipRule "auto" 2 0 == (true, 10000000, true)
#guard relationshipRule "auto" 2 3 == (true, 15000000, true)
#guard relationshipRule "auto" 2 5 == (true, 20000000, true)
#guard relationshipRule "cohabiting" 2 0 == (false, 4000000, false)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard hasReq77Input (Json.mkObj [("homeLoanInterest", 0), ("adults", Json.arr #[Json.mkObj [("wages", 35000), ("taxResident", true)]])]) == false
#guard hasReq77Input (Json.mkObj [("homeLoanInterest", 0), ("adults", Json.arr #[Json.mkObj [("wages", 35000), ("cyHomeLoanInterest", 2000)]])]) == false
#guard hasReq77Input (Json.mkObj [("homeLoanInterest", 2000), ("adults", Json.arr #[Json.mkObj [("wages", 35000)]])]) == true

end CyGlobal.Y2026.Req77HomeLoan14B

-- B7 statute tests: begin (euro cents, tax year 2026; expected values by arithmetic from the anchored art. 14B amounts (CyGlobal/Anchors.lean) and the quoted provisions; not the model's output)
section B7HomeLoan
open Lean
/-- a resident household of 2026: adults with wages (euros), each with `key` = `amount`, and children of the given ages -/
private def b7hh (wages : List Nat) (kids : List Nat) (key : String) (amount : Nat) : TaxKernel.Global.CanonGlobal :=
  match TaxKernel.Global.parseGlobal (Json.mkObj [("id", "c"), ("year", (2026 : Nat)), ("household", Json.mkObj [
    ("adults", Json.arr (wages.map (fun (w : Nat) => Json.mkObj [("age", toJson (40 : Nat)), ("wages", toJson w), (key, toJson amount)])).toArray),
    ("children", Json.arr (kids.map (fun (a : Nat) => Json.mkObj [("age", toJson a)])).toArray)])]) with
  | .ok g => g
  | .error _ => default
private def b7int (r : CYTax26.Opts × List CYTax26.Person × List CyGlobal.Y2026.Req77HomeLoan14B.AdultEval) : List Int :=
  r.2.2.map (·.eligibleInterestCents)
/- ITL art. 14Β(1) (Ν. 244(Ι)/2025 art. 10, from 2026) for a resident whose family income does not exceed (γ) €40 000
   (single person), (α) / (β)(i) €100 000 (no children / up to two), (β)(ii) €150 000 (three or four), (β)(iii) €200 000
   (five or more); (β)(i): up to €2 000 to each spouse or single person for interest on a performing main-home loan.
   Single, wages 30 000, interest 3 000: 2 000 (200 000 cents); interest 1 500: 150 000; wages 40 000: 200 000;
   wages 40 001: income above €40 000, 0.
   Couple with two children, wages 60 000 + 40 000 = 100 000, interest 2 500 each: 200 000 each; 60 000 + 40 001: 0 each.
   Three children: 100 000 + 50 000 = 150 000: 200 000 each; +1: 0. Five children: 120 000 + 80 000 = 200 000: 200 000
   each; +1: 0. -/
-- provenance: statute (ITL art. 14Β(1) (β)(i), (γ), via anchors anchor_CyGlobal_Y2026_Req77HomeLoan14B_capCents / _limitSingleCents)
#guard b7int (CyGlobal.Y2026.Req77HomeLoan14B.evaluate [] (b7hh [30000] [] "homeLoanInterest" 3000)) == [200000]
#guard b7int (CyGlobal.Y2026.Req77HomeLoan14B.evaluate [] (b7hh [30000] [] "homeLoanInterest" 1500)) == [150000]
#guard b7int (CyGlobal.Y2026.Req77HomeLoan14B.evaluate [] (b7hh [40000] [] "homeLoanInterest" 3000)) == [200000]
#guard b7int (CyGlobal.Y2026.Req77HomeLoan14B.evaluate [] (b7hh [40001] [] "homeLoanInterest" 3000)) == [0]
-- provenance: statute (ITL art. 14Β(1) (β)(i)-(iii), via anchors anchor_CyGlobal_Y2026_Req77HomeLoan14B_limit0to2Cents / _limit3to4Cents / _limit5plusCents)
#guard b7int (CyGlobal.Y2026.Req77HomeLoan14B.evaluate [] (b7hh [60000, 40000] [5, 8] "homeLoanInterest" 2500)) == [200000, 200000]
#guard b7int (CyGlobal.Y2026.Req77HomeLoan14B.evaluate [] (b7hh [60000, 40001] [5, 8] "homeLoanInterest" 2500)) == [0, 0]
#guard b7int (CyGlobal.Y2026.Req77HomeLoan14B.evaluate [] (b7hh [100000, 50000] [5, 8, 12] "homeLoanInterest" 2500)) == [200000, 200000]
#guard b7int (CyGlobal.Y2026.Req77HomeLoan14B.evaluate [] (b7hh [100000, 50001] [5, 8, 12] "homeLoanInterest" 2500)) == [0, 0]
#guard b7int (CyGlobal.Y2026.Req77HomeLoan14B.evaluate [] (b7hh [120000, 80000] [2, 5, 8, 12, 15] "homeLoanInterest" 2500)) == [200000, 200000]
#guard b7int (CyGlobal.Y2026.Req77HomeLoan14B.evaluate [] (b7hh [120000, 80001] [2, 5, 8, 12, 15] "homeLoanInterest" 2500)) == [0, 0]
end B7HomeLoan
-- B7 statute tests: end
