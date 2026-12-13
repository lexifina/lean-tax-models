import AtGlobal.Y2026.Pit.Tax
import AtTax.Household
import TaxKernel.Keys
import TaxKernel.KeyRead

-- Copied from the vendored 1.x `AtTax/Household.lean` by y2026/tools/pit_copy.py (namespace AtTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# Austria 2025: the household (contract `HouseholdLine` → `Out`)

* Taxpayers: each adult is assessed alone. Investment income (household totals) is split equally (contract);
  interest is taken as bank interest (§ 27a Abs. 1 Z 1, 25 %), dividends and capital gains as listed shares (27,5 %).
* Wages are paid in 14 instalments by default (12 laufende + 13th/14th as sonstige Bezüge, as the OECD assumes);
  `--payments=12|13|14` or the household field `"atPayments"` changes that.
* A couple (§ 106 Abs. 3, § 33 Abs. 4 Z 1–2): married, `"cohabiting": true`, or two unmarried adults in one
  household with at least one qualifying child (§ 106 Abs. 1) unless `"cohabiting": false` or an explicit unpartnered
  sole-parent / maintenance attestation is supplied. Two other adults are two separate taxpayers.
* Children: Familienbeihilfe for every child under 18 (FLAG § 2 Abs. 1 lit. a); 18-23 only with the household
  field `"atChildrenInEducation": true` (lit. b, not checked further). Kinderabsetzbetrag with each.
* Familienbonus Plus (§ 33 Abs. 3a Z 3): a couple may claim each child's amount on one partner or half each; the
  model tries every allocation and keeps the cheapest (`--fbp=a1|a2|half` fixes it).
* Familienbeihilfe recipient (for § 33 Abs. 7 lit. b): under FLAG 1967 § 2a Abs. 2 the priority parent may waive
  priority in favour of the other parent ("kann der Elternteil, der einen vorrangigen Anspruch hat, zugunsten des
  anderen Elternteiles verzichten"); when both spouses are active and no claimant is specified, select the active
  partner with lower pre-credit tariff tax t1 (ties keep adult 2).
Options: `--oecd` (OECD convention for the age band of the 6-year-old child, FINDINGS F2), `--kmb-literal`
(literal reading of § 33 Abs. 7; default is the BMF's per-child reading, FINDINGS), `--payments=N`, `--fbp=…`.
-/

namespace AtTax26
open TaxKernel

/-- L057 (reviewer D5 2026-12-12): the Familienbonus Plus allocation fixed by `--fbp=a1|a2|half` (EStG § 33 Abs. 3a Z 3);
was a String compared in the rules. `auto` (the default) tries every allocation; any other text is `other`, which fixes
no allocation (as `auto`, except where `auto` itself is tested, as before). -/
inductive FbpAlloc where
  | auto | a1 | a2 | half | other (text : String)
  deriving Repr, BEq, Inhabited
def FbpAlloc.ofString : String → FbpAlloc
  | "auto" => .auto | "a1" => .a1 | "a2" => .a2 | "half" => .half | s => .other s

structure Opts where
  oecd : Bool := false
  kmbLiteral : Bool := false
  payments : Option Int := none
  fbp : FbpAlloc := .auto
  withholding : Bool := false
  aprilAt6 : Bool := false
  noGfb : Bool := false
  noVfb : Bool := false
  noRegel : Bool := false
  /-- Explicit application of EStG § 27a Abs. 5 to each adult. -/
  regel : Bool := false
  /-- `--eurostat`: Eurostat earn_net ESMS 3.4 (sha256 89ab2734..., `tests/data/_methodology/earn_net_esms.htm`) -/
  eurostat : Bool := false
  deriving Repr, Inhabited

def parseOpts (args : List String) : Opts :=
  args.foldl (fun o a =>
    if a == "--oecd" then { o with oecd := true }
    else if a == "--eurostat" then { o with eurostat := true }
    else if a == "--no-gfb" then { o with noGfb := true }
    else if a == "--no-vfb" then { o with noVfb := true }
    else if a == "--no-regel" then { o with noRegel := true }
    else if a == "--regel" then { o with regel := true }
    else if a == "--bmf-pension-april" then { o with aprilAt6 := true }
    else if a == "--withholding" then { o with withholding := true }
    else if a == "--kmb-literal" then { o with kmbLiteral := true }
    else if a.startsWith "--payments=" then { o with payments := (a.drop 11).toString.toInt? }
    else if a.startsWith "--fbp=" then { o with fbp := FbpAlloc.ofString (a.drop 6).toString }
    else o) {}

/-- Children for whom Familienbeihilfe (and so the Kinderabsetzbetrag, § 106 Abs. 1) is paid. -/
def fbChildren (c : HouseholdLine) : List Nat :=
  let edu := (c.bool? "atChildrenInEducation").getD false
  (c.children.map (·.age)).filter fun a => a < 18 ∨ (edu ∧ a < 24)

/-- FLAG § 8 Abs. 2, 3, 8; § 9; EStG § 33 Abs. 3: Familienbeihilfe + Geschwisterstaffel + Schulstartgeld +
Mehrkindzuschlag + Kinderabsetzbetrag for the year (cents). `oecd`: a child aged 3-9 gets the amount from age 10. -/
def familyBenefits (ages : List Nat) (oecd : Bool) (familyEinkommen : Int) (y : YP := yp2025) (eurostat : Bool := false) :
    Int :=
  let n := ages.length
  let fb := sumInts (ages.map fun a =>
    -- `eurostat` (ESMS 3.4): "dependent children aged between 6 and 11 years ... If the amounts vary within this age
    -- range, the most generous are used": a child aged 6-11 gets the largest FLAG § 8 Abs. 2 amount over ages 6-11
    if eurostat ∧ 6 ≤ a ∧ a ≤ 11 then 12 * ([6, 7, 8, 9, 10, 11].map (fbByAgeY y)).foldl max 0
    else 12 * fbByAgeY y (if oecd ∧ 3 ≤ a ∧ a < 10 then 10 else a))
  let gs := 12 * (n : Int) * geschwisterY y n
  let ss := y.schulstart * ((ages.filter fun a => 6 ≤ a ∧ a ≤ 15).length : Int)
  let mkz := if n ≥ 3 ∧ familyEinkommen ≤ mkzLimit then 12 * y.mkzMonth * ((n : Int) - 2) else 0
  let kab := 12 * y.kabMonth * (n : Int)
  -- FLAG § 8 Abs. 10: one-off amount per child (August 2022)
  let oneOff := y.fbOneOff * (n : Int)
  fb + gs + ss + mkz + kab + oneOff

/-- Familienbonus Plus per child and year (§ 33 Abs. 3a Z 1; for 2022 § 124b Z 392:
"§ 33 Abs. 3a Z 1 in der Fassung des Bundesgesetzes BGBl. I Nr. 10/2022 ist für Kalendermonate ab Jänner 2022 anzuwenden"). -/
def fbpYear (age : Nat) (y : YP := yp2025) : Int :=
  if age < 18 then 12 * y.fbpU18 else 12 * y.fbp18

/-- All allocations of the children's Familienbonus between two partners: each child to the first (0), the
second (1) or half each (2) (§ 33 Abs. 3a Z 3 lit. a). Returns (amount on partner 1, amount on partner 2). -/
def fbpAllocations : List Int → List (Int × Int)
  | [] => [(0, 0)]
  | a :: rest =>
    (fbpAllocations rest).flatMap fun (x, y) =>
      [(x + a, y), (x, y + a), (x + a / 2, y + (a - a / 2))]

def viennaWbfYearOk (household : Lean.Json) : Bool :=
  match household.getObjVal? TaxKernel.K.«year».name with
  | .error _ => true
  | .ok _ => AtTax.wholeNumberOrAbsent household "year" && TaxKernel.K.«year».int household == 2026

/-- WBFG 2018 §§ 1–2 and Wiener Tarif § 1(1): the dated fact confirms a covered, non-excluded
ordinary ÖGK employment at the sole fixed Vienna workplace, with pay equal to its final health base. -/
def viennaWbfEligible (household adult : Lean.Json) (payments : Int) : Bool :=
  viennaWbfYearOk household && payments == 12 && TaxKernel.K.«atPayments».int household == 12 &&
    AtTax.wholeNumberOrAbsent household "atPayments" &&
    adult.getObjValD TaxKernel.K.«atViennaSoleEmployeeFullYear».name == Lean.Json.bool true &&
    TaxKernel.K.«atWbfViennaOegkCoveredYear».int adult == 2026 &&
    ["atWbfViennaOegkCoveredYear", "wages"].all (AtTax.wholeNumberOrAbsent adult) &&
    divR .halfUp (100 * TaxKernel.K.«wages».int adult) 12 > yp2026.geringfuegig && AtTax.deferralUnmixed adult

/-- gfr1b (2026-11-30): EStG 1988 (RIS, Fassung 1 July 2025, note "gemäß BGBl. II Nr. 191/2025 für 2026: 11 077 €").
§ 102 Abs. 1: a beschränkt Steuerpflichtiger (§ 1 Abs. 3) is assessed on income with no withholding (Z 1: rent, business
income), and his wages with it when that other income exceeds 730 EUR (Z 2 lit. b); wages alone bear the § 70 Abs. 2
Z 1 Lohnsteuer as a final tax (an assessment only on application, Z 3), which for a single person without children is
the resident's. § 102 Abs. 3: "dem Einkommen ein Betrag von 10 888 Euro (2026: 11 077 €) hinzuzurechnen". § 1 Abs. 4:
nationals of an EU or EEA state with at least 90 % of their income taxed in Austria are treated as unbeschränkt
steuerpflichtig on application (all income this model reads is Austrian, so an EU/EEA `nationality`, or `national`
true, keeps the resident's tax). Input: `resident` or `taxResident` false. Not read: the Absetzbeträge that § 70 Abs. 2
Z 1 leaves out (AVAB, AEAB, Familienbonus), an assessment of other income of at most 730 EUR, and KESt on a
non-resident's interest. -/
def nrAddOf (c : HouseholdLine) (i : Nat) (hasWage : Bool) (otherCents : Int) : Int :=
  let raw := ((TaxKernel.K.«adults».arr c.raw).toList).getD i Lean.Json.null
  let nr := (raw.getObjValAs? Bool "resident").toOption == some false ||
    (raw.getObjValAs? Bool "taxResident").toOption == some false
  let nat := ((raw.getObjValAs? String "nationality").toOption.getD "").toUpper
  let eea := (raw.getObjValAs? Bool "national").toOption == some true ||
    ["AT", "BE", "BG", "HR", "CY", "CZ", "DK", "EE", "FI", "FR", "DE", "GR", "EL", "HU", "IE", "IT", "LV", "LT", "LU",
     "MT", "NL", "PL", "PT", "RO", "SK", "SI", "ES", "SE", "IS", "LI", "NO"].contains nat
  if !nr || eea || otherCents ≤ 0 || (hasWage && otherCents ≤ 73000) then 0
  else if c.year == 2026 then 1107700 else if c.year == 2025 then 1088800 else 0

def personsOf (c : HouseholdLine) (o : Opts) : List PersonIn :=
  let pay := (o.payments.getD ((c.int? "atPayments").getD 14))
  let pay := clamp 12 14 pay
  let n := c.adults.length
  let inv1 := fun (x : Int) => if n ≥ 2 then half1 x else x
  let inv2 := fun (x : Int) => if n ≥ 2 then half2 x else 0
  c.adults.zipIdx.map fun (a, i) =>
    let sel := fun (x : Int) => if i = 0 then inv1 x else if i = 1 then inv2 x else 0
    { age := a.age, wagePay := divR .halfUp (100 * a.wages) pay, payments := pay,
      viennaWbf := c.year == 2026 && viennaWbfEligible c.raw
        (((TaxKernel.K.«adults».arr c.raw).toList).getD i Lean.Json.null) (o.payments.getD pay),
      avAge63FullYear := (c.year == 2025 || c.year == 2026) && a.age == 63 &&
        boolField (((TaxKernel.K.«adults».arr c.raw).toList).getD i Lean.Json.null) "atAvAge63FullYearExempt" &&
        intField (((TaxKernel.K.«adults».arr c.raw).toList).getD i Lean.Json.null) "atAvAge63BirthdayMonth" == 0, -- AlVG Art. I § 1(2)(e)
      avAge63BirthdayMonth :=
        let raw := ((TaxKernel.K.«adults».arr c.raw).toList).getD i Lean.Json.null
        if AtTax.avAge63BirthdayEligible c.year pay c.raw raw then TaxKernel.K.«atAvAge63BirthdayMonth».int raw else 0,
      avAge63SpecialMonth1 := intField (((TaxKernel.K.«adults».arr c.raw).toList).getD i Lean.Json.null) "atAvAge63SpecialMonth1",
      avAge63SpecialMonth2 := intField (((TaxKernel.K.«adults».arr c.raw).toList).getD i Lean.Json.null) "atAvAge63SpecialMonth2",
      combinedAnnualWages :=
        let raw := ((TaxKernel.K.«adults».arr c.raw).toList).getD i Lean.Json.null
        AtTax.combinedEmploymentBase? c.year o.payments c.raw raw (ypOf c.year).hbglMonth,
      -- § 51 Abs. 7: the person explicitly confirms every regular payment month qualifies.
      deferredPensionYear := boolField (((TaxKernel.K.«adults».arr c.raw).toList).getD i Lean.Json.null) "atPensionDeferralFullYear" &&
        AtTax.deferralUnmixed (((TaxKernel.K.«adults».arr c.raw).toList).getD i Lean.Json.null) &&
        (c.int? "atPayments").isSome && (c.int? "atPayments").getD 14 == pay &&
        (pay == 12 || boolField (((TaxKernel.K.«adults».arr c.raw).toList).getD i Lean.Json.null)
          "atPensionDeferralSpecialPaymentsConfirmed") && -- ASVG § 54 Abs. 3
        (100 * a.wages ≤ pay * (ypOf c.year).hbglMonth ||
          boolField (((TaxKernel.K.«adults».arr c.raw).toList).getD i Lean.Json.null)
            "atPensionDeferralSingleEmploymentConfirmed"), -- ASVG §§ 45, 54
      pensionPay := divR .halfUp (100 * a.pension) 14, self := 100 * a.selfEmployment,
      -- Internal farm-PIT base populated by the global household-concept layer (EStG § 21).
      farm :=
        let raw := ((TaxKernel.K.«adults».arr c.raw).toList).getD i Lean.Json.null
        let gross := 100 * TaxKernel.K.«atFarmPitAmount».int raw
        if gross == 0 then 0 else gross - (AtTax.farmOverlapUv? c.year o.payments c.raw raw (ypOf c.year).hbglMonth).getD 0,
      rental := AtTax.rentalShareCents c i (sel c.rentalIncome), interest := 100 * sel c.interest,
      other27 := 100 * sel (max 0 (c.dividends + c.capitalGains)), charitable := 100 * sel c.charitable,
      aprilAt6 := o.aprilAt6, noGfb := o.noGfb, noVfb := o.noVfb,
      nrAdd := nrAddOf c i (a.wages > 0 || a.pension > 0)
        (AtTax.rentalShareCents c i (sel c.rentalIncome) + 100 * a.selfEmployment),
      -- EStG § 27a Abs. 5: a person must apply; otherwise use § 27a Abs. 1 rates.
      noRegel := o.noRegel || !(o.regel || boolField (((TaxKernel.K.«adults».arr c.raw).toList).getD i Lean.Json.null) "atRegelbesteuerung"), year := c.year }

/-- Has income from § 2 Abs. 3 Z 1-4 (the 30-day condition of § 33 Abs. 7; assumed met when there is any). -/
def active (p : PersonIn) : Bool := p.wagePay > 0 ∨ p.pensionPay > 0 ∨ p.self ≠ 0 ∨ p.farm ≠ 0

/-- EStG 1988 § 33 Abs. 7 (BGBl. I Nr. 97/2025; BGBl. I Nr. 62/2026) and FLAG 1967 § 2a Abs. 1–2:
who receives the Kindermehrbetrag (at most one taxpayer). Eligibility threshold: "unter 700 Euro"
(`literal`) or 700 € per child (BMF: "Einkommensteuer unter 1.400 Euro" for two children). Lit. a: the taxpayer with
the AVAB/AEAB; lit. b: both partners below the threshold, then "nur der Familienbeihilfeberechtigte". Because
FLAG 1967 § 2a Abs. 2 allows the priority parent to waive priority in favour of the other parent and adult order in
the input carries no statutory priority, when both spouses are active select the partner with lower tariff tax `t1`
(higher Kindermehrbetrag; ties keep adult 2). -/
def kmbRecipient (literal : Bool) (nKids : Nat) (couple av1 av2 : Bool) (t1a t1b : Int) (act1 act2 : Bool)
    (y : YP := yp2025) : Option Nat :=
  let thr := if literal then y.kmbPerChild else y.kmbPerChild * (nKids : Int)
  if nKids = 0 then none
  else if av1 ∧ t1a < thr ∧ act1 then some 0
  else if av2 ∧ t1b < thr ∧ act2 then some 1
  else if couple ∧ t1a < thr ∧ t1b < thr then
    if act1 ∧ act2 then (if t1a < t1b then some 0 else some 1)
    else if act2 then some 1 else if act1 then some 0 else none
  else none

structure HhResult where
  taxes : List PTax
  bases : List Base
  unconfirmedAvCents : Int
  regel : List Bool
  fbpAlloc : Int × Int
  benefits : Int
  deriving Inhabited

/-- EStG 1988 § 106 Abs. 3, § 33 Abs. 4 Z 1–2: "(Ehe-)Partner ist eine Person, mit der der Steuerpflichtige
verheiratet ist oder mit mindestens einem Kind (Abs. 1) in einer Lebensgemeinschaft lebt."
Two adults in one household record with at least one qualifying child (§ 106 Abs. 1) are partners unless
`"cohabiting": false` is supplied or an explicit unpartnered sole-parent / maintenance attestation states
they do not live in a partnership. -/
def isPartnerCouple (c : HouseholdLine) : Bool :=
  c.adults.length == 2 &&
    (c.married ||
      match c.bool? "cohabiting" with
      | some b => b
      | none =>
        (fbChildren c).length > 0 &&
          !((c.bool? "atSecondAdultSoleParentClaimant").getD false) &&
          !((c.bool? "atSecondAdultMaintenanceEligible").getD false))

/-- EStG § 33 Abs. 3a and Abs. 4 Z 2: this explicit fact attests that
adult 2 is the eligible sole parent and claimant for all represented children. -/
def secondAdultSoleClaimant (c : HouseholdLine) (o : Opts) (couple : Bool) : Bool :=
  !couple && c.adults.length == 2 &&
    (c.bool? "atSecondAdultSoleParentClaimant").getD false &&
    (o.fbp == FbpAlloc.auto || o.fbp == FbpAlloc.a2)

/-- EStG § 33 Abs. 3a Z 3 lit. b: adult 2's eligibility for the maintenance
credit and the selected Familienbonus allocation must be explicitly attested. -/
def secondAdultMaintenanceEligible (c : HouseholdLine) (couple : Bool) : Bool :=
  !couple && c.adults.length == 2 &&
    (c.bool? "atSecondAdultMaintenanceEligible").getD false &&
    !((c.bool? "atSecondAdultSoleParentClaimant").getD false)

/-- EStG § 33 Abs. 4 Z 3: 12 months for one explicitly confirmed first and
only maintained child. Other years, children and periods remain uncomputed. -/
def requestedMaintenanceCredit (c : HouseholdLine) (couple : Bool) : Int :=
  if (c.year == 2025 || c.year == 2026) && secondAdultMaintenanceEligible c couple &&
      (c.bool? "atMaintenanceFirstChildOnly").getD false &&
      c.children.length == 1 && (fbChildren c).length == 1 then
    if c.year == 2025 then 44400 else 45600
  else 0

/-- Taxes of all adults for one Familienbonus allocation. -/
def evalAlloc (c : HouseholdLine) (o : Opts) (ps : List PersonIn) (couple : Bool) (nKids : Nat) (alloc : Int × Int) :
    List (PTax × Base × Bool) :=
  let y := ypOf c.year
  -- § 27a Abs. 5: use each person's applied method when computing related income limits.
  let b0s := ps.map fun p => base p (!p.noRegel)
  let eink := b0s.map (·.einkuenfte)
  let t1s := b0s.map fun b => tariffTax b.einkommen y
  let e1 := eink.headD 0
  let e2 := eink[1]?.getD 0
  -- § 33 Abs. 4 Z 1: Alleinverdiener (couple, ≥ 1 child, partner's Einkünfte ≤ 7 284 €; both → the higher earner)
  let q1 := couple ∧ nKids > 0 ∧ e2 ≤ y.avabPartnerLimit
  let q2 := couple ∧ nKids > 0 ∧ e1 ≤ y.avabPartnerLimit
  let av1 := q1 ∧ (¬ q2 ∨ e1 ≥ e2)
  let av2 := q2 ∧ ¬ av1
  -- EStG § 33 Abs. 4 Z 2: an attested sole-parent claimant may be adult 2.
  let ae2 := ¬ couple ∧ nKids > 0 ∧ secondAdultSoleClaimant c o couple
  let ae1 := ¬ couple ∧ nKids > 0 ∧ ¬ ae2
  let avab := fun (i : Nat) =>
    if (i = 0 ∧ (av1 ∨ ae1)) ∨ (i = 1 ∧ (av2 ∨ ae2)) then avabAmountY y nKids else 0
  -- § 33 Abs. 6 Z 1: erhöhter PAB (married, partner's Einkünfte ≤ 2 673 €, no AVAB)
  let pabH := fun (i : Nat) =>
    c.married ∧ c.adults.length = 2 ∧ avab i = 0 ∧ (if i = 0 then e2 else e1) ≤ y.pabPartnerLimit
  -- § 33 Abs. 7: Kindermehrbetrag, to one taxpayer
  let t1a := t1s.headD 0
  let t1b := t1s[1]?.getD 0
  let p1 := ps.headD {}
  let p2 := ps[1]?.getD {}
  let kmbTo := kmbRecipient o.kmbLiteral nKids couple (avab 0 > 0) (avab 1 > 0) t1a t1b (active p1) (active p2) y
  ps.zipIdx.map fun (p, i) =>
    let fbp := if i = 0 then alloc.1 else if i = 1 then alloc.2 else 0
    let kmb := if kmbTo = some i then kmbAmount nKids (t1s[i]?.getD 0) (!o.kmbLiteral) y else 0
    let maintenance := if i == 1 then requestedMaintenanceCredit c couple else 0
    bestTax p { fbp, avab := avab i, maintenance, pabHigh := pabH i, kmb := if o.withholding then 0 else kmb, wh := o.withholding }

/-- Klimabonusgesetz §§ 2, 3 and 8: the caller attests each represented
person's 2022 residence and lawful-stay conditions, child payment recipient,
and no taxable adult inflation surcharge. Children have not turned 18 in 2022. -/
def climate2022Eligible (c : HouseholdLine) : Bool :=
  c.year == 2022 && (c.bool? "atClimate2022AllMembersEligible").getD false &&
    !c.adults.isEmpty && c.adults.all (fun a => a.age ≥ 18) &&
    c.children.all (fun ch => ch.age < 18) &&
    (TaxKernel.K.«adults».arr c.raw).toList.all (fun a => TaxKernel.K.«age».int a (-1) ≥ 18) &&
    (TaxKernel.K.«children».arr c.raw).toList.all (fun ch =>
      0 ≤ TaxKernel.K.«age».int ch (-1) && TaxKernel.K.«age».int ch (-1) < 18) -- Klimabonusgesetz §§ 3, 8

/-- Klimabonusgesetz § 3 and § 8: 2022 EUR 500 per adult and EUR 250 per
eligible under-18 child, including the untaxed inflation supplement. -/
def climate2022Benefits (c : HouseholdLine) : Int :=
  if climate2022Eligible c then 50000 * (c.adults.length : Int) + 25000 * (c.children.length : Int) else 0

/-- FLAG § 9a Abs. 1: the supplied amount is the legally relevant preceding-year
taxable income of the eligible parent and any partner counted by that provision. -/
def mkzPriorConfirmed (c : HouseholdLine) : Bool :=
  (c.year == 2025 || c.year == 2026) &&
    (c.bool? "atMehrkindzuschlagPriorIncomeConfirmed").getD false &&
    (c.int? "atMehrkindzuschlagPriorIncome").isSome

def mkzIncome (c : HouseholdLine) (current : Int) : Int :=
  if mkzPriorConfirmed c then 100 * ((c.int? "atMehrkindzuschlagPriorIncome").getD 0) else current

def household (c : HouseholdLine) (o : Opts) : HhResult :=
  let y := ypOf c.year
  let ps := personsOf c o
  let couple := isPartnerCouple c
  let kids := fbChildren c
  let nKids := kids.length
  let fbps := kids.map (fbpYear · y)
  let total := sumInts fbps
  let allocs : List (Int × Int) :=
    if ¬ couple then
      if secondAdultSoleClaimant c o couple then [(0, total)]
      else if secondAdultMaintenanceEligible c couple && o.fbp == FbpAlloc.a2 then [(0, total)]
      else if secondAdultMaintenanceEligible c couple && o.fbp == FbpAlloc.half then [(total - total / 2, total / 2)]
      else [(total, 0)]
    else if o.fbp == FbpAlloc.a1 then [(total, 0)]
    else if o.fbp == FbpAlloc.a2 then [(0, total)]
    else if o.fbp == FbpAlloc.half then [(total - total / 2, total / 2)]
    else if nKids ≤ 6 then fbpAllocations fbps else [(total - total / 2, total / 2)]
  let scored := allocs.map fun al =>
    let r := evalAlloc c o ps couple nKids al
    (sumInts (r.map (·.1.total)), al, r)
  let best := scored.foldl (fun acc x => if x.1 < acc.1 then x else acc) (scored.headD (0, (0, 0), []))
  let r := best.2.2
  let famE := sumInts (r.map fun x => x.2.1.einkommen)
  -- FLAG § 9a: use the confirmed preceding-year statutory income when supplied.
  { taxes := r.map (·.1), bases := r.map (·.2.1), regel := r.map (·.2.2), fbpAlloc := best.2.1,
    unconfirmedAvCents := sumInts ((ps.zip r).map fun (person, assessment) =>
      let assessed := assessment.2.1
      AtTax.unconfirmedEmployeeAv c.year person.age person.avAge63FullYear person.avAge63BirthdayMonth
        assessed.sv.av assessed.svSZ.av),
    benefits := familyBenefits kids o.oecd (mkzIncome c famE) y o.eurostat + climate2022Benefits c }

def toEur (cents : Int) : Int := divR .halfUp cents 100

def out (o : Opts) (c : HouseholdLine) : Out :=
  let h := household c o
  let it := sumInts (h.taxes.map (·.total))
  let ss := sumInts (h.bases.map fun b => b.sv.total + b.svSZ.total + b.kvPenL + b.kvPenSZ + b.gsvgC)
    + sumInts ((TaxKernel.K.«adults».arr c.raw).toList.filterMap fun adult => AtTax.farmOverlapUv? c.year o.payments c.raw adult (ypOf c.year).hbglMonth)
  let cgtc := sumInts (h.bases.map fun b => b.einkommen + b.szB)
  let cgitletc := sumInts (h.taxes.map fun t => t.t1 + t.sz)
  let un : List String :=
    ["Pendlerpauschale/Pendlereuro, Unterhaltsabsetzbetrag outside the confirmed single-child full-year scope, Kirchenbeitrag, außergewöhnliche Belastungen, investment-related Gewinnfreibetrag, Selbständigenvorsorge (BMSVG 1,53 %) not modelled",
     "pensionContributions: no deduction in Austrian law since 2021 for private pension saving (ignored)"] ++
    -- L057 (reviewer D6 2026-12-12): an option value outside the declared list is reported, not silently matched
    (match o.fbp with
      | .other s => [s!"--fbp={s} is not one of auto / a1 / a2 / half: no allocation fixed (every allocation tried)"]
      | _ => []) ++
    (if h.unconfirmedAvCents > 0 then [AtTax.avTimingNotice] else []) ++
    (if (c.bool? "atSecondAdultSoleParentClaimant").getD false &&
        !(secondAdultSoleClaimant c o (isPartnerCouple c)) then
      ["EStG § 33: supplied adult-2 sole-parent claimant outside the two-adult, unpartnered, non-conflicting allocation scope is not computed"] else []) ++
    (if (c.bool? "atSecondAdultMaintenanceEligible").getD false then
      if secondAdultMaintenanceEligible c (isPartnerCouple c) then
        if (h.taxes[1]?.getD default).maintenance > 0 then [] else
          ["EStG § 33 Abs. 4 Z 3: maintenance credit outside the confirmed one-child, full-year, sufficient ordinary-tax assessment scope is not computed"]
      else ["EStG § 33 Abs. 3a Z 3: supplied adult-2 maintenance eligibility outside the two-adult, unpartnered, non-conflicting scope is not computed"]
      else []) ++
    (if c.adults.length == 2 && !(isPartnerCouple c) &&
        (o.fbp == FbpAlloc.a2 || o.fbp == FbpAlloc.half) &&
        !(secondAdultSoleClaimant c o false) && !(secondAdultMaintenanceEligible c false) then
      ["EStG § 33 Abs. 3a Z 3: requested second-adult allocation needs eligibility facts and is not computed"] else []) ++
    (if c.year == 2022 && !(climate2022Eligible c) then
      ["Klimabonusgesetz §§ 2, 3, 8: 2022 climate and inflation payments need per-person residence, eligibility and nontaxability facts and are not computed"] else []) ++
    (if (c.bool? "atClimate2022AllMembersEligible").getD false && !(climate2022Eligible c) then
      ["Klimabonusgesetz §§ 2, 3, 8: confirmed 2022 all-members payment is outside the supported year or adult/child age scope"] else []) ++
    (if (fbChildren c).length ≥ 3 && !(mkzPriorConfirmed c) then
      ["FLAG § 9a: preceding-year eligible-parent and qualifying-partner income is absent; current-year household income is an approximation"] else []) ++
    (if (c.bool? "atMehrkindzuschlagPriorIncomeConfirmed").getD false && !(mkzPriorConfirmed c) then
      ["FLAG § 9a: confirmed prior income is missing or outside the supported 2025/2026 years"] else []) ++
    (if o.eurostat then ["--eurostat (Eurostat earn_net ESMS 3.4): a child aged 6-11 gets the most generous Familienbeihilfe of ages 6-11 (the amount from age 10); the Schulstartgeld is the same for ages 6-15; no 2025 EStG/ASVG/AMPFG parameter changes within the year, so the start-of-year rule changes nothing in 2025" ++ (if c.year < 2025 then "; for tax years before 2025 within-year changes (e.g. the 2022 tariff of § 124b Z 390) are not re-timed to 1 January" else "")] else []) ++
    -- Y2026 (builder 2)
    (if c.year = 2026 then ["tax year 2026: EStG § 33, § 41 Abs. 4, § 67 Abs. 1 and ASVG Höchstbeitragsgrundlage 2026, AMPFG § 2a AV income bands 2026; GSVG § 48 maximum and ASVG § 74 Abs. 1 Z 1 accident contribution use BGBl. II Nr. 263/2025; FLAG amounts and Kinderabsetzbetrag are the 2025 values (2026 not read or frozen)"] else []) ++
    (if c.year < 2025 then
      ["tax year " ++ toString c.year ++ ": EStG, ASVG/AMPFG and FLAG amounts of that year (improve-central round 4); GSVG § 27 KV 6,8 % / PV 18,5 %, AKG § 61 Abs. 2 (at most 0,5 %), EStG § 27a Abs. 1 KESt 25 % / 27,5 % and the § 18 Abs. 1 Z 7 Spenden cap (10 %) read in the RIS versions of 2022-09-01, 2023-07-01 and 2024-07-01: the same as 2025 (round 5); the Wohnbauförderung rate is Land law (WBFG 2018 § 2 Abs. 2), taken as 0,5 % as for 2025"] ++
      (if c.year = 2022 then
       ["2022: the Teuerungsabsetzbetrag for pensioners (§ 124b Z 407 lit. b) is 0 for every statutory pensioner the contract represents: it is excluded for those who received the § 772a ASVG Einmalzahlung (monthly Gesamtpensionseinkommen up to 2 250 EUR) and ends at 25 500 EUR of annual laufende Pensionseinkünfte (12 x 2 250 = 27 000 is above it); Klimabonus and other transfers outside EStG/FLAG not in the contract"] else [])
     else [])
  Out.make c "AT" "EUR" (toEur it) (employeeSocial := toEur ss) (benefits := toEur h.benefits)
    (detail := [Out.d "CGTC" (toEur cgtc), Out.d "CGITLETC" (toEur cgitletc),
      Out.d "taxCents" it, Out.d "socialCents" ss, Out.d "benefitsCents" h.benefits,
      Out.d "taxableIncome" (toEur (sumInts (h.bases.map (·.einkommen)))),
      Out.d "tariffTax" (toEur (sumInts (h.taxes.map (·.t1)))),
      Out.d "sonstigeBezuegeTax" (toEur (sumInts (h.taxes.map (·.sz)))),
      Out.d "familienbonusUsed" (toEur (sumInts (h.taxes.map (·.fbpUsed)))),
      Out.d "fbpOnAdult1" (toEur h.fbpAlloc.1), Out.d "fbpOnAdult2" (toEur h.fbpAlloc.2),
      Out.d "verkehrsabsetzbetrag" (toEur (sumInts (h.taxes.map (·.vabC)))),
      Out.d "pensionistenabsetzbetrag" (toEur (sumInts (h.taxes.map (·.pabC)))),
      Out.d "teuerungsabsetzbetrag" (toEur (sumInts (h.taxes.map (·.tab)))),
      Out.d "alleinverdienerErzieher" (toEur (sumInts (h.taxes.map (·.avab)))),
      Out.d "unterhaltsabsetzbetrag" (toEur (sumInts (h.taxes.map (·.maintenance)))),
      Out.d "kindermehrbetrag" (toEur (sumInts (h.taxes.map (·.kmb)))),
      Out.d "kest" (toEur (sumInts (h.taxes.map (·.kest)))),
      Out.d "t1Adult1" (toEur ((h.taxes.headD default).t1)),
      Out.d "taxAdult1" (toEur ((h.taxes.headD default).total)),
      Out.d "taxAdult2" (toEur ((h.taxes[1]?.getD default).total)),
      Out.dBool "regelbesteuerung" (h.regel.any id)] ++
      (if h.unconfirmedAvCents > 0 then [Out.d "unconfirmedEmployeeAvCents" h.unconfirmedAvCents] else []))
    (unsupported := un)

def country : Country :=
  { code := "AT", name := "Austria (federal; no local income tax)", currency := "EUR", year := "2025",
    compute := out {}, computeWith := fun args => out (parseOpts args) }

end AtTax26

-- B6 statute tests: begin (euro cents, 2026; expected values from the anchored amount (AtGlobal/Anchors.lean) and the quoted EStG provisions; not the model's output)
/- EStG 1988 § 102 Abs. 3 (2026): for a person with limited tax liability "dem Einkommen ein Betrag von 11 077 Euro
   hinzuzurechnen"; § 1 Abs. 4: EU / EEA nationals may be treated as residents (no addition). Business income 10 000 EUR:
   non-resident 1 107 700; resident 0; non-resident German national 0; non-resident with wages and other income of at
   most 730 EUR (assessed only above it): 0. -/
-- provenance: statute (EStG 1988 § 102 Abs. 3 11 077 EUR (2026), via anchor anchor_AtTax26_nrAddOf_2026; § 1 Abs. 4)
#guard (AtTax26.personsOf { id := "a", year := 2026, adults := [{ selfEmployment := 10000 }], raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("resident", Lean.Json.bool false)]])] } {}).map (·.nrAdd) == [1107700]
#guard (AtTax26.personsOf { id := "a", year := 2026, adults := [{ selfEmployment := 10000 }] } {}).map (·.nrAdd) == [0]
#guard (AtTax26.personsOf { id := "a", year := 2026, adults := [{ selfEmployment := 10000 }], raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("resident", Lean.Json.bool false), ("nationality", Lean.Json.str "DE")]])] } {}).map (·.nrAdd) == [0]
#guard (AtTax26.personsOf { id := "a", year := 2026, adults := [{ wages := 30000, selfEmployment := 730 }], raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("resident", Lean.Json.bool false)]])] } {}).map (·.nrAdd) == [0]
-- B6 statute tests: end
