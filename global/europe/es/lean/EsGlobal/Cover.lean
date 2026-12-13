import EsGlobal.Pit
import EsGlobal.Corporate
import EsGlobal.CxxConcepts
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Spain: optional inputs read by the 2025 model and the 2026 key (absent by default)

| Key | Provision |
|---|---|
| adult election flag plus art93EligibilityConfirmed | LIRPF art. 93 eligibility assertion; a single adult supplies both `art93GeneralTaxableIncome` and `art93SavingsTaxableIncome` for a return with income other than wages |
| adult `taxResident: false` plus `esIrnrGrossRentPensionConfirmed: true` | TRLIRNR arts. 13.1(d), (g), 15.1, 24.1, 25.1(a), (b): this non-EU/EEA nonresident is the sole recipient of all gross Spanish `rentalIncome` and one qualifying annual Spanish `pension`, without a PE, treaty relief, domestic exemption or other income. A nonrecipient nonresident spouse does not share the assessment. |
| adult `esIrnrSpanishPensionConfirmed` with `taxResident: false` | One gross annual taxable Spanish pension without PE or treaty relief. `esIrnrOrdinarySpanishWages24Confirmed` declares ordinary gross Spanish-source wages of that non-EU/EEA recipient subject to the general rate; `esIrnrSpanishDepositTreatment` attributes all household interest to that recipient as `nonresidentAccount14f` (qualifying nonresident account paid by Banco de España or a registered entity, not to a Spanish PE) or `ordinaryTaxable` (taxable Spanish deposit with no exemption or treaty reduction). An expressly nonresident spouse with no income may be present. |
| adult `esIrnrSpanishServiceBase24` | Net Spanish service base under TRLIRNR art. 24.2, without PE or treaty relief; must equal `selfEmployment`. Under art. 25.1(a), `esIrnrResidenceOutsideEuEea: true` can declare the residence class for this service base or for confirmed ordinary Spanish wages. It can also accompany a confirmed Spanish pension without changing its art. 25.1(b) scale; it does not establish the source of any receipt. |
| disposals[] fundTransfer plus qualifies_under_art94_1a | LIRPF art. 94.1(a): explicit assertion that all applicable transfer conditions are met |
| company line `entityKind` "fund" (`shareholders`) / "reit" (`undistributedProfit`) | LIS art. 29.4 a) (1 % for SICAVs and funds with at least 100 shareholders); Ley 11/2009 arts. 8-9 (SOCIMI: 0 %, 15 % on undistributed profits, Ley 11/2021) |

A special-rule line is used only when its election and eligibility inputs are explicit. Art. 93 bases are in EUR and
exclude income outside the regime; the caller performs sourcing, statutory exclusions and deductions, and sums within
each base without loss offset. Alternatively, `esArt93DomesticReceiptsConfirmed` declares the elector's complete
taxable Spanish ordinary wages, pension, property rent and ordinary interest, no eligible expenses or credits; any entrepreneurial
receipts also require `esArt93TaxableEntrepreneurReceiptsConfirmed`. The rule computes gross liability, not net settlement.
A resident spouse with no income or separate election may be present on the elector's individual assessment. In that case,
nonzero household rent or interest requires `esArt93DomesticReceiptsOwner`: the zero-based adult index of the sole legal owner.
For one nonresident individual, `esIrnrTaxableSpanishShareGainConfirmed` declares that `household.capitalGains` is
the final taxable net gain on a single Spanish-resident issuer's share sale, with no PE, EU/EEA or treaty relief,
other exemption, deferred gain or losses to apply. It is not the proceeds. Simultaneous ordinary Spanish wages
at 24% require `esIrnrOrdinarySpanishWages24Confirmed`; neither amount is repeated.
For art. 94, a transfer alone is insufficient: without a per-disposal qualification
assertion the disposal remains in the ordinary capital-gain computation and is listed as unsupported.
-/

namespace EsGlobal.Cover
open TaxKernel TaxKernel.Global Lean

def arr (j : Json) : List Json := match j with | .arr a => a.toList | _ => []
def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok .null => false | .ok _ => true | .error _ => false
def co (g : CanonGlobal) : Json := g.raw.getObjValD TaxKernel.K.«company».name
def bp (x r : Int) : Int := divR .down (x * r) BP
def adultsOf (g : CanonGlobal) : List Json := arr (g.household.raw.getObjValD TaxKernel.K.«adults».name)
def flagged (g : CanonGlobal) (f : String) : Bool := (strList (co g) "flags").contains f

def withProfit (g : CanonGlobal) (p : Int) : CanonGlobal :=
  { g with company := { g.company with profit := p }, raw := match g.raw.getObjVal? TaxKernel.K.«company».name with
    | .ok c => g.raw.setObjVal! TaxKernel.K.«company».name (c.setObjVal! TaxKernel.K.«profit».name (toJson p)) | .error _ => g.raw }


def ek (g : CanonGlobal) : String := TaxKernel.K.«entityKind».str g.raw
def regimeElected (a : Json) : Bool := TaxKernel.K.«impatriateRegime».bool a || TaxKernel.K.«inboundRegimeElected».bool a

def art93Signal (a : Json) : Bool := regimeElected a || TaxKernel.K.«art93EligibilityConfirmed».bool a

def keyed (g : CanonGlobal) : Bool :=
  (arr (g.raw.getObjValD TaxKernel.K.«disposals».name)).any (fun d => TaxKernel.K.«fundTransfer».bool d || TaxKernel.K.«qualifies_under_art94_1a».bool d)
  || (g.entity == .company && (ek g == "fund" || ek g == "reit"))

/-- art93EligibilityConfirmed is a per-adult, per-tax-year assertion of the substantive art. 93 conditions;
election remains a separate input. -/
def impatriate (a : Json) : Bool := regimeElected a && TaxKernel.K.«art93EligibilityConfirmed».bool a

def coverF (y : Nat) : Family :=
  { name := "1100/1200 optional inputs (impatriates, collective investment)", covers := [],
    run := fun args g _ =>
      if y != 2025 || g.year != y || !keyed g then [] else
      if g.entity == .company then
        let p := pos g.company.profit
        if ek g == "fund" && TaxKernel.K.«shareholders».int (co g) 0 ≥ 100 then
          [charge .cit "Impuesto sobre Sociedades (instituciones de inversión colectiva, 1 %)" p id (fun b => bp b 100)
            (statute := "LIS art. 29.4 a): 1 % for SICAVs and investment funds with at least 100 shareholders")]
        else if ek g == "reit" then
          [charge .cit "Impuesto sobre Sociedades (SOCIMI)" p (fun _ => pos (TaxKernel.K.«undistributedProfit».int (co g))) (fun b => bp b 1500)
            (statute := "Ley 11/2009 art. 9.1 (0 %), 9.4 (15 % on profits not distributed, Ley 11/2021)")]
        else []
      else [] }

def forDisposals (g : CanonGlobal) : CanonGlobal :=
  let js := arr (g.raw.getObjValD TaxKernel.K.«disposals».name)
  if js.length != g.disposals.length then g else
  { g with disposals := ((g.disposals.zip js).filter fun (_, j) =>
      !(TaxKernel.K.«fundTransfer».bool j && TaxKernel.K.«qualifies_under_art94_1a».bool j)).map (·.1) }

def art94Signal (d : Json) : Bool := TaxKernel.K.«fundTransfer».bool d || TaxKernel.K.«qualifies_under_art94_1a».bool d

def art94Qualified (d : Json) : Bool := TaxKernel.K.«fundTransfer».bool d && TaxKernel.K.«qualifies_under_art94_1a».bool d

def unsupported (y : Nat) (_args : List String) (g : CanonGlobal) : List String :=
  if y != 2025 || g.year != y then [] else
  let art94Unconfirmed := (arr (g.raw.getObjValD TaxKernel.K.«disposals».name)).any
    (fun d => art94Signal d && !art94Qualified d)
  (if art94Unconfirmed then
      ["LIRPF art. 94 reinvestment eligibility is not confirmed; the disposal remains in ordinary capital-gain computation"] else [])

def wrapFam (y : Nat) (f : Family) : Family :=
  if f.covers.contains .cit then
    { f with run := fun a g p => if g.year == y && y == 2025 && g.entity == .company &&
        (ek g == "fund" && TaxKernel.K.«shareholders».int (co g) 0 ≥ 100 || ek g == "reit")
        then (f.run a g p).filter (fun ch => ch.oecd != .cit) else f.run a g p }
  else { f with run := fun a g p =>
    if (g.year == 2025 || g.year == 2026) && keyed g then f.run a (forDisposals g) p else f.run a g p }

def wrapModel (y : Nat) (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families.map (wrapFam y) ++ [coverF y],
    unsupported := fun args g => m.unsupported args g ++ unsupported y args g }

def irnrRentPensionSignal (adult : Json) : Bool := TaxKernel.K.«esIrnrGrossRentPensionConfirmed».bool adult

private def irnrSpanishPensionSignal (adult : Json) : Bool := TaxKernel.K.«esIrnrSpanishPensionConfirmed».bool adult

def declaredNonresident (adult : Json) : Bool :=
  match adult.getObjVal? TaxKernel.K.«taxResident».name with
  | .ok (.bool false) => true
  | _ => false

private def onlyReceiptFields (record : Json) (keys : List String) : Bool :=
  match record with
  | .obj fields => fields.toList.all fun (key, value) => keys.contains key ||
      [Json.null, toJson false, toJson (0 : Int), toJson "", Json.arr #[]].contains value
  | _ => false

private def onlyHouseholdReceiptFields (g : CanonGlobal) : Bool :=
  let householdKind := TaxKernel.K.«kind».str g.raw == "household" && TaxKernel.K.«entity».str g.raw == "household"
  onlyReceiptFields g.raw (["schema", "year", "entity", "id", "country", "household", "region"] ++
    (if householdKind then ["kind"] else []))

def irnrRentPensionBases (g : CanonGlobal) : Option (Int × Int) := do
  if !(g.year == 2025 || g.year == 2026) || g.entity == .company || !g.household.children.isEmpty then none else
  let ([adult], others) := (adultsOf g).partition irnrRentPensionSignal | none -- TRLIRNR art. 15.1: «de forma separada por cada devengo».
  if !declaredNonresident adult || TaxKernel.K.«art93EligibilityConfirmed».bool adult then none else
  let household := g.household.raw
  if !others.isEmpty then
    let [spouse] := others | none
    let identity := ["id", "age", "taxResident", "residenceCountry", "esIrnrResidenceOutsideEuEea"]
    let residence := (TaxKernel.K.«residenceCountry».str adult).toUpper
    guard (g.household.married && declaredNonresident spouse && onlyReceiptFields spouse identity &&
      onlyHouseholdReceiptFields g && g.assets.isEmpty && g.transfers.isEmpty &&
      onlyReceiptFields household ["year", "kind", "id", "country", "region", "adults", "married", "rentalIncome"] &&
      onlyReceiptFields adult (identity ++ ["pension", "esIrnrGrossRentPensionConfirmed"]) &&
      (!TaxKernel.K.«esIrnrResidenceOutsideEuEea».has adult || TaxKernel.K.«esIrnrResidenceOutsideEuEea».bool adult) &&
      residence != "ES" && !(EsGlobal.CxxConcepts.nr (toString g.year)).altStates.contains residence)
  if !g.incomes.isEmpty || !g.disposals.isEmpty ||
      (["wages", "selfEmployment", "terminationPayment", "employerPensionContribution", "companyCarListPrice",
        "employeeShareBenefit"].any fun key => ESTax.centsField adult key != 0) ||
      (["interest", "dividends", "capitalGains"].any fun key => ESTax.centsField household key != 0)
    then none else
  let rent ← if TaxKernel.K.«rentalIncome».has household then ESTax.optionalCentsField household "rentalIncome" else some 0
  let pension ← if TaxKernel.K.«pension».has adult then ESTax.optionalCentsField adult "pension" else some 0
  if rent ≥ 0 && pension ≥ 0 then some (rent, pension) else none

/-- TRLIRNR arts. 13.1(d), 24.1 and 25.1(b): confirmed gross Spanish-source taxable pension, without a
treaty override or exemption. This component does not classify the separate own-account activity. -/
private def irnrPensionWithActivityBase (g : CanonGlobal) : Option Int := do
  if !(g.year == 2025 || g.year == 2026) || g.entity == .company || !g.household.children.isEmpty then none else
  let adults := adultsOf g
  let ([adult], others) := adults.partition irnrSpanishPensionSignal | none
  let otherWork := ["wages", "terminationPayment", "employerPensionContribution", "companyCarListPrice",
    "employeeShareBenefit"]
  if adults.length > 2 || !declaredNonresident adult || TaxKernel.K.«art93EligibilityConfirmed».bool adult ||
      !g.incomes.isEmpty || !g.disposals.isEmpty ||
      (otherWork.any fun key => ESTax.centsField adult key != 0) ||
      (others.any fun other => (otherWork ++ ["selfEmployment", "pension"]).any fun key => ESTax.centsField other key != 0) ||
      (["rentalIncome", "interest", "dividends", "capitalGains"].any fun key => ESTax.centsField g.household.raw key != 0) ||
      ESTax.centsField adult "selfEmployment" <= 0 then none else
  let pension := ESTax.centsField adult "pension"
  if pension > 0 then some pension else none

private def irnrReceiptSignal (adult : Json) : Bool :=
  TaxKernel.K.«esIrnrOrdinarySpanishWages24Confirmed».bool adult || TaxKernel.K.«esIrnrSpanishDepositTreatment».has adult ||
    TaxKernel.K.«esIrnrSpanishServiceBase24».has adult

private def irnrPensionReceipts (g : CanonGlobal) : Option (List Int) := do
  let household := g.household.raw
  let adults := adultsOf g
  let ([adult], others) := adults.partition (fun adult => irnrSpanishPensionSignal adult || TaxKernel.K.«esIrnrSpanishServiceBase24».has adult) | none
  let identityKeys := ["id", "age", "residenceCountry", "taxResident"]
  let residenceClassKey := "esIrnrResidenceOutsideEuEea"
  let residence := (TaxKernel.K.«residenceCountry».str adult).toUpper
  let ordinaryWages := TaxKernel.K.«esIrnrOrdinarySpanishWages24Confirmed».bool adult
  let alternativeRate := (EsGlobal.CxxConcepts.nr (toString g.year)).altStates.contains residence
  let declaredClass := boolField adult residenceClassKey && onlyHouseholdReceiptFields g
  let receiptResidenceClass := declaredClass && (!TaxKernel.K.«residenceCountry».has adult || residence != "") &&
    ((ordinaryWages && ESTax.centsField adult "wages" > 0) ||
     (irnrSpanishPensionSignal adult && ESTax.centsField adult "pension" > 0 && !alternativeRate)) -- TRLIRNR art. 25.1(b): «Las pensiones ... percibidas por personas físicas no residentes en territorio español ... serán gravadas de acuerdo con la siguiente escala».
  if !(g.year == 2025 || g.year == 2026) || g.entity == .company || !g.household.children.isEmpty ||
      !g.incomes.isEmpty || !g.disposals.isEmpty || !g.transfers.isEmpty || !g.assets.isEmpty ||
      !declaredNonresident adult || adults.length > 2 ||
      !onlyReceiptFields household ["year", "kind", "id", "country", "region", "adults", "married", "interest"] ||
      !onlyReceiptFields adult (identityKeys ++ ["pension", "wages", "esIrnrSpanishPensionConfirmed",
        "esIrnrOrdinarySpanishWages24Confirmed", "esIrnrSpanishDepositTreatment", "selfEmployment", "esIrnrSpanishServiceBase24",
        "inboundRegimeElected", "impatriateRegime", "art93EligibilityConfirmed"] ++
        (if TaxKernel.K.«esIrnrSpanishServiceBase24».has adult || receiptResidenceClass then [residenceClassKey] else [])) ||
      others.any (fun spouse => !declaredNonresident spouse || !onlyReceiptFields spouse identityKeys) then none else
  let pension ← if TaxKernel.K.«pension».has adult then ESTax.optionalCentsField adult "pension" else some 0
  let activity ← if TaxKernel.K.«selfEmployment».has adult then ESTax.optionalCentsField adult "selfEmployment" else some 0
  let service ← if TaxKernel.K.«esIrnrSpanishServiceBase24».has adult then ESTax.optionalCentsField adult "esIrnrSpanishServiceBase24" else some 0
  let wages ← if TaxKernel.K.«wages».has adult then ESTax.optionalCentsField adult "wages" else some 0
  let interest ← if TaxKernel.K.«interest».has household then ESTax.optionalCentsField household "interest" else some 0
  let treatment := TaxKernel.K.«esIrnrSpanishDepositTreatment».str adult
  let outsideDeclared := !TaxKernel.K.«residenceCountry».has adult && declaredClass
  if (pension == 0 && service == 0) || pension < 0 || (pension > 0 && !irnrSpanishPensionSignal adult) ||
      activity != service || (TaxKernel.K.«esIrnrSpanishServiceBase24».has adult && (service <= 0 || alternativeRate || (residence == "" && !outsideDeclared))) || -- TRLIRNR art. 25.1(a): «Con carácter general el 24 por 100»; EU/EEA alternative checked first.
      wages < 0 || interest < 0 || residence == "ES" ||
      (wages > 0 && (!ordinaryWages || alternativeRate)) ||
      (interest > 0 && !(treatment == "nonresidentAccount14f" || (treatment == "ordinaryTaxable" && !alternativeRate))) then none
  else some [wages, pension, if treatment == "ordinaryTaxable" then interest else 0,
    if treatment == "nonresidentAccount14f" then interest else 0, service] -- TRLIRNR arts. 14.1(f), 15.1, 24.2: separately declared Spanish service accrual, without PE or treaty relief, net only of eligible costs.

private def irnrShareSignal (adult : Json) : Bool := TaxKernel.K.«esIrnrTaxableSpanishShareGainConfirmed».bool adult

private def irnrShareBases (g : CanonGlobal) : Option (List Int) := do
  let [adult] := adultsOf g | none
  let household := g.household.raw
  guard ((g.year == 2025 || g.year == 2026) && g.entity != .company && declaredNonresident adult && irnrShareSignal adult &&
    g.household.children.isEmpty && g.incomes.isEmpty && g.disposals.isEmpty && g.assets.isEmpty && g.transfers.isEmpty)
  guard (onlyHouseholdReceiptFields g &&
    onlyReceiptFields household ["id", "year", "kind", "country", "region", "adults", "capitalGains"] &&
    onlyReceiptFields adult ["id", "age", "residenceCountry", "taxResident", "esIrnrTaxableSpanishShareGainConfirmed",
      "wages", "esIrnrOrdinarySpanishWages24Confirmed"])
  let residence := (TaxKernel.K.«residenceCountry».str adult).toUpper
  guard (residence != "ES" && !(EsGlobal.CxxConcepts.nr (toString g.year)).altStates.contains residence) -- TRLIRNR arts. 13.1(i).1.º and 14.1(c), (i): only a confirmed taxable Spanish issue, without an exemption.
  let gain ← ESTax.optionalCentsField household "capitalGains"
  let wages ← if TaxKernel.K.«wages».has adult then ESTax.optionalCentsField adult "wages" else some 0
  guard (gain > 0 && wages >= 0 && (wages == 0 || TaxKernel.K.«esIrnrOrdinarySpanishWages24Confirmed».bool adult))
  return [gain, wages, 0] -- TRLIRNR arts. 15.1, 24.4: «a cada alteración patrimonial»; no aggregation with gross wages.

private def hasAnyIrnrSignal (adult : Json) : Bool :=
  irnrShareSignal adult || irnrReceiptSignal adult || irnrRentPensionSignal adult ||
    irnrSpanishPensionSignal adult || TaxKernel.K.«esIrnrResidenceOutsideEuEea».has adult

private def irnrPlainPensionReceipts (g : CanonGlobal) : Option (List Int) := do
  let household := g.household.raw
  let adults := adultsOf g
  guard ((g.year == 2025 || g.year == 2026) && g.entity != .company &&
    g.household.children.isEmpty && g.incomes.isEmpty && g.disposals.isEmpty &&
    g.transfers.isEmpty && g.assets.isEmpty && onlyHouseholdReceiptFields g &&
    adults.length >= 1 && adults.length <= 2 &&
    adults.all declaredNonresident && !adults.any art93Signal && !adults.any hasAnyIrnrSignal)
  let ([adult], others) := adults.partition (fun a => ESTax.centsField a "pension" > 0) | none
  let identityKeys := ["id", "age", "residenceCountry", "taxResident"]
  guard (onlyReceiptFields household ["year", "kind", "id", "country", "region", "adults", "married", "interest"] &&
    onlyReceiptFields adult (identityKeys ++ ["pension", "wages"]) &&
    others.all (fun spouse => onlyReceiptFields spouse identityKeys))
  let residence := (TaxKernel.K.«residenceCountry».str adult).toUpper
  guard (residence != "ES")
  let pension ← if TaxKernel.K.«pension».has adult then ESTax.optionalCentsField adult "pension" else some 0
  let wages ← if TaxKernel.K.«wages».has adult then ESTax.optionalCentsField adult "wages" else some 0
  let interest ← if TaxKernel.K.«interest».has household then ESTax.optionalCentsField household "interest" else some 0
  guard (pension > 0 && wages >= 0 && interest >= 0)
  let alternativeRate := (EsGlobal.CxxConcepts.nr (toString g.year)).altStates.contains residence
  -- TRLIRNR arts. 14.1(f), 15.1, 24.1, 25.1(a), 25.1(b): separate assessment of nonresident pension (8%/30%/40% scale), gross wages (24%, or 19% EU/EEA), and exempt nonresident-account interest.
  if wages > 0 && alternativeRate then some [wages, pension, 0, interest, 0, 1900]
  else some [wages, pension, 0, interest, 0]

private def irnrPlainShareBases (g : CanonGlobal) : Option (List Int) := do
  let household := g.household.raw
  let adults := adultsOf g
  guard ((g.year == 2025 || g.year == 2026) && g.entity != .company &&
    g.household.children.isEmpty && g.incomes.isEmpty && g.disposals.isEmpty &&
    g.transfers.isEmpty && g.assets.isEmpty && onlyHouseholdReceiptFields g &&
    adults.length >= 1 && adults.length <= 2 &&
    adults.all declaredNonresident && !adults.any art93Signal && !adults.any hasAnyIrnrSignal)
  let adult :: others := adults | none
  let identityKeys := ["id", "age", "residenceCountry", "taxResident"]
  guard (onlyReceiptFields household ["id", "year", "kind", "country", "region", "adults", "married", "capitalGains"] &&
    onlyReceiptFields adult (identityKeys ++ ["wages"]) &&
    others.all (fun spouse => onlyReceiptFields spouse identityKeys))
  let residence := (TaxKernel.K.«residenceCountry».str adult).toUpper
  -- TRLIRNR arts. 14.1(c), 15.1, 24.4, 25.1(f).3.º: non-EU/EEA nonresident capital gains taxed separately at 19%.
  guard (residence != "ES" && !(EsGlobal.CxxConcepts.nr (toString g.year)).altStates.contains residence)
  let gain ← ESTax.optionalCentsField household "capitalGains"
  let wages ← if TaxKernel.K.«wages».has adult then ESTax.optionalCentsField adult "wages" else some 0
  guard (gain > 0 && wages >= 0)
  return [gain, wages, 0]

private def irnrBases (g : CanonGlobal) : Option (List Int) :=
  if (adultsOf g).any irnrShareSignal then irnrShareBases g else
  if (adultsOf g).any irnrReceiptSignal then irnrPensionReceipts g else
    ((irnrRentPensionBases g).map fun (rent, pension) => [rent, pension]).orElse fun _ =>
      ((irnrPensionWithActivityBase g).map fun pension => [0, pension]).orElse fun _ =>
        (irnrPensionReceipts g).orElse fun _ =>
          (irnrPlainPensionReceipts g).orElse fun _ => irnrPlainShareBases g

private def soleNonresidentService (g : CanonGlobal) : Bool := Id.run do
  let [adult] := adultsOf g | return false
  return (g.year == 2025 || g.year == 2026) && g.entity == .household && onlyHouseholdReceiptFields g &&
    g.household.children.isEmpty && !g.household.married && declaredNonresident adult &&
    ESTax.centsField adult "selfEmployment" > 0 &&
    onlyReceiptFields g.household.raw ["year", "kind", "id", "country", "region", "adults", "interest"] &&
    onlyReceiptFields adult ["id", "age", "taxResident", "selfEmployment", "pension", "residenceCountry",
      "esIrnrSpanishPensionConfirmed", "esIrnrSpanishServiceBase24", "esIrnrResidenceOutsideEuEea",
      "esIrnrSpanishDepositTreatment", "inboundRegimeElected", "impatriateRegime", "art93EligibilityConfirmed"]

private def irnrRoutedBases (g : CanonGlobal) : Option (List Int) :=
  (irnrBases g).orElse fun _ => if soleNonresidentService g then some [] else none -- TRLIRNR arts. 13.1(b), 24.2; LIRPF art. 93.1: «que adquieran su residencia fiscal en España».

def irnrRentDue (rent : Int) : Int := divR .halfUp (rent * 2400) BP -- TRLIRNR art. 25.1(a): «el 24 por 100».

def irnrPensionDue (pension : Int) : Int :=
  divR .halfUp (min pension 1200000 * 800 + min (pos (pension - 1200000)) 670000 * 3000 +
    pos (pension - 1870000) * 4000) BP -- TRLIRNR art. 25.1(b): «12.000 … 8»; «6.700 … 30»; «18.700 … En adelante … 40».

def art93Bases (g : CanonGlobal) : Option (Int × Int) := do
  if !(g.year == 2025 || g.year == 2026) || g.entity == .company || !g.household.children.isEmpty then none else
  let ([adult], others) := (adultsOf g).partition impatriate | none
  if declaredNonresident adult then none else
  let generalKey := "art93GeneralTaxableIncome"
  let savingsKey := "art93SavingsTaxableIncome"
  let household := g.household.raw
  let identity := ["id", "age", "taxResident", "residenceCountry"]
  let qualifiedReceipts := TaxKernel.K.«esArt93TaxableEntrepreneurReceiptsConfirmed».bool adult
  let domestic := TaxKernel.K.«esArt93DomesticReceiptsConfirmed».bool adult -- LIRPF art. 93.2(b)–(e); TRLIRNR arts. 13, 24, 25.1(f): sole recipient, fully taxable Spanish ordinary pension, property rent and ordinary interest, no deductible costs, other income, credits or payments on account.
  let classified := has adult generalKey && has adult savingsKey
  let ownerKey := "esArt93DomesticReceiptsOwner"
  let receiptKeys := if domestic then ["rentalIncome", "interest", "dividends", ownerKey] ++ (if others.isEmpty then [] else ["filing"])
    else if others.isEmpty && classified then ["rentalIncome", "interest", "dividends"] else []
  if !others.isEmpty || qualifiedReceipts || domestic then
    if others.length > 1 || (!others.isEmpty && !TaxKernel.K.«married».bool household) ||
        others.any (fun spouse => !onlyReceiptFields spouse identity) ||
        !g.incomes.isEmpty || !g.disposals.isEmpty || !g.assets.isEmpty || !g.transfers.isEmpty ||
        !onlyReceiptFields household (["year", "kind", "id", "country", "region", "adults", "married"] ++ receiptKeys) ||
        !onlyReceiptFields adult (identity ++ ["inboundRegimeElected", "impatriateRegime", "art93EligibilityConfirmed",
          generalKey, savingsKey, "wages", "selfEmployment", "pension", "esArt93TaxableEntrepreneurReceiptsConfirmed", "esArt93DomesticReceiptsConfirmed",
          "esRetaFullYearMinimum", "esRetaFullYearOrdinaryRegularisationConfirmed"]) then none -- LIRPF art. 93.2(c)–(e); LGSS art. 308.1: RETA coverage does not change the elected IRPF base.
  if domestic then
    guard (onlyHouseholdReceiptFields g) -- LIRPF art. 93.2(c)–(e): a matching household tag is not an additional receipt.
    if !others.isEmpty then
      guard ((adult.getObjValAs? Bool "taxResident").toOption == some true &&
        others.all (fun spouse => (spouse.getObjValAs? Bool "taxResident").toOption == some true) &&
        (!TaxKernel.K.«filing».has household || (household.getObjValAs? String "filing").toOption == some "separate")) -- LIRPF art. 93.3: «También podrán optar … el cónyuge»; the spouse does not share the election.
    let amount := fun record key => if has record key then ESTax.optionalCentsField record key else some 0
    let business ← amount adult "selfEmployment"
    let pension ← amount adult "pension"
    let wages ← amount adult "wages"
    let rent ← amount household "rentalIncome"
    let interest ← amount household "interest"
    let dividends ← amount household "dividends"
    if has household ownerKey || (!others.isEmpty && (rent != 0 || interest != 0 || dividends != 0)) then
      let owner ← (household.getObjValAs? Nat ownerKey).toOption
      guard ((adultsOf g)[owner]? == some adult) -- LIRPF art. 11.3: «titulares de los elementos patrimoniales».
    let general := wages + business + pension + rent -- LIRPF arts. 17, 93.2(b)–(e); RIRPF art. 114.2(a): taxable Spanish employment and pension, including only receipts in scope.
    let savings := interest + dividends -- LIRPF art. 93.2(e).2.º; TRLIRNR arts. 13.1(f).1.º–2.º and 25.1(f).1.º–2.º.
    if wages < 0 || business < 0 || pension < 0 || rent < 0 || interest < 0 || dividends < 0 || (business > 0 && !qualifiedReceipts) then none
    else if (has adult generalKey || has adult savingsKey) &&
      (ESTax.optionalCentsField adult generalKey != some general || ESTax.optionalCentsField adult savingsKey != some savings) then none
    else some (general, savings) -- LIRPF art. 93.2(e).2.º; TRLIRNR arts. 13.1(f).1.º–2.º and 25.1(f).1.º–2.º.
  else if has adult generalKey || has adult savingsKey then
    let general ← ESTax.optionalCentsField adult generalKey
    let savings ← ESTax.optionalCentsField adult savingsKey
    if general >= 0 && savings >= 0 then some (general, savings) else none
  else if qualifiedReceipts then
    let business ← ESTax.optionalCentsField adult "selfEmployment"
    let pension ← if TaxKernel.K.«pension».has adult then ESTax.optionalCentsField adult "pension" else some 0
    if business <= 0 || pension < 0 || ESTax.centsField adult "wages" != 0 then none
    else some (business + pension, 0) -- LIRPF art. 93.2(b)–(e), TRLIRNR art. 24: declared taxable receipts, no eligible costs or other income.
  else if !others.isEmpty then none
  else
    if !g.incomes.isEmpty || !g.disposals.isEmpty || !g.assets.isEmpty || !g.transfers.isEmpty ||
        (["terminationPayment", "employerPensionContribution", "companyCarListPrice",
          "employeeShareBenefit"].any fun key => ESTax.centsField adult key != 0)
      then none
    else
      let wages := ESTax.centsField adult "wages"
      let business := ESTax.centsField adult "selfEmployment"
      let pension := ESTax.centsField adult "pension"
      let rent := ESTax.centsField household "rentalIncome"
      let interest := ESTax.centsField household "interest"
      let dividends := ESTax.centsField household "dividends"
      let capitalGains := ESTax.centsField household "capitalGains"
      if wages < 0 || business < 0 || pension < 0 || rent < 0 || interest < 0 || dividends < 0 || capitalGains < 0
        then none
      else some (wages + business + pension + rent, interest + dividends + capitalGains) -- LIRPF arts. 17.2(a)(1.ª), 93.1(b)(3.º), 93.2(c)–(e); TRLIRNR arts. 13.1, 24.1, 25.1(f)

def art93Due (general savings : Int) : Int :=
  let generalScaled := min general 60000000 * 2400 + pos (general - 60000000) * 4700 -- LIRPF art. 93.2.e).1.º
  let savingsScaled := min savings 600000 * 1900 +
    min (pos (savings - 600000)) 4400000 * 2100 +
    min (pos (savings - 5000000)) 15000000 * 2300 +
    min (pos (savings - 20000000)) 10000000 * 2700 + pos (savings - 30000000) * 3000 -- LIRPF art. 93.2.e).2.º
  divR .halfUp (generalScaled + savingsScaled) BP

def art93RouteKey : String := "_esArt93RoutedBases"
def irnrRouteKey : String := "_esIrnrRentPensionRoutedBases"
def irnrRentPensionRegime : String := "IRNR: rentas inmobiliarias y pensión"
private def irnrPensionReceiptsRegime : String := "IRNR: pensión y rendimientos declarados"

private def irnrShareRegime := "IRNR: transmisión de acciones"

private def irnrPendingRegime := "IRNR: calificación pendiente"

def bookNationalPit (ordinary detail : Json) (taxableBase due : Int) (exemptBase : Int := 0) : Json :=
  let national := ordinary.setObjVal! TaxKernel.K.«incomeTax».name (ESTax.jc due)
  let noLocal := national.setObjVal! TaxKernel.K.«localIncomeTax».name (toJson (0 : Int))
  let noSurtaxes := noLocal.setObjVal! TaxKernel.K.«surtaxes».name (Json.mkObj [])
  let bases := (detail.setObjVal! TaxKernel.K.«baseBeforeExemption».name (ESTax.jc (taxableBase + exemptBase))).setObjVal! TaxKernel.K.«taxableBase».name (ESTax.jc taxableBase)
  noSurtaxes.setObjVal! TaxKernel.K.«detail».name bases

def art93Family (family : Family) : Family :=
  let run := fun args g prev =>
    let charges := family.run args g prev
    if (art93Bases g).isSome || (irnrRoutedBases g).isSome then charges.filter (·.oecd != .pit) else charges
  { family with run := run }

def wrapArt93 (m : GlobalModel) : GlobalModel :=
  { m with
    route := fun g =>
      let ordinary := m.route g
      let canon := match irnrRoutedBases g with
        | some bases => { ordinary with raw := ordinary.raw.setObjVal! irnrRouteKey (toJson bases) }
        | none => if has ordinary.raw irnrRouteKey then { ordinary with raw := ordinary.raw.setObjVal! irnrRouteKey Json.null } else ordinary
      match art93Bases g with
      | some (general, savings) => { canon with raw := canon.raw.setObjVal! art93RouteKey (toJson [general, savings]) }
      | none => if has canon.raw art93RouteKey then { canon with raw := canon.raw.setObjVal! art93RouteKey Json.null } else canon
    pit := fun args canon =>
      let ordinary := m.pit args canon
      match (canon.raw.getObjValAs? (List Int) irnrRouteKey).toOption with
      | some [] =>
        let detail := Json.mkObj [("regime", toJson irnrPendingRegime), ("assessmentStatus", toJson "undetermined")]
        let pending := (ordinary.setObjVal! TaxKernel.K.«incomeTax».name Json.null).setObjVal! TaxKernel.K.«localIncomeTax».name Json.null
        (pending.setObjVal! TaxKernel.K.«surtaxes».name (Json.mkObj [])).setObjVal! TaxKernel.K.«detail».name detail
      | some [gain, wages, 0] =>
        let gainDue := divR .halfUp (gain * 1900) BP -- TRLIRNR art. 25.1(f).3.º: «El 19 por ciento … transmisiones de elementos patrimoniales».
        let wagesDue := divR .halfUp (wages * 2400) BP -- TRLIRNR art. 25.1(a): «Con carácter general el 24 por 100».
        let detail := Json.mkObj [("regime", toJson irnrShareRegime), ("netShareGain", ESTax.jc gain),
          ("shareGainTax", ESTax.jc gainDue), ("grossWages", ESTax.jc wages), ("employmentTax", ESTax.jc wagesDue)]
        bookNationalPit ordinary detail (gain + wages) (gainDue + wagesDue)
      | some [rent, pension] =>
        let rentDue := irnrRentDue rent
        let pensionDue := irnrPensionDue pension
        let detail := Json.mkObj [("regime", toJson irnrRentPensionRegime), ("grossRentalIncome", ESTax.jc rent),
          ("grossPension", ESTax.jc pension), ("rentalTax", ESTax.jc rentDue), ("pensionTax", ESTax.jc pensionDue)]
        bookNationalPit ordinary detail (rent + pension) (rentDue + pensionDue)
      | some (wages :: pension :: taxableInterest :: exemptInterest :: service :: rest) =>
        let wageRate := match rest with | [r] => r | _ => 2400
        let employmentDue := divR .halfUp (wages * wageRate) BP -- TRLIRNR art. 25.1(a): «Con carácter general el 24 por 100. No obstante, el tipo de gravamen será el 19 por ciento cuando se trate de contribuyentes residentes en otro Estado miembro de la Unión Europea o del Espacio Económico Europeo».
        let pensionDue := irnrPensionDue pension
        let interestDue := divR .halfUp (taxableInterest * 1900) BP -- TRLIRNR art. 25.1(f)(2.º): «El 19 por ciento … Intereses».
        let serviceDue := divR .halfUp (service * 2400) BP -- TRLIRNR arts. 24.2 and 25.1(a): «Con carácter general el 24 por 100».
        let detail := Json.mkObj [("regime", toJson irnrPensionReceiptsRegime), ("grossPension", ESTax.jc pension),
          ("pensionTax", ESTax.jc pensionDue), ("grossWages", ESTax.jc wages), ("wageTax", ESTax.jc employmentDue),
          ("taxableInterest", ESTax.jc taxableInterest), ("exemptAccountInterest", ESTax.jc exemptInterest),
          ("interestTax", ESTax.jc interestDue)]
        let detail := if service > 0 then
          ((detail.setObjVal! TaxKernel.K.«regime».name (toJson "IRNR: servicios y demás rentas declaradas")).setObjVal! TaxKernel.K.«serviceBase24».name (ESTax.jc service)).setObjVal! TaxKernel.K.«serviceTax».name (ESTax.jc serviceDue)
          else detail
        bookNationalPit ordinary detail (wages + pension + taxableInterest + service)
          (employmentDue + pensionDue + interestDue + serviceDue) exemptInterest -- TRLIRNR arts. 14.1(f), 24–26: the exempt account interest is not taxed.
      | _ => match (canon.raw.getObjValAs? (List Int) art93RouteKey).toOption with
        | some [general, savings] =>
          let detail := Json.mkObj [("regime", toJson "LIRPF art. 93"), ("generalBase", ESTax.jc general),
            ("savingsBase", ESTax.jc savings)]
          bookNationalPit ordinary detail (general + savings) (art93Due general savings)
        | _ => ordinary
    pitCharges := fun result =>
      let detail := result.getObjValD TaxKernel.K.«detail».name
      let regime := TaxKernel.K.«regime».str detail
      if regime == irnrPendingRegime then (m.pitCharges result).filter (·.oecd != .pit)
      else if regime == irnrShareRegime || regime == irnrRentPensionRegime || regime == irnrPensionReceiptsRegime || regime == "IRNR: servicios y demás rentas declaradas" then
        let statute := if regime == irnrShareRegime then "TRLIRNR arts. 13.1(c), (i), 14.1(c), (i), 15.1, 24.1, 24.4, 25.1(a), (f).3.º: trabajo y ganancia de transmisión declarados"
          else if regime == irnrRentPensionRegime then
            "TRLIRNR arts. 13.1(d), (g), 24.1, 25.1(a), (b): cuota íntegra sobre las rentas declaradas"
          else "TRLIRNR arts. 13.1(b), (c), (d), (f), 14.1(f), 15.1, 24.1–2 y 25.1(a), (b), (f): servicios, pensión, trabajo y rendimientos de cuentas declarados"
        let irnr := flatCharge .pit regime (TaxKernel.K.«incomeTax».int result) (base := TaxKernel.K.«baseBeforeExemption».int detail) (statute := statute)
        { irnr with relieved := TaxKernel.K.«taxableBase».int detail } :: (m.pitCharges result).filter (·.oecd != .pit)
      else if regime == "LIRPF art. 93" then
        let special := flatCharge .pit "IRPF régimen especial (trabajadores desplazados)" (TaxKernel.K.«incomeTax».int result)
          (base := TaxKernel.K.«taxableBase».int detail) (statute := "LIRPF art. 93.2.c)-e): cuota íntegra sobre las bases declaradas")
        special :: (m.pitCharges result).filter (·.oecd != .pit)
      else m.pitCharges result
    families := m.families.map art93Family
    unsupported := fun args g => m.unsupported args g ++
      (if (g.year == 2025 || g.year == 2026) && g.entity != .company && g.incomes.isEmpty && g.disposals.isEmpty &&
          ((adultsOf g).any fun adult => declaredNonresident adult && (irnrShareSignal adult || ESTax.centsField adult "pension" > 0 ||
            ["rentalIncome", "capitalGains"].any (fun key => ESTax.centsField g.household.raw key > 0))) && (irnrBases g).isNone then
        ["1100 TRLIRNR arts. 13–15, 24–25: source, entitlement or taxable nonresident receipt scope not established; ordinary PIT is not an IRNR assessment (grade C)"] else []) ++
      (if (adultsOf g).any (fun adult => declaredNonresident adult && art93Signal adult) then
        ["1100 LIRPF art. 93.1: declared nonresidence precludes the election; an IRNR liability requires separate source and rate facts"] else []) ++ (
      if soleNonresidentService g && (irnrBases g).isNone then
        ["1100 TRLIRNR arts. 13, 24 and 25: no assessment for these unclassified nonresident receipts. Confirm Spanish source, absence of PE, treaty and exemption treatment, residence class and eligible costs. Totals and net exclude unresolved IRNR; omission is not a zero liability."]
      else if (irnrPensionReceipts g).isSome then []
      else if (adultsOf g).any irnrReceiptSignal then
        ["1100 IRNR: residence, source, pension, sole recipient, bank-account treatment or declared art. 24.2 service base at the 24% rate not established (grade C)"]
      else if (irnrRentPensionBases g).isSome then []
      else if (irnrPensionWithActivityBase g).isSome then
        ["1100 TRLIRNR: pension component only; treatment of the declared own-account activity not determined (grade C)"]
      else if (adultsOf g).any irnrSpanishPensionSignal then
        ["1100 TRLIRNR: declared Spanish-source pension component scope not established (grade C)"]
      else if (adultsOf g).any irnrRentPensionSignal then
        ["1100 TRLIRNR: declared rent and pension scope not established; no calculation for this profile (grade C)"]
      else if (adultsOf g).any art93Signal && (art93Bases g).isNone then
        ["1100 LIRPF art. 93: election, eligibility or taxable bases unconfirmed, or household scope unsupported; ordinary PIT retained (grade C)"]
      else []) }

def datedArt93 (model : DatedModel) : DatedModel :=
  { model with base := wrapArt93 model.base, years := model.years.map wrapArt93 }

end EsGlobal.Cover


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: 10000 bp = 100 %, so 2,000 bp of 250,000 is 50,000)
example : EsGlobal.Cover.bp 250000 2000 = 50000 := by decide
-- provenance: property (independent expected value: 10000 bp = 100 % leaves the amount unchanged)
example : EsGlobal.Cover.bp 12345 10000 = 12345 := by decide
-- provenance: property (independent expected value: 1 bp of 10,000 is 1)
example : EsGlobal.Cover.bp 10000 1 = 1 := by decide
-- B1 helper tests: end

-- B7 statute tests: begin (euros, 2026; expected values by arithmetic from the anchored TRLIRNR rates (EsGlobal/Anchors.lean); not the model's output)
section B7IrnrRent
open Lean
private def b7m : TaxKernel.Global.GlobalModel := { code := "ES", currency := "EUR", year := 2026, pit := fun _ _ => Json.mkObj [("incomeTax", toJson (0 : Int))] }
private def b7c (rent pension : Int) : TaxKernel.HouseholdLine :=
  { id := "n", year := 2026, raw := Json.mkObj [(EsGlobal.Cover.irnrRouteKey, toJson [rent, pension])] }
/- TRLIRNR art. 25.1 a): rent of a non-resident «el 24 por 100»; b): pensions 8 % to 12.000, 30 % to 18.700, 40 % above.
   Rent 10.000 euros: 2.400; rent 10.000 and pension 20.000: 2.400 + 960 + 2.010 + 520 = 5.890. -/
-- provenance: statute (TRLIRNR art. 25.1 a), b), via anchor anchor_EsGlobal_Cover_irnrRentDue)
#guard ((EsGlobal.Cover.wrapArt93 b7m).pit [] (b7c 1000000 0)).getObjValD "incomeTax" == ESTax.jc 240000
#guard ((EsGlobal.Cover.wrapArt93 b7m).pit [] (b7c 1000000 2000000)).getObjValD "incomeTax" == ESTax.jc 589000
end B7IrnrRent
-- B7 statute tests: end

-- O2C statute tests: begin (cents, 2026; expected values worked by hand from the statute tables, not from the model)
/- LIRPF art. 93.2.e) 1.º (BOE-A-2006-20764, consolidated text fetched 2026-12-11, law/lirpf_boe_20261211.txt):
   «Hasta 600.000 euros. 24 / Desde 600.000,01 euros en adelante. 47».
   2.º savings table «0 0 6.000 19 / 6.000,00 1.140 44.000 21 / 50.000,00 10.380 150.000 23 / 200.000,00 44.880 100.000 27 /
   300.000,00 71.880 En adelante 30». Worked (cuota íntegra form, cents, round half up):
   general 543,22: 543,22*24 % = 130,37; general 600.543,22: 144.000 + 543,22*47 % = 144.255,31;
   general 600.012,40: 144.000 + 12,40*47 % = 5,83 -> 144.005,83.
   savings 123,46*19 % = 23,46; 6.123,46: 1.140 + 123,46*21 % = 1.165,93; 50.214,63: 10.380 + 214,63*23 % = 10.429,36;
   50.012,55: 10.380 + 12,55*23 % = 10.382,89; 200.123,46: 44.880 + 123,46*27 % = 44.913,33;
   200.000,36: 44.880 + 0,36*27 % = 44.880,10; 300.133,59: 71.880 + 133,59*30 % = 71.920,08; 300.012,41: 71.880 + 3,72 = 71.883,72. -/
-- provenance: statute (LIRPF art. 93.2.e) 1.º and 2.º, 2026 consolidated text)
#guard EsGlobal.Cover.art93Due 54322 0 == 13037
#guard EsGlobal.Cover.art93Due 60054322 0 == 14425531
#guard EsGlobal.Cover.art93Due 60001240 0 == 14400583
#guard EsGlobal.Cover.art93Due 0 12346 == 2346
#guard EsGlobal.Cover.art93Due 0 612346 == 116593
#guard EsGlobal.Cover.art93Due 0 5021463 == 1042936
#guard EsGlobal.Cover.art93Due 0 5001255 == 1038289
#guard EsGlobal.Cover.art93Due 0 20012346 == 4491333
#guard EsGlobal.Cover.art93Due 0 20000036 == 4488010
#guard EsGlobal.Cover.art93Due 0 30013359 == 7192008
#guard EsGlobal.Cover.art93Due 0 30001241 == 7188372
/- TRLIRNR art. 25.1 b) (BOE-A-2004-4527, law/trlirnr_boe_20261211.txt): pensions «12.000 … 8», «6.700 … 30», «18.700 … En adelante … 40».
   43,22*8 % = 3,46; 12.043,22: 960 + 43,22*30 % = 972,97; 18.743,22: 960 + 2.010 + 43,22*40 % = 2.987,29;
   18.712,36: 2.970 + 12,36*40 % = 2.974,94. -/
-- provenance: statute (TRLIRNR art. 25.1 b), 2026 consolidated text)
#guard EsGlobal.Cover.irnrPensionDue 4322 == 346
#guard EsGlobal.Cover.irnrPensionDue 1204322 == 97297
#guard EsGlobal.Cover.irnrPensionDue 1874322 == 298729
#guard EsGlobal.Cover.irnrPensionDue 1871236 == 297494
section O2CIrnr
open Lean
private def o2m : TaxKernel.Global.GlobalModel := { code := "ES", currency := "EUR", year := 2026, pit := fun _ _ => Json.mkObj [("incomeTax", toJson (0 : Int))] }
private def o2c (bases : List Int) : TaxKernel.HouseholdLine :=
  { id := "n", year := 2026, raw := Json.mkObj [(EsGlobal.Cover.irnrRouteKey, toJson bases)] }
/- TRLIRNR art. 25.1 f) 3.º «El 19 por ciento … transmisiones de elementos patrimoniales» and 25.1 a) «Con carácter general el 24 por 100».
   gain 12.345,67*19 % = 2.345,68; wages 23.456,71*24 % = 5.629,61; total 7.975,29.
   Five-base route [wages, pension, interest, exempt, service]: wages 23.456,71*24 % = 5.629,61; interest 12.345,67*19 %
   (art. 25.1 f) 2.º) = 2.345,68; service 9.876,53*24 % = 2.370,37; total 10.345,66. With the EU/EEA rate (art. 25.1 a) «19 por ciento»)
   the wage part is 23.456,71*19 % = 4.456,77 and the total 9.172,82. -/
-- provenance: statute (TRLIRNR art. 25.1 a), f) 2.º and 3.º, 2026 consolidated text)
#guard ((EsGlobal.Cover.wrapArt93 o2m).pit [] (o2c [1234567, 2345671, 0])).getObjValD "incomeTax" == ESTax.jc 797529
#guard ((EsGlobal.Cover.wrapArt93 o2m).pit [] (o2c [2345671, 0, 1234567, 0, 987653])).getObjValD "incomeTax" == ESTax.jc 1034566
#guard ((EsGlobal.Cover.wrapArt93 o2m).pit [] (o2c [2345671, 0, 1234567, 0, 987653, 1900])).getObjValD "incomeTax" == ESTax.jc 917282
end O2CIrnr
-- O2C statute tests: end

namespace EsGlobal.Cover
section O2CIrnrEu
open Lean TaxKernel.Global
private def o2eu : CanonGlobal :=
  match Lean.Json.parse "{\"id\":\"eu\",\"year\":2026,\"entity\":\"household\",\"household\":{\"id\":\"eu\",\"adults\":[{\"id\":\"a\",\"age\":70,\"taxResident\":false,\"residenceCountry\":\"FR\",\"pension\":14321.09,\"wages\":23456.71}],\"children\":[]}}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => { id := "x", household := default })
  | .error _ => { id := "x", household := default }
/- TRLIRNR art. 25.1 a): «el tipo de gravamen será el 19 por ciento cuando se trate de contribuyentes residentes en otro Estado
   miembro de la Unión Europea» (resident of FR); art. 25.1 b) pension scale. Wages 23.456,71*19 % = 4.456,77;
   pension 14.321,09: 960 + 2.321,09*30 % = 696,327 -> 1.656,33 (half up on the whole pension part); total 6.113,10. -/
-- provenance: statute (TRLIRNR art. 25.1 a) EU/EEA 19 % and b), 2026 consolidated text)
#guard irnrRoutedBases o2eu == some [2345671, 1432109, 0, 0, 0, 1900]
#guard ((wrapArt93 { code := "ES", currency := "EUR", year := 2026, pit := fun _ _ => Json.mkObj [("incomeTax", toJson (0 : Int))] }).pit []
    { id := "eu", year := 2026, raw := Json.mkObj [(irnrRouteKey, toJson ((irnrRoutedBases o2eu).getD []))] }).getObjValD "incomeTax" == ESTax.jc 611310
end O2CIrnrEu
end EsGlobal.Cover
