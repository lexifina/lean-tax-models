import UsGlobal.Place
import UsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
Delaware state realty transfer tax on an established ordinary deed, plus statutory
document exemptions under 30 Del. C. § 5401(1)a.-aa.
The legal value, local 1.5 percent enactment, document eligibility and absence
of other exemptions are supplied facts. The state charge excludes the local tax.
-/
namespace UsGlobal.DelawareTransfer
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

/-- 30 Del. C. § 5401(1)a.-aa.: statutory realty transfer tax exemptions (family transfers,
wills, TOD deeds, trusts, nominees, parent-subsidiary, government, proportional entity,
nonprofits, affordable housing). -/
def deRttExemptionReason? (j : Json) : Option String :=
  let fam := TaxKernel.K.«familyTransfer@text».str j
  if fam != "" && fam != "none" && fam != "false" then some s!"family transfer ({fam})"
  else if TaxKernel.K.«willTransfer».bool j then some "transfer by will"
  else if TaxKernel.K.«transferOnDeathDeed».bool j then some "transfer on death deed"
  else if TaxKernel.K.«trusteeTransfer».bool j then some "trustee transfer without consideration"
  else if TaxKernel.K.«nomineeTransfer».bool j then some "nominee transfer"
  else if TaxKernel.K.«parentSubsidiaryNoConsideration».bool j then some "parent-subsidiary transfer without consideration"
  else if TaxKernel.K.«governmentTransfer».bool j then some "government entity transfer"
  else if TaxKernel.K.«proportionalEntityTransfer».bool j then some "proportional entity transfer"
  else if TaxKernel.K.«nonprofitNoConsideration».bool j then some "nonprofit transfer without consideration"
  else if TaxKernel.K.«affordableHousingTransfer».bool j then some "affordable housing transfer"
  else
    let ex := TaxKernel.K.«deRttExemption».str j
    if ex != "" && ex != "none" && ex != "false" then some ex else none

/-- The local-enactment fact is supplied as a numeric percentage. -/
def fullLocalLevy (j : Json) : Option Bool :=
  match j.getObjVal? TaxKernel.K.«usDeLocalRealtyTaxPercent».name with
  | .ok (.num n) => some (n.toFloat == 1.5)
  | _ => none

/-- 30 Del. C. § 5401(4): consideration includes liens and ground rent.
The highest local appraisal controls unless lower fair market value is proved. -/
def legalValue (p : Purchase) (j : Json) : Int :=
  let consideration := pos p.price
  let localAppraisal := pos (TaxKernel.K.«usDeHighestLocalAssessedValue».int j)
  if TaxKernel.K.«usDeLowerFairMarketValueProved».bool j then
    max consideration (pos (TaxKernel.K.«usDeFairMarketValue».int j))
  else max consideration localAppraisal

/-- 30 Del. C. § 5402(a)-(b): state rate 3%, or 2.5% where the full local 1.5% is enacted;
no tax when the transferred property's actual value is below $100. -/
def stateAmount (value rateBp : Int) : Int :=
  if value < 100 then 0 else divR .halfUp (pos value * rateBp) BP

/-- § 5402(c): the eligible grantee's half is reduced by 0.5% of value capped at $400,000. -/
def firstBuyerCredit (value gross : Int) : Int :=
  min (divR .down (pos gross) 2) (divR .halfUp (min (pos value) 400000 * 50) BP)

def chargeFor (year : Int) (j : Json) (i : Nat) : List Charge :=
  let p := parsePurchase j
  let isRe := p.kind.isRealEstate || TaxKernel.K.«purchaseKind».str j == "real_estate"
  let isDe := UsGlobal.UsPlace.ofText p.region == UsGlobal.UsPlace.«DE» || TaxKernel.K.«usState».str j == "DE"
  if isRe && isDe then
    match deRttExemptionReason? j with
    | some reason =>
      if TaxKernel.K.«usDeNoOtherExemptionsOrCredits».bool j then [] else
      [charge .transactions "Delaware state realty transfer tax" (pos p.price) (fun _ => 0) (fun _ => 0)
        (event := s!"purchase {i + 1}") (level := .state)
        (statute := s!"30 Del. C. § 5401(1)a.-aa.: exempt realty transfer ({reason})")]
    | none =>
      if !p.kind.isRealEstate || UsGlobal.UsPlace.ofText p.region != UsGlobal.UsPlace.«DE» || !TaxKernel.K.«usDeRttEligibilityEstablished».bool j
          || !TaxKernel.K.«usDeNoOtherExemptionsOrCredits».bool j
          || !TaxKernel.K.«usDeHighestLocalAssessedValue».has j
          || (TaxKernel.K.«usDeLowerFairMarketValueProved».bool j && !TaxKernel.K.«usDeFairMarketValue».has j)
          || (p.firstHome && !TaxKernel.K.«usDeFirstTimeBuyerEligibilityEstablished».bool j) then []
      else
        match fullLocalLevy j with
        | none => []
        | some localFull =>
          let v := legalValue p j
          let rateBp : Int := (if localFull then 250 else 300)
            - (if TaxKernel.K.«usDeContractBefore20170801».bool j && TaxKernel.K.«usDePriorContractEvidenceSupplied».bool j then 100 else 0)
          let gross := stateAmount v rateBp
          let buyerCredit := if p.firstHome then firstBuyerCredit v gross else 0
          -- 30 Del. C. § 5403: licensed real estate broker 1-year residential trade-in nonrefundable credit
          let brokerCredit :=
            if year == 2026 && TaxKernel.K.«licensedRealEstateBroker».bool j && TaxKernel.K.«tradeInWithinOneYear».bool j then
              min (pos (gross - buyerCredit)) (pos (TaxKernel.K.«brokerTradeInPriorTax».int j))
            else 0
          let totalCredit := buyerCredit + brokerCredit
          [charge .transactions "Delaware state realty transfer tax" v id (fun _ => gross)
            (credit := totalCredit) (event := s!"purchase {i + 1}") (level := .state)
            (statute := "30 Del. C. §§ 5401(4), 5402(a)-(c), 5403; 81 Del. Laws c. 384 § 3 (application); Delaware DOR RTT-TAX instructions lines 2-8 (2025): documented pre-2017 contract adjustment and § 5403 broker 1-year trade-in credit")]
  else []

def family : Family :=
  { name := "4400 Delaware state realty transfer tax", covers := [.transactions],
    run := fun _ g _ =>
      let ps := (TaxKernel.K.«purchases».arr g.raw).toList
      if ps.isEmpty && TaxKernel.K.«purchaseKind».str g.household.raw != "" then
        chargeFor g.year g.household.raw 0
      else
        ps.zipIdx.flatMap fun (j, i) => chargeFor g.year j i }

def families : List Family := [family]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard stateAmount 100000000 250 == 2500000
#guard stateAmount 99 250 == 0
#guard stateAmount 500000 150 == 7500
#guard firstBuyerCredit 500000 12500 == 2000

end UsGlobal.DelawareTransfer
