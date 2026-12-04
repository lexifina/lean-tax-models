import UsGlobal.Pit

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
  let fam := strField j "familyTransfer"
  if fam != "" && fam != "none" && fam != "false" then some s!"family transfer ({fam})"
  else if boolField j "willTransfer" then some "transfer by will"
  else if boolField j "transferOnDeathDeed" then some "transfer on death deed"
  else if boolField j "trusteeTransfer" then some "trustee transfer without consideration"
  else if boolField j "nomineeTransfer" then some "nominee transfer"
  else if boolField j "parentSubsidiaryNoConsideration" then some "parent-subsidiary transfer without consideration"
  else if boolField j "governmentTransfer" then some "government entity transfer"
  else if boolField j "proportionalEntityTransfer" then some "proportional entity transfer"
  else if boolField j "nonprofitNoConsideration" then some "nonprofit transfer without consideration"
  else if boolField j "affordableHousingTransfer" then some "affordable housing transfer"
  else
    let ex := strField j "deRttExemption"
    if ex != "" && ex != "none" && ex != "false" then some ex else none

/-- The local-enactment fact is supplied as a numeric percentage. -/
def fullLocalLevy (j : Json) : Option Bool :=
  match j.getObjVal? "usDeLocalRealtyTaxPercent" with
  | .ok (.num n) => some (n.toFloat == 1.5)
  | _ => none

/-- 30 Del. C. § 5401(4): consideration includes liens and ground rent.
The highest local appraisal controls unless lower fair market value is proved. -/
def legalValue (p : Purchase) (j : Json) : Int :=
  let consideration := pos p.price
  let localAppraisal := pos (intField j "usDeHighestLocalAssessedValue")
  if boolField j "usDeLowerFairMarketValueProved" then
    max consideration (pos (intField j "usDeFairMarketValue"))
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
  let isRe := p.kind.isRealEstate || strField j "purchaseKind" == "real_estate"
  let isDe := p.region == "DE" || strField j "usState" == "DE"
  if isRe && isDe then
    match deRttExemptionReason? j with
    | some reason =>
      if boolField j "usDeNoOtherExemptionsOrCredits" then [] else
      [charge .transactions "Delaware state realty transfer tax" (pos p.price) (fun _ => 0) (fun _ => 0)
        (event := s!"purchase {i + 1}") (level := .state)
        (statute := s!"30 Del. C. § 5401(1)a.-aa.: exempt realty transfer ({reason})")]
    | none =>
      if !p.kind.isRealEstate || p.region != "DE" || !boolField j "usDeRttEligibilityEstablished"
          || !boolField j "usDeNoOtherExemptionsOrCredits"
          || !has j "usDeHighestLocalAssessedValue"
          || (boolField j "usDeLowerFairMarketValueProved" && !has j "usDeFairMarketValue")
          || (p.firstHome && !boolField j "usDeFirstTimeBuyerEligibilityEstablished") then []
      else
        match fullLocalLevy j with
        | none => []
        | some localFull =>
          let v := legalValue p j
          let rateBp : Int := (if localFull then 250 else 300)
            - (if boolField j "usDeContractBefore20170801" && boolField j "usDePriorContractEvidenceSupplied" then 100 else 0)
          let gross := stateAmount v rateBp
          let buyerCredit := if p.firstHome then firstBuyerCredit v gross else 0
          -- 30 Del. C. § 5403: licensed real estate broker 1-year residential trade-in nonrefundable credit
          let brokerCredit :=
            if year == 2026 && boolField j "licensedRealEstateBroker" && boolField j "tradeInWithinOneYear" then
              min (pos (gross - buyerCredit)) (pos (intField j "brokerTradeInPriorTax"))
            else 0
          let totalCredit := buyerCredit + brokerCredit
          [charge .transactions "Delaware state realty transfer tax" v id (fun _ => gross)
            (credit := totalCredit) (event := s!"purchase {i + 1}") (level := .state)
            (statute := "30 Del. C. §§ 5401(4), 5402(a)-(c), 5403; 81 Del. Laws c. 384 § 3 (application); Delaware DOR RTT-TAX instructions lines 2-8 (2025): documented pre-2017 contract adjustment and § 5403 broker 1-year trade-in credit")]
  else []

def family : Family :=
  { name := "4400 Delaware state realty transfer tax", covers := [.transactions],
    run := fun _ g _ =>
      let ps := (arrField g.raw "purchases").toList
      if ps.isEmpty && strField g.household.raw "purchaseKind" != "" then
        chargeFor g.year g.household.raw 0
      else
        ps.zipIdx.flatMap fun (j, i) => chargeFor g.year j i }

def families : List Family := [family]

#guard stateAmount 100000000 250 == 2500000
#guard stateAmount 99 250 == 0
#guard stateAmount 500000 150 == 7500
#guard firstBuyerCredit 500000 12500 == 2000

end UsGlobal.DelawareTransfer
