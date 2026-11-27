import UsGlobal.Pit

/-!
Delaware state realty transfer tax on an established ordinary deed.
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

def chargeFor (j : Json) (i : Nat) : List Charge :=
  let p := parsePurchase j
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
      [charge .transactions "Delaware state realty transfer tax" v id (fun _ => gross)
        (credit := buyerCredit) (event := s!"purchase {i + 1}") (level := .state)
        (statute := "30 Del. C. §§ 5401(4), 5402(a)-(c); 81 Del. Laws c. 384 § 3 (application); Delaware DOR RTT-TAX instructions lines 2-8 (2025): documented pre-2017 contract adjustment")]

def family : Family :=
  { name := "4400 Delaware state realty transfer tax", covers := [.transactions],
    run := fun _ g _ => (arrField g.raw "purchases").toList.zipIdx.flatMap fun (j, i) => chargeFor j i }

def families : List Family := [family]

#guard stateAmount 100000000 250 == 2500000
#guard stateAmount 99 250 == 0
#guard stateAmount 500000 150 == 7500
#guard firstBuyerCredit 500000 12500 == 2000

end UsGlobal.DelawareTransfer
