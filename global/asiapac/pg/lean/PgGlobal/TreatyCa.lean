import PgGlobal.TreatyAu

/- Canada-PNG Agreement, signed 16 October 1987, Art.12(1)-(6).
Official Department of Finance text:
https://www.canada.ca/en/department-finance/programs/tax-policy/tax-treaties/country/papua-new-guinea-agreement-1987.html
Held
SHA256 0bdf503fa74cd236c80fee8dc12406d8bf6e883222ab3764543d4e34df877e35.operative text read from copy.
Art.12(2): "the tax so charged shall not exceed 10 per cent of the gross
amount of the royalties". Art.12(3)(c)-(d): "the supply of scientific,
technical, industrial or commercial knowledge or information"; assistance
must be "ancillary and subsidiary". Art.12(4) also excludes an effective
connection with "business activities referred to under subparagraph (c)
of paragraph 1 of Article 7".

This conditional cap has the same rate for 2025 and 2026, only when payment-date
in-force and benefit eligibility are expressly confirmed. Resident recipient,
royalty character, beneficial ownership, PNG source, absence of effective
PE/fixed-base and Art.7(1)(c) business connection, and ordinary basis/value
are input flags. Current treaty eligibility and royalty classification are
not adjudicated. Missing facts leave the domestic computation in place.
Excess over ordinary value retains domestic treatment under Art.12(6).
Facts are keyed by zero-based paymentIndex in company.pgCaTreatyFacts.
-/
namespace PgGlobal.TreatyCa
open TaxKernel TaxKernel.Global Lean

def factJson (g : CanonGlobal) (i : Nat) : Json :=
  let fs := (arrField (PgGlobal.TreatyAu.companyJson g) "pgCaTreatyFacts").toList.filter
    fun j => intField j "paymentIndex" (-1) == (i : Int)
  match fs with | [j] => j | _ => .null

def claimed (g : CanonGlobal) (p : Payment) (i : Nat) : Bool :=
  let j := PgGlobal.TreatyAu.paymentJson g i
  let available := match j.getObjVal? "treaty" with
    | .ok _ => boolField j "treaty"
    | .error _ => boolField (factJson g i) "treatyInForceConfirmed"
  (p.kind == .services || p.kind == .royalty) &&
  strField j "recipientState" == "CA" && available

def eligible (g : CanonGlobal) (p : Payment) (i : Nat) : Bool :=
  let f := factJson g i
  claimed g p i && strField f "recipientState" == "CA" &&
  boolField f "treatyInForceConfirmed" && boolField f "article12RoyaltyConfirmed" &&
  boolField f "beneficiallyEntitled" && boolField f "pngSourceConfirmed" &&
  boolField f "noEffectivePeOrFixedBase" && boolField f "noArticle7ConnectedBusinessActivities" &&
  boolField f "treatyBenefitsEligible" && boolField f "ordinaryPaymentBasisConfirmed" &&
  decide (0 <= intField f "ordinaryRoyaltyAmount" (-1)) &&
  decide (intField f "ordinaryRoyaltyAmount" <= p.amount)

def charge (w : Wht) (g : CanonGlobal) (p : Payment) (i : Nat) : Charge :=
  let c := PgGlobal.TreatyAu.charge w g p i
  if !eligible g p i then c else
  let ordinary := intField (factJson g i) "ordinaryRoyaltyAmount"
  let rate := match w.ruleFor p with | some r => r.rateBp | none => 0
  -- Art.12(2): "10 per cent of the gross amount of the royalties"; 2025/2026 eligible payments.
  let capped := w.round.ofTicks (1000 * ordinary + rate * pos (p.amount - ordinary))
  let due := min c.due capped
  { c with gross := due, due := due, statute := c.statute ++ "; Canada-PNG Agreement Art.12(1)-(6): confirmed eligible ordinary royalties capped at 10%; domestic treatment of excess; payment-date eligibility supplied" }

def charges (w : Wht) (g : CanonGlobal) : List Charge :=
  g.company.paymentsAbroad.zipIdx.map fun (p, i) => charge w g p i

def notes (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  if g.company.paymentsAbroad.zipIdx.any (fun (p, i) =>
    p.kind == .services && strField (PgGlobal.TreatyAu.paymentJson g i) "recipientState" == "CA" &&
    !eligible g p i) then
    ["Canada-PNG Agreement Art.12: royalty character, recipient/beneficial ownership, source, PE/fixed-base or Art.7 business connection, ordinary value and payment-date eligibility not fully established; treaty cap not computed"]
  else []

end PgGlobal.TreatyCa
