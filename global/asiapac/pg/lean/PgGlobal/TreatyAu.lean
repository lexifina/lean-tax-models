import PgGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! National PNG, Australia-PNG DTA, signed 24 May 1989, in force 29 December
1989; original Art.12(1)-(6), authorised Australian Act C2004A03913, Schedule 3:
https://www.legislation.gov.au/C2004A03913/asmade/text
Held owners/PG/au-pg-1989.pdf, SHA256
 a929abcf79c66a8daa136e0b848c33160cf6cc0bb5a5ebf4b0d8997667ed8b6c.
Art.12(2): "10 per cent of the gross amount of the royalties".
Art.12(3)(c)-(d): technical knowledge/information or assistance "ancillary
and subsidiary"; a generic service is not automatically a treaty royalty.
Art.12(1),(4),(5),(6): beneficial entitlement, source, effective PE/fixed-base
connection, ordinary payment basis and ordinary value are separate facts.
Current AU Treasury listing (held 27 November 2026) confirms this DTA and MLI
in force 1 December 2023. MLI Art.7(1) benefit eligibility is an input fact:
https://www.oecd.org/content/dam/oecd/en/topics/policy-sub-issues/beps-mli/multilateral-convention-to-implement-tax-treaty-related-measures-to-prevent-beps.pdf
MLI SHA256 f863f260005376b11f4677b60d6e5b51ac2947e582d2defc26170db42020c691.
The same 10% treaty cap applies to eligible 2025 and 2026 payments. Eligibility
includes the treaty rules effective for the payment date, not an inference
from an entity label. A declared ordinary amount receives the cap; any excess
continues under the domestic rule. Payment facts are in company.pgAuTreatyFacts,
indexed by the native zero-based paymentsAbroad index, so composition can
carry them with the company without changing a shared field registry.
-/

namespace PgGlobal.TreatyAu
open TaxKernel TaxKernel.Global Lean

def companyJson (g : CanonGlobal) : Json :=
  match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | .error _ => .null

def paymentJson (g : CanonGlobal) (i : Nat) : Json :=
  ((TaxKernel.K.«paymentsAbroad».arr (companyJson g))[i]?).getD .null

def factJson (g : CanonGlobal) (i : Nat) : Json :=
  let fs := (TaxKernel.K.«pgAuTreatyFacts».arr (companyJson g)).toList.filter
    fun j => TaxKernel.K.«paymentIndex».int j (-1) == (i : Int)
  match fs with | [j] => j | _ => .null

def claimed (g : CanonGlobal) (p : Payment) (i : Nat) : Bool :=
  let j := paymentJson g i
  -- This verified DTA exists in both rule years; omitted metadata is not a denial.
  let available := match j.getObjVal? TaxKernel.K.«treaty».name with
    | .ok _ => TaxKernel.K.«treaty».bool j
    | .error _ => true
  (p.kind == .services || p.kind == .royalty) &&
  TaxKernel.K.«recipientState».str j == "AU" && available

def eligible (g : CanonGlobal) (p : Payment) (i : Nat) : Bool :=
  let f := factJson g i
  claimed g p i && TaxKernel.K.«recipientState».str f == "AU" &&
  TaxKernel.K.«article12RoyaltyConfirmed».bool f && TaxKernel.K.«beneficiallyEntitled».bool f &&
  TaxKernel.K.«pngSourceConfirmed».bool f && TaxKernel.K.«noEffectivePeOrFixedBase».bool f &&
  TaxKernel.K.«treatyBenefitsEligible».bool f && TaxKernel.K.«ordinaryPaymentBasisConfirmed».bool f &&
  decide (0 <= TaxKernel.K.«ordinaryRoyaltyAmount».int f (-1)) &&
  decide (TaxKernel.K.«ordinaryRoyaltyAmount».int f <= p.amount)

def charge (w : Wht) (g : CanonGlobal) (p : Payment) (i : Nat) : Charge :=
  let c := w.chargeOf p i
  if !eligible g p i then c else
  let ordinary := TaxKernel.K.«ordinaryRoyaltyAmount».int (factJson g i)
  let rate := match w.ruleFor p with | some r => r.rateBp | none => 0
  -- Art.12(2): "10 per cent of the gross amount of the royalties"; round the payment once.
  let capped := w.round.ofTicks (1000 * ordinary + rate * pos (p.amount - ordinary))
  let due := min c.due capped
  { c with gross := due, due := due, statute := c.statute ++ "; Australia-PNG DTA Art.12(1)-(6): 10% cap on confirmed ordinary treaty royalties; domestic tax on excess; current treaty benefit eligibility supplied (MLI Art.7)" }

def charges (w : Wht) (g : CanonGlobal) : List Charge :=
  g.company.paymentsAbroad.zipIdx.map fun (p, i) => charge w g p i

def notes (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  if g.company.paymentsAbroad.zipIdx.any (fun (p, i) =>
    p.kind == .services && claimed g p i && !eligible g p i) then
    ["Australia-PNG DTA Art.12: service payment treaty royalty character, beneficial entitlement, source/PE connection, benefit eligibility, ordinary basis/value not fully established; treaty cap not computed"]
  else []

end PgGlobal.TreatyAu
