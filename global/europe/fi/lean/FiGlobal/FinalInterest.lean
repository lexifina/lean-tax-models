import FiGlobal.Pit
import FiGlobal.Model
import FiGlobal.Y2026.Model
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! National Finland,2025/2026: Act1341/1990 sections3,4,6;TVL139;484/2012 section2(1).
Official https://www.finlex.fi/fi/lainsaadanto/1990/1341, version2025-06-27,
fetched2026-11-27, SHA2565a292f0546ae75051264a20aa47378b58db9e09e02112e484053ab5b2d1e7167.
Section6 (rate29December2011/1519;rounding26October2001/904):
"Korkotulon lähdevero on 30 prosenttia talletukselle tai joukkovelkakirjalainalle maksetusta korosta."
"Korkotulon lähdevero lasketaan jokaisesta maksetusta korkoerästä täysin kymmenin sentein siten,
että yli menevät sentit jätetään lukuun ottamatta."

fiFinalSourceInterest is a confirmed qualifying gross amount already included in household.interest.
Resident/product, ordinary public deposit or eligible bond, source collection and all statutory
exclusions are input facts; qualifying equity-savings-account deposits are excluded by section4.
Other/foreign TVL interest is not automatically classified. fiFinalSourceInterestPayments supplies
positive EUR payment amounts summing exactly to the classified part. Each payment is taxed at30%
and truncated to0.10EUR before summation. Without consistent payment facts source tax is uncomputed;
TVL139 still excludes the classified income and Yle uses the remaining ordinary income.
Foreign-currency conversion must already be supported by the supplied EUR values; it is not inferred.
Companies and other policy years are outside this profile. Charge amounts retain the global
whole-EUR contract; finalSourceInterestTaxCents reports the statutory ten-cent sum separately.
TVL source/version/hash beside Household.finalSourceInterestOf; Yle official
https://www.finlex.fi/fi/lainsaadanto/2012/484, version2024-12-19,
SHA2564ffb7aff043ad90439a64cbfd06f60a65f914d71e5711cfe1cd1a1e38dedab64:
"puhtaan ansiotulon ja puhtaan pääomatulon". No annual rate or threshold is carried between years.
-/
namespace FiGlobal.FinalInterest
open TaxKernel TaxKernel.Global Lean

def paymentsOf (c : HouseholdLine) : Option (List Int) :=
  if c.year != 2025 && c.year != 2026 then none else
  let source := FiTax.finalSourceInterestOf c
  let raw := (TaxKernel.K.«fiFinalSourceInterestPayments».arr c.raw).toList
  let ps := raw.map fun j => FiTax.centsField (Json.mkObj [("amount", j)]) "amount" 0
  if source > 0 && !ps.isEmpty && ps.all (fun x => x > 0) && isum ps == source
  then some ps else none

def taxCents (c : HouseholdLine) : Int :=
  match paymentsOf c with
  | none => 0
  | some ps => isum (ps.map fun p => 10 * divR .down (3000 * p) (BP * 10)) --section6:30%;fullten-cents;2025/2026.

def statute : String :=
  "Act1341/1990 sections3,4,6: qualifying final-source interest;30%eachpayment,truncate0.10EUR;TVL139 exemptsfromordinarycapitalincome"

def family : Family :=
  { name := "Korkotulon lähdevero", covers := [.pit], run := fun _args g _previous =>
      if g.entity == .company || (paymentsOf g.household).isNone then [] else
      [flatCharge .pit "Korkotulon lähdevero" (FiTax.toEur (taxCents g.household))
        (base := FiTax.toEur (FiTax.finalSourceInterestOf g.household)) (statute := statute)] }

def attach (c : HouseholdLine) (j : Json) : Json :=
  if FiTax.finalSourceInterestOf c <= 0 then j else
  let d : Json := match j.getObjVal? TaxKernel.K.«detail».name with | .ok (.obj o) => .obj o | _ => Json.mkObj []
  let d := d.setObjVal! TaxKernel.K.«finalSourceInterestCents».name (toJson (FiTax.finalSourceInterestOf c))
  let d := d.setObjVal! TaxKernel.K.«finalSourceInterestTaxComputed».name (toJson (paymentsOf c).isSome)
  let d := d.setObjVal! TaxKernel.K.«finalSourceInterestTaxCents».name (toJson (taxCents c))
  let notices := (TaxKernel.K.«unsupported».arr j).filter fun item =>
    item != Json.str "Source-taxed interest is outside ordinary TVL income; separate source-tax payment amounts are accounted for in the global profile with supplied payment facts."
  (j.setObjVal! TaxKernel.K.«detail».name d).setObjVal! TaxKernel.K.«unsupported».name (.arr notices)

def wrap (m : GlobalModel) : GlobalModel :=
  { m with
    pit := (fun args c => attach c (m.pit args c)),
    families := m.families ++ [family],
    unsupported := fun args g => m.unsupported args g ++
      (if g.entity != .company && FiTax.finalSourceInterestOf g.household > 0 && (paymentsOf g.household).isNone then
       ["Classified final-source interest is outside TVL capital income; source tax is uncomputed without positive EUR payment amounts summing to fiFinalSourceInterest."] else []) }

def dated (d : DatedModel) : DatedModel :=
  { base := wrap d.base, years := d.years.map wrap }
end FiGlobal.FinalInterest
