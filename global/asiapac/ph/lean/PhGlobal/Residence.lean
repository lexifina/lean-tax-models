import TaxKernel.Global
import TaxKernel.Global2

/-!
# PH: a non-resident alien adult (`resident: false` or `taxResident: false`), 2025 and 2026 keys (G-gfr2c-PH)

The model charged a non-resident the 10 % final tax on dividends that s. 24 (B) (2) sets for citizens and resident
aliens; `resident: false` changed nothing. NIRC s. 25 as amended by RA 12214 s. 5 (in force 2025-06-19; the same 20 %
stood in RA 8424 before it; read in the Official Gazette record, Global law corpus philippines/national/acts):
* s. 25 (A) (1): "A nonresident alien individual engaged in trade or business in the Philippines shall be subject to
  income tax under Section 24 of this Code on taxable income received from all sources within the Philippines. A
  nonresident alien individual who shall come to the Philippines and stay therein for an aggregate period of more than
  one hundred eighty (180) days during any calendar year shall be deemed a 'nonresident alien doing business in the
  Philippines'": pay, rent and interest are taxed as a resident's (graduated rates, 20 % final on interest);
* s. 25 (A) (2): dividends from a domestic corporation "shall be subject to an income tax of twenty-percent (20%) on
  the total amount thereof".

Taken as a non-resident alien engaged in trade or business: one employed in the Philippines for the year stays more
than 180 days. One who stays 180 days or less (s. 25 (B), 25 % of the gross) is not modelled: the record states no
days. A non-resident citizen (`nationality: "PH"`) is taxed under s. 24 and is left as before.

Scope (anything else is computed as before): one adult stated non-resident, not stated a citizen, every `incomes`
record paid from the Philippines (foreign-source income of a non-resident alien is not taxed, not modelled here). The
10 % charge on the domestic dividends is reversed and 20 % charged.
-/

namespace PhGlobal.Residence
open TaxKernel TaxKernel.Global Lean

def adult0 (hh : Json) : Json := (arrField hh "adults").toList.getD 0 Json.null

/-- One adult, stated non-resident (`resident: false`, or `taxResident: false` as the CXX concept layer names it),
and not stated a Philippine citizen. -/
def nonResAlien (hh : Json) : Bool :=
  (arrField hh "adults").size == 1 &&
    (!(boolField (adult0 hh) "resident" true) || !(boolField (adult0 hh) "taxResident" true)) &&
    strField (adult0 hh) "nationality" != "PH"

def incomeRecs (g : CanonGlobal) : Array Json :=
  if (arrField g.raw "incomes").size > 0 then arrField g.raw "incomes" else arrField g.household.raw "incomes"

def kindOf (j : Json) : String :=
  match strField j "kind" with
  | "dividends" => "dividend" | "rentalIncome" => "rent" | s => s

def foreignRec (j : Json) : Bool := boolField j "foreign" false || !(boolField j "payerResident" true)

def divs (g : CanonGlobal) : Int :=
  pos g.household.dividends +
    isum (((incomeRecs g).toList.filter (fun j => kindOf j == "dividend")).map (fun j => pos (intField j "amount")))

def inScope (g : CanonGlobal) : Bool :=
  g.entity == .household && nonResAlien g.household.raw && !(incomeRecs g).any foreignRec && divs g > 0

def family : TaxKernel.Global.Family :=
  { name := "non-resident alien engaged in trade or business (NIRC s. 25 (A))", covers := [],
    run := fun _ g _ =>
      if !inScope g then [] else
      let d := divs g
      [flatCharge .pit "Final tax on dividends at the 10 % of s. 24 (B) (2) (citizens and resident aliens), not a non-resident alien's"
         (-(divR .down (1000 * d) BP)) (base := d) (statute := "NIRC s. 24 (B) (2); s. 25 (A) (2)"),
       flatCharge .pit "Final tax on dividends of a non-resident alien engaged in trade or business (20 %)"
         (divR .down (2000 * d) BP) (base := d)
         (statute := "NIRC s. 25 (A) (1), (2) as amended by RA 12214 s. 5 (20 %, as in RA 8424)")] }

def withNR (m : GlobalModel) : GlobalModel := { m with families := m.families ++ [family] }

def dated (d : DatedModel) : DatedModel := { d with base := withNR d.base, years := d.years.map withNR }

end PhGlobal.Residence
