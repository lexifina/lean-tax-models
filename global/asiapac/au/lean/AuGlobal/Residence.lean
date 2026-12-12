import TaxKernel.Global
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# AU: a non-resident adult (`household.adults[0].resident = false`), income years from 2024-25 (G-gfr2-AU)

The model computes every household as an Australian resident. For a foreign resident the law charges otherwise
(Federal Register of Legislation compilations in force 1 July 2026, held as `exchange/law/AU/`):
* Income Tax Rates Act 1986 Sch. 7 Part II cl. 1: "Tax rates for non-resident taxpayers for the 2024-25 year of income
  or a later year of income ... 1 does not exceed $135,000 The second resident personal tax rate 2 exceeds $135,000 but
  does not exceed $190,000 The third resident personal tax rate 3 exceeds $190,000 45%": 30 % from the first dollar
  (no tax-free threshold), 37 %, 45 %, on wages and rent (taxable income).
* ITAA 1936 s. 128B (2), (3) (ga), (4), (5) and s. 128D: dividends paid by a resident company and interest paid by a
  resident to a non-resident bear withholding tax and are "not assessable income and ... not exempt income"; the franked
  part of a dividend is outside withholding tax (s. 128B (3) (ga)) and is equally not assessable (s. 128D), so no
  gross-up and no franking tax offset. Income Tax (Dividends, Interest and Royalties Withholding Tax) Act 1974 s. 7:
  "(a) in respect of income to which subsection 128B(4) of the Assessment Act applies—30%; and (b) in respect of
  income to which subsection (5) of that section applies—10%".
* ITAA 1936 s. 251U (1) (d): a person who "during the whole of that period ... was a non-resident" is a prescribed
  person, not liable to the Medicare levy (nor the surcharge).
* The low income tax offset (ITAA 1997 s. 61-110) is for Australian residents only: no offset is applied.

Franking follows the model's own convention: a dividend is franked in full at `frankingRate` (default 30 %) unless
`frankingRate` is 0 (unfranked), or `frankingCredit` is declared (franked part = credit x (1 - rate) / rate).
Scope (anything else is computed as before): one adult stated non-resident for the whole year, no children, wages and
the household's dividends, interest and rent (aggregates or `incomes` records of those kinds) only, no
self-employment, pension, capital gains, disposals, charitable or pension contributions, no HELP debt; income paid
from abroad (`foreign`, or `payerResident: false`) is not Australian-source and is not charged. The resident income
tax lines (1100) the model computed are reversed in one line and the non-resident charges added.
-/

namespace AuGlobal.Residence
open TaxKernel TaxKernel.Global Lean

def adult0 (hh : Json) : Json := (TaxKernel.K.«adults».arr hh).toList.getD 0 Json.null

def nonResAdult (hh : Json) : Bool :=
  (TaxKernel.K.«adults».arr hh).size == 1 && !(TaxKernel.K.«resident».bool (adult0 hh) true)

def incomeRecs (g : CanonGlobal) : Array Json :=
  if (TaxKernel.K.«incomes».arr g.raw).size > 0 then TaxKernel.K.«incomes».arr g.raw else TaxKernel.K.«incomes».arr g.household.raw

def kindOf (j : Json) : String :=
  match TaxKernel.K.«kind».str j with
  | "dividends" => "dividend" | "rentalIncome" => "rent" | s => s

def foreignRec (j : Json) : Bool := TaxKernel.K.«foreign».bool j false || !(TaxKernel.K.«payerResident».bool j true)

def payerFacts (g : CanonGlobal) (k : String) : Json :=
  match g.raw.getObjVal? TaxKernel.K.«incomePayers».name with
  | .ok o => (match o.getObjVal? k with | .ok f => f | _ => Json.null)
  | _ => Json.null

def inScope (g : CanonGlobal) : Bool :=
  let h := g.household.raw
  let a := adult0 h
  g.entity == .household && nonResAdult h && (TaxKernel.K.«children».arr h).size == 0 &&
    TaxKernel.K.«selfEmployment».int a == 0 && TaxKernel.K.«pension».int a == 0 && g.household.capitalGains == 0 &&
    TaxKernel.K.«charitable».int h == 0 && TaxKernel.K.«pensionContributions».int h == 0 && g.disposals.isEmpty &&
    !(TaxKernel.K.«helpDebt».bool a false) &&
    (incomeRecs g).all (fun j => ["dividend", "interest", "rent"].contains (kindOf j))

/-- The franked part of a dividend `d` (the model's convention, see the module doc); `rate` in basis points. -/
def frankedPart (d rate : Int) (declared : Option Int) : Int :=
  match declared with
  | some fc => if rate ≤ 0 then 0 else min (pos d) (pos fc * (10000 - rate) / rate)
  | none => if rate ≤ 0 then 0 else pos d

def jInt? (j : Json) (k : String) : Option Int :=
  match j.getObjVal? k with | .ok _ => some (intField j k) | _ => none

/-- (unfranked dividends, interest, rent) with an Australian source. -/
def amounts (g : CanonGlobal) : Int × Int × Int :=
  let h := g.household
  let hr := h.raw
  let rate := TaxKernel.K.«frankingRate».int (adult0 hr) (TaxKernel.K.«frankingRate».int hr 3000)
  let dA := if foreignRec (payerFacts g "dividends") then 0 else pos h.dividends
  let unfA := dA - frankedPart dA rate (jInt? hr "frankingCredit")
  let rs := (incomeRecs g).toList.filter (fun j => !foreignRec j)
  let unfR := isum ((rs.filter (fun j => kindOf j == "dividend")).map fun j =>
    let d := pos (TaxKernel.K.«amount».int j)
    d - frankedPart d (TaxKernel.K.«frankingRate».int j rate) (jInt? j "frankingCredit"))
  let sumK := fun (k : String) => isum ((rs.filter (fun j => kindOf j == k)).map (fun j => pos (TaxKernel.K.«amount».int j)))
  (unfA + unfR,
   (if foreignRec (payerFacts g "interest") then 0 else pos h.interest) + sumK "interest",
   pos h.rentalIncome + sumK "rent")

/-- Income Tax Rates Act 1986 Sch. 7 Part II (2024-25 and later): 30 % to 135,000, 37 % to 190,000, 45 % above. -/
def nrScale (ti0 : Int) : Int :=
  let ti := pos ti0
  (30 * min ti 135000 + 37 * (pos (min ti 190000 - 135000)) + 45 * pos (ti - 190000)) / 100

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard nrScale 130409 = 39122 ∧ nrScale 200000 = 40500 + 20350 + 4500

def nrCharges (g : CanonGlobal) : List Charge :=
  let w := pos (TaxKernel.K.«wages».int (adult0 g.household.raw))
  let (u, i, r) := amounts g
  [flatCharge .pit "Income tax, foreign resident rates (wages and rent; no tax-free threshold)" (nrScale (w + r))
     (base := w + r) (statute := "Income Tax Rates Act 1986 Sch. 7 Part II cl. 1"),
   flatCharge .pit "Dividend withholding tax 30 % (unfranked part; franked part not assessable)" (u * 30 / 100)
     (base := u) (statute := "ITAA 1936 ss. 128B (3) (ga), (4), 128D; Income Tax (Dividends, Interest and Royalties Withholding Tax) Act 1974 s. 7 (a)"),
   flatCharge .pit "Interest withholding tax 10 %" (i * 10 / 100) (base := i)
     (statute := "ITAA 1936 ss. 128B (2), (5), 128D; Income Tax (Dividends, Interest and Royalties Withholding Tax) Act 1974 s. 7 (b)")]

def family (y : Nat) : Family :=
  { name := "foreign resident individual (ITRA 1986 Sch. 7 Part II; ITAA 1936 ss. 128B, 128D, 251U)", covers := [],
    run := fun _ g prev =>
      if y < 2025 || !inScope g then [] else
      let resIT := isum ((prev.filter (·.oecd == .pit)).map (·.due))
      [flatCharge .pit "Income tax and Medicare levy computed as for a resident, not charged to a foreign resident" (-resIT)
         (statute := "Income Tax Rates Act 1986 Sch. 7 Part II; ITAA 1936 ss. 128D, 251U (1) (d)")] ++ nrCharges g }

def withNR (m : GlobalModel) : GlobalModel :=
  { m with families := m.families ++ [family (m.year.toNat?.getD 2025)] }

def dated (d : DatedModel) : DatedModel := { d with base := withNR d.base, years := d.years.map withNR }

end AuGlobal.Residence
