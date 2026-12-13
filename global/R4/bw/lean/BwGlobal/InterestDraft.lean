import BwGlobal.PitYears
import BwGlobal.MF
import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Botswana interest classification, 2026/27

Income Tax Act 13/2026 (BURS Gazette 1 July 2026), ss. 14, 20, 133,
140(c), 141 and Schedule 1: investment interest is ordinary income except
for the specified final withholding on resident individuals' bank or building
society interest. Source: https://www.burs.org.bw/index.php/tax/tax-laws-2026?download=954:income-tax-act-amendment-2026
SHA256 8fb24f6a111dd07ad858c3fa36c814695797715a49f368b08051f0266672aede.

Scope: payer type and residence must be established for the final-tax exception;
other supported resident-company or individual payer interest enters ordinary
income, with any recorded domestic withheld tax credited once. Foreign and
unclassified payers, non-bank interest requiring pension or charitable deduction
interaction, and excess credits are unsupported. Instrument-specific exemptions
are not detected; bank or company interest can be charged without warning when
exemption facts are absent. The 2025 model and company tax are unchanged. No
unverified excess-credit rule is inferred from the cross-reference in s. 141(5).
-/

namespace BwGlobal.InterestDraft
open Lean TaxKernel TaxKernel.Global

structure Parts where
  ordinary : List (Nat × Int) := []
  bank : Int := 0
  paid : Int := 0
  paidBy : List (Nat × Int) := []
  unknown : Bool := false
  missingPaid : Bool := false
  deriving Inhabited

def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok Json.null => false | .ok _ => true | .error _ => false

def val (j : Json) (k : String) : Json := j.getObjValD k

def addPart (c : HouseholdLine) (p : Parts) (j : Json) (amount : Int) (person : Nat)
    (_isAggregate : Bool := false) : Parts :=
  if amount == 0 then p else
  if amount < 0 || person >= c.adults.length then { p with unknown := true } else
  let payer := TaxKernel.K.«payer».str j
  let resident := TaxKernel.K.«payerResident».has j && TaxKernel.K.«payerResident».bool j
  let paidGiven := TaxKernel.K.«withheld».has j
  let paid := TaxKernel.K.«withheld».int j
  if !resident then { p with unknown := true }
  else if payer == "bank" then
    if paidGiven && paid != divR .down (1000 * amount) BP then { p with unknown := true }
    else { p with bank := p.bank + amount }
  else if payer == "company" || payer == "individual" then
    if c.pensionContributions != 0 || c.charitable != 0 || paid < 0 || paid > amount then
      { p with unknown := true }
    else { p with ordinary := p.ordinary ++ [(person, amount)], paid := p.paid + paid,
                  paidBy := p.paidBy ++ [(person, paid)],
                  missingPaid := p.missingPaid || !paidGiven }
  else { p with unknown := true }

def rawParts (c : HouseholdLine) : Parts := Id.run do
  let md := val c.raw "__bwInterest"
  let hasMeta := TaxKernel.K.«__bwInterest».has c.raw
  let agg := if hasMeta then TaxKernel.K.«aggregate».int md else c.interest
  let payers := if hasMeta then val md "payer" else val (val c.raw "incomePayers") "interest"
  let records := if hasMeta then (TaxKernel.K.«records».arr md).toList else []
  let mut p : Parts := {}
  if c.adults.length == 1 then p := addPart c p payers agg 0 true
  else if c.adults.length == 2 then
    if agg != 0 && TaxKernel.K.«withheld».has payers then p := { p with unknown := true }
    else
      p := addPart c p payers (half1 agg) 0 true
      p := addPart c p payers (half2 agg) 1 true
  else if agg != 0 then p := { p with unknown := true }
  for j in records do
    if TaxKernel.K.«kind».str j == "interest" then
      p := addPart c p j (TaxKernel.K.«amount».int j) (TaxKernel.K.«person».nat j)
  return p

def amountFor (ps : List (Nat × Int)) (i : Nat) : Int :=
  sumInts ((ps.filter (fun p => p.1 == i)).map (fun p => p.2))

def excessivePeople (c : HouseholdLine) (p : Parts) : List Nat :=
  c.adults.zipIdx.filterMap fun (a, i) =>
    let share (x : Int) : Int :=
      if c.adults.length == 1 then x else if i == 0 then half1 x else half2 x
    let gross := BwTax.ordinaryGross a.wages a.selfEmployment a.pension (share c.rentalIncome)
    let grossWithInterest := BwTax.ordinaryGross a.wages a.selfEmployment
      (a.pension + amountFor p.ordinary i) (share c.rentalIncome)
    let retirement := share c.pensionContributions
    let before := BwTax.personTax (BwTax.personTI gross retirement)
    let after := BwTax.personTax (BwTax.personTI grossWithInterest retirement)
    if amountFor p.paidBy i > after - before then some i else none

def withOrdinary (c : HouseholdLine) (ps : List (Nat × Int)) : HouseholdLine :=
  { c with interest := 0, adults := c.adults.zipIdx.map fun (a, i) =>
      { a with pension := a.pension + amountFor ps i } }

def note (p : Parts) (excess : Bool) : List String :=
  (if p.unknown then ["Some interest is unsupported: payer, residence, exemption or deduction facts are incomplete"] else []) ++
  (if p.missingPaid then ["Actual withholding on non-bank interest is unknown; no withholding credit is claimed"] else []) ++
  (if excess then ["Non-bank interest with excess withholding credit is unsupported pending clarification of the statutory cross-reference"] else [])

/-- The 2026/27 PIT before the interest split: `BwGlobal.Y2026.pit26` is `BwTax.out` for residents and taxes a
non-resident adult (`resident = false`) at the Income Tax Act 2026 Schedule 1 Part I para 1 non-resident table. -/
def out (c : HouseholdLine) : Out :=
  if c.interest == 0 then BwGlobal.Y2026.pit26 c else
  let p := rawParts c
  if !p.unknown && p.ordinary.isEmpty && p.bank == c.interest then BwGlobal.Y2026.pit26 c else
  let excessive := excessivePeople c p
  let excess := !excessive.isEmpty
  let ordinary := p.ordinary.filter fun part => !(excessive.contains part.1)
  let taxed := BwGlobal.Y2026.pit26 (withOrdinary c ordinary)
  let paid := sumInts ((p.paidBy.filter fun part => !(excessive.contains part.1)).map (·.2))
  let final := divR .down (1000 * (c.dividends + p.bank)) BP
  { taxed with
    incomeTax := taxed.incomeTax - paid,
    surtaxes := taxed.surtaxes.filter (fun x => x.1 != "finalWithholdingInterestDividends") ++
      [("finalWithholdingInterestDividends", final), ("nonFinalInterestWithholdingPaid", paid)],
    detail := taxed.detail ++ [Out.d "nonFinalInterestWithholdingCredit" paid],
    unsupported := note p excess }

def metadata (g : CanonGlobal) : Json :=
  Json.mkObj [("aggregate", toJson g.household.interest),
    ("payer", val (val g.raw "incomePayers") "interest"),
    ("records", Json.arr (TaxKernel.K.«incomes».arr g.raw))]

def scopedModel (m : GlobalModel) : GlobalModel :=
  { m with
    route := fun g => let c := m.route g
      if g.entity == .company then { c with raw := c.raw.setObjVal! TaxKernel.K.«__bwCompany».name (Json.bool true) }
      else { c with raw := (c.raw.setObjVal! TaxKernel.K.«__bwCompany».name (Json.bool false)).setObjVal! TaxKernel.K.«__bwInterest».name (metadata g) },
    pit := fun args c => if TaxKernel.K.«__bwCompany».bool c.raw then m.pit args c else (out c).toJson,
    unsupported := fun args g => m.unsupported args g ++
      (if g.entity == .company then [] else
        let c := m.route g
        if c.interest == 0 then [] else
        let c1 := { c with raw := c.raw.setObjVal! TaxKernel.K.«__bwInterest».name (metadata g) }
        let p := rawParts c1
        if !p.unknown && p.ordinary.isEmpty && p.bank == c.interest then []
        else (out c1).unsupported) }

def dated (d : DatedModel) : DatedModel :=
  { d with years := d.years.map fun m => if (toString m.year) == "2026" then scopedModel m else m }

def country : Country :=
  { BwGlobal.PitYears.country with
    compute := fun c => if c.year == 2026 then out c else BwGlobal.PitYears.out25 c,
    computeWith := fun _ c => if c.year == 2026 then out c else BwGlobal.PitYears.out25 c }

def legacyMain (args : List String) : IO UInt32 := worldMain country args

end BwGlobal.InterestDraft
