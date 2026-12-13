import CnhkGlobal.Pit

/-!
# Hong Kong 2025/26: property tax on rents and stamp duty on stock (1100, 4400)
(B: Cap. 112 and Cap. 117 texts not fetched; IRD/SDO tables.) IRO Part II s. 5: property tax 15 % of the net assessable value
(rent less a 20 % statutory allowance: 12 % of the rent). No tax on dividends, interest or capital gains of individuals.
Stamp Duty Ordinance Sch. 1 head 2 (1): 0.1 % on each side of a stock transfer (from 2023-11-17): the seller's half.
SDO s. 18A; official GovHK stamp-duty rates page (fetched 26 November 2026):
"Where the stamp duty calculated includes a fraction of $1, round-up the duty to the nearest $1."
The same page publishes "0.1% ... on every sold note and every bought note", effective
17 November 2023, unchanged on both year keys. https://www.gov.hk/en/residents/taxes/stamp/stamp_duty_rates.htm
Supplied transaction-date market value now raises the base of positive-priced sales under IRD U3/SOG/PN04A para. 2.
Statutory Hong Kong stock, valuation evidence, exemptions and other transfer instruments remain incomplete.
-/

namespace CnhkGlobal.Capital
open TaxKernel TaxKernel.Global

/-- IRO s. 5 (1A) (b) (i); official GovHK deductions page (1 April 2026):
"Only rates agreed to be paid and paid by you is deductible". The paid amount is net of
rates concessions and excludes Government rent. Both year texts retain this rule. -/
def rentRaw (g : CanonGlobal) (i : Nat) : Lean.Json :=
  match Salaries.jget g.raw "incomes" with
  | .arr a => (a[i]?).getD Lean.Json.null
  | _ => Lean.Json.null

def ownerRatesPaid (g : CanonGlobal) (i : Nat) : Int :=
  pos (Salaries.jnum (Salaries.jget (rentRaw g i) "ownerRatesPaid"))

def ownerRatesDeduction (g : CanonGlobal) (i : Nat) : Int :=
  if Salaries.jflag (rentRaw g i) "ownerAgreedToPayRates" == some true then ownerRatesPaid g i else 0

/-- IRO s. 7C (1), unchanged in both held year texts; official GovHK (1 April 2026):
"proved to the satisfaction of the Assessor ... irrecoverable" during the assessment year.
This input is the actual statutory finding, not a private statement that rent is overdue. -/
def irrecoverableRent (g : CanonGlobal) (i : Nat) : Int :=
  pos (Salaries.jnum (Salaries.jget (rentRaw g i) "irrecoverableRent"))

def rentalDebtDeduction (g : CanonGlobal) (i : Nat) : Int :=
  if Salaries.jflag (rentRaw g i) "assessorSatisfiedIrrecoverable" == some true then irrecoverableRent g i else 0

def rentAfterRates (g : CanonGlobal) (i : Nat) (amount : Int) : Int :=
  pos (pos (pos amount - rentalDebtDeduction g i) - ownerRatesDeduction g i)

def fam0 : Family :=
  { name := "1100 capital income (final/schedular)", covers := [.pit],
    run := fun _ g _ => if g.entity == .company then [] else
      ((g.incomes.zipIdx.filter fun (i, _) => i.kind == .rent && !i.foreign).map fun (i, k) =>
        charge .pit "Property tax (15 % of 80 % of rent)" i.amount (fun a => rentAfterRates g k a) (fun b => divR .down (1200 * b) BP) (event := s!"income {k + 1}") (level := .central) (statute := "IRO Cap. 112 s. 5 (1), s. 5 (1A) (b) (owner-paid rates then 20 % allowance), s. 5B (annual assessable consideration, including recovered deductions under s. 7C (2)); s. 7C (1) irrecoverable consideration established to Assessor")) }

/-- Official IRD U3/SOG/PN04A (11/2024), para. 2: "If the price paid is below the
market value ... stamp duty will be assessed based on the market value". Current GovHK rates
(29 May 2026) retain 0.1% from 17 November 2023, for both owned year keys.
The extra amount is a transaction-date valuation fact, not a rate or eligibility confirmation.
Para. 3 treats gifts as transfer instruments, not contract notes; that scope is not inferred. -/
def stockRaw (g : CanonGlobal) (i : Nat) : Lean.Json :=
  match Salaries.jget g.raw "disposals" with
  | .arr a => (a[i]?).getD Lean.Json.null
  | _ => Lean.Json.null

def stockMarketValue (g : CanonGlobal) (i : Nat) : Int :=
  pos (Salaries.jnum (Salaries.jget (stockRaw g i) "marketValue"))

def stockSaleBase (g : CanonGlobal) (i : Nat) (d : Disposal) : Int :=
  if d.proceeds > 0 then max d.proceeds (stockMarketValue g i) else pos d.proceeds

def fam1 : Family :=
  { name := "4400 securities transaction tax", covers := [.transactions],
    run := fun _ g _ => 
      ((g.disposals.zipIdx.filter fun (d, _) => [.listedShares, .unlistedShares].contains d.kind).map fun (d, k) =>
        charge .transactions "Stamp duty on stock transfers (seller 0.1 %)" (stockSaleBase g k d) pos (fun b => divR .up (10 * b) BP) (event := s!"disposal {k + 1}") (onDisposal := true) (statute := "Stamp Duty Ordinance Cap. 117 s. 18A (fractional dollar rounded up), Sch. 1 head 2 (1); consideration or transaction-date market value under IRD U3/SOG/PN04A para. 2")) }

def families : List Family := [fam0, fam1]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (g.disposals.zipIdx.filterMap fun (d, i) =>
    if [.listedShares, .unlistedShares].contains d.kind && d.proceeds ≤ 0 && stockMarketValue g i > 0 then
      some s!"CN-HK disposal {i + 1}: no positive consideration; gift, exchange or other transfer-instrument duty not computed (SDO Sch. 1 head 2; IRD U3/SOG/PN04A para. 3); seller contract-note duty does not establish zero liability"
    else none)
  ++ (g.incomes.zipIdx.filterMap fun (r, i) =>
    if g.entity != .company && r.kind == .rent && !r.foreign && ownerRatesPaid g i > 0 &&
        Salaries.jflag (rentRaw g i) "ownerAgreedToPayRates" != some true then
      some s!"CN-HK income {i + 1}: owner agreement to pay rates not established (IRO s. 5 (1A) (b) (i)); paid-rates deduction not applied; amount must exclude concession and Government rent"
    else none)
  ++ (g.incomes.zipIdx.filterMap fun (r, i) =>
    if g.entity == .company || r.kind != .rent || r.foreign then none
    else if irrecoverableRent g i > 0 && Salaries.jflag (rentRaw g i) "assessorSatisfiedIrrecoverable" != some true then
      some s!"CN-HK income {i + 1}: no Assessor finding established for declared irrecoverable rent (IRO s. 7C (1)); debt deduction not applied; unpaid rent alone is insufficient"
    else if rentalDebtDeduction g i > pos r.amount then
      some s!"CN-HK income {i + 1}: irrecoverable rent exceeds this property's annual consideration; excess {rentalDebtDeduction g i - pos r.amount} requires latest sufficient prior assessment (IRO s. 7C (3)); carryback/refund not computed"
    else none)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fam0.run [] { id := "t", household := { id := "t" }, incomes := [{ kind := .rent, amount := 100000 }] } []).map (·.due) == [12000]
#guard (fam1.run [] { id := "t", household := { id := "t" }, disposals := [{ kind := .listedShares, proceeds := 100000, cost := 1 }] } []).map (·.due) == [100]

end CnhkGlobal.Capital
