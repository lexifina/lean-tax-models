import BtGlobal.Pit
import TaxKernel.Global2.Lease
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Bhutan 2025: annual personal dividend income and limited-liability interest

Income Tax Act of the Kingdom of Bhutan 2001, Fourth Edition (official DRC copy,
November 2024 upload), SHA256 ef70913c8be75bb134232aa604eeb2025b62a54f4816a4d23fd140fd3a3b66cd.
Part III s.13.1: "total income derived from sources under sections 5, 6, 8 and 11
excluding allowable deductions"; s.13.2: "taxed as per the tax rates under Section 14".
Dividend income is s.8; s.8.3 and Rules Fifth Edition r.35(3)(b) exempt the first
Nu.30,000 per taxpayer per annum. Ordinary personal interest is outside those sources
after repeal of s.4.2(d)/s.9. Resident household treatment needs no confirmation field.
Part IV s.13.2 limits final dividend tax, "10 per cent of the gross amount", to persons
under limited tax liability. Section 14.2 final interest, "5 per cent on the gross
amount", concerns "non-residents not being a Bhutanese citizen"; s.14.1 identifies
financial-institution account interest. Explicit nonresident noncitizen facts select
these exceptions. Interest paid by a bank is represented by the existing payer field.
Part III s.15.1 adjusts prepaid/withheld tax against final liability: nonfinal TDS is
not another annual tax. Withheld cash flows are not computed here.
ITA 2025 ss.2-4 preserve these rules for 2025, then replace them from 1 January 2026.
Both-year source versions, full URLs, conditions and checks: owners/BT/AUDIT_CAPITAL.md.
-/

namespace BtGlobal.Capital
open TaxKernel TaxKernel.Global

/-- Nonresident noncitizens are an explicit exception to ordinary household treatment. -/
def limitedRecipient (g : CanonGlobal) (p : Nat) : Bool :=
  let facts := adultNationality g p
  facts.resident == some false && facts.national? (TaxKernel.Global.CountryIn.code TaxKernel.Global.Iso3166.BT) == some false

/-- A stated nonresident without citizenship facts has no determined capital regime. -/
def unresolvedRecipient (g : CanonGlobal) (p : Nat) : Bool :=
  let facts := adultNationality g p
  facts.resident == some false && (facts.national? (TaxKernel.Global.CountryIn.code TaxKernel.Global.Iso3166.BT)).isNone

def recordSum (g : CanonGlobal) (kind : IncomeKind) (p : Nat) : Int :=
  isum ((g.incomes.filter fun i => i.kind == kind && !i.foreign && i.person == p).map (·.amount))

/-- MF routes rent records into PIT. Use that same rent total when evaluating the
dividend increment, so its progressive band and deduction limits include routed rent. -/
def householdWithRent (g : CanonGlobal) : HouseholdLine :=
  let rent := isum ((g.incomes.filter (·.kind == .rent)).map (·.amount))
  { g.household with rentalIncome := g.household.rentalIncome + rent }

def dividendCharges (args : List String) (g : CanonGlobal) : List Charge :=
  let h := householdWithRent g
  h.adults.zipIdx.flatMap fun (_, p) =>
    let aggregate := BtTax.share2025 h h.dividends p
    let records := recordSum g .dividend p
    let limited := limitedRecipient g p
    let unresolved := unresolvedRecipient g p
    if records == 0 && (!(limited || unresolved) || aggregate == 0) then [] else
    let before := BtTax.personAt2025 (args.contains "--printed") h p aggregate
    let after := BtTax.personAt2025 (args.contains "--printed") h p
      (if limited || unresolved then 0 else aggregate + records)
    let finalTax := if limited then divR .down (1000 * pos (aggregate + records)) BP else 0
    let change := after.2.1 + after.2.2 - before.2.1 - before.2.2 + finalTax
    [flatCharge .pit "Annual dividend income tax adjustment" change
      (event := s!"person {p + 1}") (base := aggregate + records)
      (statute := if limited then "ITA 2001 Part IV s.13.2 (10% final); remove dividend from Part III tax"
        else if unresolved then "ITA 2001 Parts III-IV: nonresident citizenship not given; dividend charge not computed"
        else "ITA 2001 Part III ss.8,13,14,14A; Rules r.35(3)(b), one annual Nu.30,000 exemption per taxpayer")]

def bankPayer (j : Lean.Json) : Bool :=
  TaxKernel.K.«payer».str j == "bank" && jsonBool? j "payerResident" != some false

def recordBank (g : CanonGlobal) (k : Nat) : Bool :=
  bankPayer ((TaxKernel.K.«incomes».arr g.raw)[k]?.getD Lean.Json.null)

def aggregateBank (g : CanonGlobal) : Bool :=
  match g.raw.getObjVal? TaxKernel.K.«incomePayers».name with
  | .ok payers => match payers.getObjVal? TaxKernel.K.«interest».name with
    | .ok payer => bankPayer payer
    | _ => false
  | _ => false

def interestCharges (g : CanonGlobal) : List Charge :=
  ((g.incomes.zipIdx.filter fun (i, k) => i.kind == .interest && !i.foreign &&
      i.person < g.household.adults.length && limitedRecipient g i.person && recordBank g k).map fun (i, k) =>
    charge .pit "Final tax on nonresident interest (5 %)" i.amount pos (fun b => divR .down (500 * b) BP)
      (event := s!"income {k + 1}") (record := some k) (statute := "ITA 2001 Part IV ss.14.1-14.2 (financial institution; nonresident noncitizen)"))
  ++ (g.household.adults.zipIdx.filterMap fun (_, p) =>
    let amount := BtTax.share2025 g.household g.household.interest p
    if amount <= 0 || !limitedRecipient g p || !aggregateBank g then none else
    some (charge .pit "Final tax on nonresident interest (5 %)" amount pos (fun b => divR .down (500 * b) BP)
      (event := s!"aggregate interest person {p + 1}") (statute := "ITA 2001 Part IV ss.14.1-14.2 (financial institution; nonresident noncitizen)")))

def fam0 : Family :=
  { name := "1100 capital income (final/schedular)", covers := [.pit],
    run := fun args g _ => if g.entity == .company then [] else dividendCharges args g ++ interestCharges g }

def families : List Family := [fam0]
def absent : List Absent := []
def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if g.entity == .company then [] else
  (if g.incomes.any (fun i => (i.kind == .interest || i.kind == .dividend) && !i.foreign &&
      i.person >= g.household.adults.length) then
    ["1100 BT 2025: capital-income record has no matching adult; not computed"] else [])
  ++ (if g.household.adults.zipIdx.any (fun (_, p) => unresolvedRecipient g p &&
      (BtTax.share2025 g.household (g.household.dividends + g.household.interest) p != 0 ||
       recordSum g .dividend p != 0 || recordSum g .interest p != 0)) then
    ["1100 BT 2025: nonresident capital recipient citizenship is missing; capital tax not computed"] else [])
  ++ (if (g.incomes.zipIdx.any fun (i, k) => i.kind == .interest && !i.foreign &&
      limitedRecipient g i.person && !recordBank g k) ||
      (g.household.adults.zipIdx.any fun (_, p) => limitedRecipient g p &&
        BtTax.share2025 g.household g.household.interest p != 0 && !aggregateBank g) then
    ["1100 BT 2025: nonresident interest payer is not established as a domestic financial institution (payer=bank); not computed"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fam0.run [] { id := "t", household := { id := "t" }, incomes := [{ kind := .interest, amount := 100000 }] } []).isEmpty

end BtGlobal.Capital
