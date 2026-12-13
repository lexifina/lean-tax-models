import BtGlobal.Capital

/-!
# Bhutan 2026: tax on individuals' dividends and interest (1100; builder B15)

Research `y2026/research/bt.json` entry 0 and pit (reviewer R18, grade A). Income Tax Act of Bhutan 2025, in force
1 January 2026: s. 10 (2), s. 280 (1) and Schedule 1 para 7 (2)(b) make the 10 % withholding on individuals' interest and
dividends the tax on them; Schedule 3 para 8 exempts fixed-deposit interest up to Nu 400,000 and para 9 dividends up to
Nu 300,000 (the 1.x model's 2026 branch, `BtTax.compute2026`, reads them so for the household's own interest and
dividends). DRC public notification 16.12.2025 TDS table item 4: interest 10 % (ITA 2001: 5 %), item 5: dividends 10 %
for individuals. MoF notification 29.7.2026: the withholding on interest is "a provisional deduction" and applies only to
interest earned from 1 January 2026. Here: per person, 10 % of the domestic dividends above Nu 300,000 and of the domestic
ordinary domestic interest in full, with Schedule3 para8 limited to classified nonbusiness fixed deposits (one annual exemption shared by household and records). Schedule3 paras5/7 are applied only to their classified receipts. Section280(1) finality is retained; ss.281-282 withholding/prepayment mechanics are not computed.
-/

namespace BtGlobal.Y2026.Capital
open TaxKernel TaxKernel.Global

def dividendExempt : Int := 300000
def interestExempt : Int := 400000

def statute26 : String :=
  "Income Tax Act of Bhutan 2025 s. 10 (2), s. 280 (1), Schedule 1 para 7 (2)(b), Schedule 3 paras 8-9; DRC public notification 16.12.2025 TDS table items 4-5 (10 %); MoF notification 29.7.2026 (interest earned from 1.1.2026)"

/-- The domestic incomes of a kind of person `p` (0 = first adult). -/
def sumOf (g : CanonGlobal) (k : IncomeKind) (p : Nat) : Int :=
  ((g.incomes.filter fun i => i.kind == k && !i.foreign && i.person == p).map (·.amount)).foldl (· + ·) 0

def people (g : CanonGlobal) (k : IncomeKind) : List Nat :=
  ((g.incomes.filter fun i => i.kind == k && !i.foreign).map (·.person)).eraseDups

/-- The aggregate amount assigned to this person by the household PIT calculation. -/
def aggregateOf (g : CanonGlobal) (k : IncomeKind) (p : Nat) : Int :=
  let h := g.household
  let amount := if k == .dividend then h.dividends else h.interest
  if p >= h.adults.length then 0
  else if h.adults.length == 1 then amount
  else if p == 0 then half1 amount else half2 amount

/-- Schedule 3 paras 8-9: one exemption per individual per Income Year, shared by
household totals and itemized records. The aggregate's taxable amount is already in PIT. -/
def recordBase (aggregate exemption amount : Int) : Int :=
  pos (pos aggregate + pos amount - exemption) - pos (pos aggregate - exemption)

-- Schedule3 para8: "fixed deposit up to Nu. 400,000 ... by an individual not being a business".
def interestRecordBase26 (g : CanonGlobal) (p : Nat) : Int :=
  let records := (g.raw.getObjValAs? (Array Lean.Json) "incomes").toOption.getD #[]
  let split := (g.incomes.zipIdx.filter fun (i, _) =>
    i.kind == .interest && !i.foreign && i.person == p).foldl
    (fun (totals : Int × Int) (i, k) =>
      let raw := (records[k]?).getD (Lean.Json.mkObj [])
      if BtTax.fixedInterest2026 raw "" then (totals.1, totals.2 + pos i.amount)
      else (totals.1 + BtTax.interestTaxable2026 raw "" i.amount, totals.2)) (0, 0)
  let aggregateFixed := if BtTax.fixedInterest2026 g.household.raw (toString (p + 1)) then
    aggregateOf g .interest p else 0
  split.1 + recordBase aggregateFixed interestExempt split.2

def fam0 : Family :=
  { name := "1100 capital income (final/schedular)", covers := [.pit],
    run := fun _ g _ => if g.entity == .company then [] else
      ((people g .dividend).map fun p =>
        charge .pit "TDS on dividends (10 %)" (sumOf g .dividend p) (recordBase (aggregateOf g .dividend p) dividendExempt)
          (fun b => divR .down (1000 * b) BP) (event := s!"person {p + 1}") (level := .central) (statute := statute26))
      ++ ((people g .interest).map fun p =>
        charge .pit "TDS on interest (10 %)" (sumOf g .interest p) (fun _ => interestRecordBase26 g p)
          (fun b => divR .down (1000 * b) BP) (event := s!"person {p + 1}") (level := .central) (statute := statute26)) }

def families : List Family := [fam0]

def notes26 (g : CanonGlobal) : List String :=
  if g.incomes.any (fun i => (i.kind == .interest || i.kind == .dividend) && !i.foreign) then
    ["1100 BT 2026: ordinary individual interest is a final withholding payment (s.280(1)); Schedule3 para8 applies only to explicit nonbusiness fixedDeposit receipts, sharing one Nu400000 allowance per person with the household aggregate. btInterestKind/btInterestBusiness on records classify receipts; scheduledDeposit/withdrawableDeposit (para7) and governmentBond (para5) are exempt. ss.281-282 payment, withholding and prepayment exceptions are not additional annual charges"]
  else []

def g1 (xs : List Income) : CanonGlobal := { id := "t", household := { id := "t" }, incomes := xs }
-- ordinary interest 600,000: Schedule1 para7(2)(b) 10% of gross in 2026; 2025 PIT source unchanged.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fam0.run [] (g1 [{ kind := .interest, amount := 600000 }]) []).map (·.due) == [60000]
#guard (BtGlobal.Capital.fam0.run [] (g1 [{ kind := .interest, amount := 600000 }]) []).isEmpty
-- dividends 500,000: 10 % of 200,000 in 2026; progressive PIT on 470,000 in 2025
#guard (fam0.run [] (g1 [{ kind := .dividend, amount := 500000 }]) []).map (·.due) == [20000]
#guard (BtGlobal.Capital.fam0.run [] (g1 [{ kind := .dividend, amount := 500000 }]) []).map (·.due) == [20500]
-- the exemptions on both sides: 400,000 / 400,010 of interest, 300,000 / 300,010 of dividends
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fam0.run [] (g1 [{ kind := .interest, amount := 400000 }]) []).map (·.due) == [40000]
#guard (fam0.run [] (g1 [{ kind := .interest, amount := 400010 }]) []).map (·.due) == [40001]
#guard (fam0.run [] (g1 [{ kind := .dividend, amount := 300000 }]) []).map (·.due) == [0]
#guard (fam0.run [] (g1 [{ kind := .dividend, amount := 300010 }]) []).map (·.due) == [1]
-- per person: two adults with 300,000 of dividends each owe nothing
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fam0.run [] (g1 [{ kind := .dividend, amount := 300000 }, { kind := .dividend, amount := 300000, person := 1 }]) []).map (·.due) == [0, 0]
-- foreign income: nothing
#guard (fam0.run [] (g1 [{ kind := .interest, amount := 900000, foreign := true }]) []).isEmpty

/-! ## The 2026 PIT: the 1.x model's ITA 2025 branch (`BtTax.compute2026`), with the year forced to 2026 (a line dated
in 2026 without `"year"` reads as the household's default year). -/

def pit26 (args : List String) (c : HouseholdLine) : Lean.Json := (BtTax.country.computeWith args { c with year := 2026 }).toJson

def pitEvidence26 : String :=
  "Income Tax Act of Bhutan 2025, in force 1.1.2026 (s. 3; DRC public notification 16.12.2025 para 1.1; MoF notification 29.7.2026 on fixed-deposit interest): Schedule 1 para 1 slabs 0 to Nu 300,000, 5 % to 500,000, 10 % to 750,000, 15 % to 1.2 m, 20 % to 2 m, 25 % to 3.5 m, 30 % above; s. 44 employment deduction 15 % to Nu 150,000; s. 160 child credits; Schedule 3 paras 8-9 (interest to Nu 400,000, dividends to Nu 300,000 exempt; 10 % final withholding above). Computed by the 1.x model's 2026 branch (BtTax.compute2026, round D4), values confirmed by research bt pit (reviewer R18, A; builder B15)"

def hh (y : Nat) : HouseholdLine := { id := "t", year := y, adults := [{ wages := 1000000 }] }
def sur (o : Out) (k : String) : Int := (o.surtaxes.lookup k).getD 0
-- wages 1,000,000: 2026 s.44 taxable 850,000, tax 50,000; 2025 Rule 35(1)(a)(i) deducts 50,000 GPF, taxable 950,000, tax 107,500 (Part III s.14).
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (BtTax.country.computeWith [] (hh 2026)).incomeTax == 50000
#guard (BtTax.country.computeWith [] (hh 2025)).incomeTax == 107500
-- the year is forced: a household read as 2025 gets the 2026 tax through pit26
#guard ((pit26 [] (hh 2025)).getObjValAs? Int "incomeTax" |>.toOption) == some 50000
-- dividends 400,000: 2026 exempt to 300,000, 10 % above = 10,000 (no slab tax); 2025 exempt to 30,000, slab tax on 370,000 = 7,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sur (BtTax.country.computeWith [] { hh 2026 with adults := [{}], dividends := 400000 }) "finalWithholdingInterestDividends" == 10000
#guard (BtTax.country.computeWith [] { hh 2026 with adults := [{}], dividends := 400000 }).incomeTax == 0
#guard (BtTax.country.computeWith [] { hh 2025 with adults := [{}], dividends := 400000 }).incomeTax == 7000
-- ordinary interest 500,000: 2026 10% of gross = 50,000 (Schedule1 para7(2)(b)); 2025 PIT unchanged.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sur (BtTax.country.computeWith [] { hh 2026 with adults := [{}], interest := 500000 }) "finalWithholdingInterestDividends" == 50000
#guard (BtTax.country.computeWith [] { hh 2025 with adults := [{}], interest := 500000 }).incomeTax == 0
-- nothing changed below the threshold: wages 300,000 owe nothing in either year
#guard (BtTax.country.computeWith [] { hh 2026 with adults := [{ wages := 300000 }] }).incomeTax == 0
#guard (BtTax.country.computeWith [] { hh 2025 with adults := [{ wages := 300000 }] }).incomeTax == 0

end BtGlobal.Y2026.Capital
