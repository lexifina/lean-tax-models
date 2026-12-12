import UsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Texas franchise tax on stated amounts: the `txFranchise` computation (usb3b, 30 Nov 2026)

The official statutes site (statutes.capitol.texas.gov) serves the build server only a script shell, also from its
an archived copy, except Tax Code ch. 172 (archived 2025-05-21). Read instead, through an archived copy
(2026-11-11 and 2026-11-18) of the Comptroller's official pages:
- comptroller.texas.gov/taxes/franchise/ "Tax Rates, Thresholds and Deduction Limits": 2026 and 2027: no tax due
  threshold $2,650,000, rate 0.375 % (retail or wholesale), 0.75 % (other), compensation deduction limit $480,000, EZ
  computation total revenue threshold $20 million, EZ rate 0.331 %; 2024 and 2025: $2,470,000, 0.375 %, 0.75 %,
  $450,000, $20 million, 0.331 %. Penalties (§ 171.362): "A $50 penalty is assessed on each report filed after the
  due date"; "If tax is paid 1-30 days after the due date, a 5 percent penalty is assessed"; "over 30 days ... a 10
  percent penalty".
- comptroller.texas.gov/taxes/publications/98-806.php (Franchise Tax Overview): "certain unincorporated passive
  entities" do not file or pay (§ 171.0003); margin is the least of total revenue times 70 percent, total revenue
  minus cost of goods sold, minus compensation, minus $1 million (§ 171.101(a)(1)); total revenue excludes "certain
  flow-through funds" (§ 171.1011); "Taxable entities that only sell services or intangibles will not generally have
  allowable costs" (§ 171.1012); compensation "subject to the inflation-adjusted per person wage and cash
  compensation limitation", plus benefits (§ 171.1013); "Margin is apportioned to Texas using a single-factor
  apportionment formula based on gross receipts" (§ 171.106).
- Tax Code ch. 172 (official page, archived): § 172.106(a) credit "may not exceed 25 percent of the total eligible
  costs and expenses"; (b) not above "the amount of franchise tax due for the report after any other applicable tax
  credits".

Kept from the previous computation (States.lean before 30 Nov): sole proprietorships and general partnerships of
natural persons not taxable (§ 171.0002), no tax due when the computed tax is below $1,000 (§ 171.002(d)(1)).
Every new key is optional: a `txFranchise` object with only `revenue`, `cogs`, `compensation`, `retail` and
`entityKind` gets exactly the previous figure.

| Key (company `txFranchise`) | Provision |
|---|---|
| `entityKind` "passiveEntity" | § 171.0003: not a taxable entity |
| `flowThroughFunds` | § 171.1011: excluded from total revenue |
| `serviceBusiness` true or `industry` "services" | § 171.1012: no cost of goods sold |
| `compensationPerPerson` [wages and cash compensation per person], `benefits` | § 171.1013: per person limit $450,000 (2024-2025 reports), $480,000 (2026-2027) |
| `txGrossReceipts`, `everywhereGrossReceipts` | § 171.106: margin times Texas receipts over receipts everywhere |
| `groupMemberRevenue` [other members], `groupIntercompanyRevenue` | § 171.1014(b)-(c): combined group total revenue; 34 TAC § 3.590(j) E-Z and rate on the group |
| `ezComputation` true (total revenue at most $20 million) | § 171.1016: 0.331 % of apportioned total revenue, no deductions |
| `historicRehabCosts` (certified, eligible costs) | §§ 172.106(a)-(b): 25 %, at most the tax due |
| `rdExpenses`, `rdPrior3Avg` / `rdPrior3Expenses`, `rdHigherEdContract`, `rdCarryforward`, `rdSalesTaxExempt1513182` | Ch. 171 Subch. T (§§ 171.9201-171.9209, S.B. 2206, 89th Leg. R.S. 2025, eff. 2026-01-01): 8.722 % (10.903 % higher-ed) over 50 % of 3-yr avg, or 4.361 % (5.451 % higher-ed) with no QRE in one or more prior 3 periods; 50 % tax cap before other credits (§ 171.9207); refundable if no tax due under § 171.001(d)/171.002(d) (§ 171.9205) |
| `daysLate` (payment), `reportLate` | § 171.362: $50 a late report; 5 % (1-30 days), 10 % (over 30 days) |
-/
namespace UsGlobal.TexasTaxes
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

def arr (j : Json) : List Json := match j with | .arr a => a.toList | _ => []

/-- As `States.bp`: basis points, rounded down. -/
def bp (x r : Int) : Int := divR .down (x * r) BP

def noTaxDue (y : Nat) : Int := if y ≥ 2026 then 2650000 else 2470000
def compLimit (y : Nat) : Int := if y ≥ 2026 then 480000 else 450000

/-- § 171.1014(b)-(c): a combined group is a single taxable entity; its total revenue is the members' total revenues
  added together ("adding the total revenues of the members ... together") less items of total revenue received from
  a member ("subtracting ... items of total revenue received from a member of the combined group").
  `groupMemberRevenue` lists the other members' total revenues; `groupIntercompanyRevenue` is the amount received
  from members. `cogs` and `compensation` are then the group amounts (§ 171.1014(e)-(f)), as stated by the user. -/
def groupAdd (tx : Json) : Int :=
  (arr (tx.getObjValD TaxKernel.K.«groupMemberRevenue».name)).foldl (fun s w => s + pos (match w with | .num n => numToInt n | _ => 0)) 0
    - pos (TaxKernel.K.«groupIntercompanyRevenue».int tx)
    - pos (TaxKernel.K.«intercompanySales».int tx)

/-- § 171.1011: total revenue less the stated flow-through funds, plus the group amount and any
  lower-tier partnership revenue attributed under § 171.1015(a)-(b). -/
def totalRevenue (tx : Json) : Int :=
  pos (pos (TaxKernel.K.«revenue».int tx) - pos (TaxKernel.K.«flowThroughFunds».int tx) + groupAdd tx + pos (TaxKernel.K.«lowerTierRevenue».int tx))

/-- § 171.1013: wages and cash compensation capped per person, plus benefits; else the stated total. -/
def compensation (y : Nat) (tx : Json) : Int :=
  if TaxKernel.K.«compensationPerPerson».has tx then
    (arr (tx.getObjValD TaxKernel.K.«compensationPerPerson».name)).foldl (fun s w =>
      s + min (compLimit y) (pos (match w with | .num n => numToInt n | _ => 0)))  0 + pos (TaxKernel.K.«benefits».int tx)
  else TaxKernel.K.«compensation».int tx

def noCogs (tx : Json) : Bool := TaxKernel.K.«serviceBusiness».bool tx || TaxKernel.K.«industry».str tx == "services"

/-- § 171.101(a)(1): the least of the four. A service business has no cost of goods sold (§ 171.1012). -/
def margin (y : Nat) (tx : Json) : Int :=
  let rev := totalRevenue tx
  let cogs := if noCogs tx then 0 else TaxKernel.K.«cogs».int tx
  min (bp rev 7000) (min (rev - cogs) (min (rev - compensation y tx) (rev - 1000000)))

/-- True when JSON numeric field `k` is at least 0.5 (50 %). -/
def geHalf (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok (.num n) => 2 * n.mantissa >= (10 : Int) ^ n.exponent
  | _ => false

/-- Tex. Tax Code § 171.002(b)-(c), (c-1), (c-2): reduced 0.375 % rate applies only if primarily
  engaged in retail or wholesale trade, less than 50 % of retail/wholesale revenue comes from
  self-produced or affiliated-group-produced products (excluding SIC Major Group 58 under (c-1)),
  and the entity does not provide retail or wholesale utilities (excluding prepaid calling cards
  under (c-2)). -/
def qualifiesRetail (tx : Json) : Bool :=
  TaxKernel.K.«retail».bool tx
    && !(geHalf tx "selfProducedShare" && !TaxKernel.K.«sicMajorGroup58».bool tx)
    && !(TaxKernel.K.«providesUtilities».bool tx && !TaxKernel.K.«prepaidCallingCardsOnly».bool tx)

/-- Tex. Tax Code §§ 171.0005, 171.001(d); 89th Leg., R.S., H.B. 346, Sec. 2 (eff. Sept. 1, 2025,
  repealing the Jan. 1, 2026 expiration): qualifying new veteran-owned business is exempt for its
  initial five-year period. -/
def newVeteranExempt (tx : Json) : Bool :=
  TaxKernel.K.«newVeteranOwned».bool tx && (!TaxKernel.K.«yearsOperating».has tx || TaxKernel.K.«yearsOperating».int tx < 5)

/-- 34 Tex. Admin. Code § 3.586(d)-(f) (eff. Feb. 10, 2021): an out-of-state entity without physical
  presence or a Texas use tax permit has economic nexus only if Texas gross receipts are $500,000
  or more. -/
def noEconomicNexus (tx : Json) : Bool :=
  TaxKernel.K.«outOfState».bool tx && !TaxKernel.K.«physicalNexus».bool tx && !TaxKernel.K.«txUseTaxPermit».bool tx
    && TaxKernel.K.«txGrossReceipts».has tx && pos (TaxKernel.K.«txGrossReceipts».int tx) < 500000

/-- Tex. Tax Code § 171.1015(d) and Comptroller tiered-partnership guidance: no-tax-due thresholds
  (§ 171.002(d)) and E-Z computation (§ 171.1016) do not apply to an upper-tier entity making the
  tiered partnership election unless the lower-tier entity qualified before attribution. -/
def tieredDisallowed (tx : Json) : Bool :=
  TaxKernel.K.«tieredPartnershipElection».bool tx && !TaxKernel.K.«lowerTierQualifies».bool tx

/-- Tex. Tax Code §§ 171.105, 171.106: Texas gross receipts over gross receipts everywhere, when
  both are stated, or Texas gross receipts over total revenue for an out-of-state entity stating
  `txGrossReceipts`. -/
def apportion (tx : Json) (x : Int) : Int :=
  if TaxKernel.K.«txGrossReceipts».has tx && TaxKernel.K.«everywhereGrossReceipts».has tx && TaxKernel.K.«everywhereGrossReceipts».int tx > 0 then
    divR .halfUp (x * pos (TaxKernel.K.«txGrossReceipts».int tx)) (TaxKernel.K.«everywhereGrossReceipts».int tx)
  else if TaxKernel.K.«outOfState».bool tx && TaxKernel.K.«txGrossReceipts».has tx && totalRevenue tx > 0 then
    divR .halfUp (x * pos (TaxKernel.K.«txGrossReceipts».int tx)) (totalRevenue tx)
  else x

def ez (tx : Json) : Bool := TaxKernel.K.«ezComputation».bool tx && totalRevenue tx ≤ 20000000 && !tieredDisallowed tx

def nonTaxableEntity (tx : Json) : Bool :=
  ["generalPartnershipNaturalPersons", "soleProprietor", "passiveEntity"].contains (TaxKernel.K.«entityKind».str tx)

def exempt (y : Nat) (tx : Json) : Bool :=
  nonTaxableEntity tx || newVeteranExempt tx || noEconomicNexus tx
    || (!tieredDisallowed tx && totalRevenue tx ≤ noTaxDue y)

def base (y : Nat) (tx : Json) : Int :=
  if exempt y tx then 0 else if ez tx then apportion tx (totalRevenue tx) else pos (apportion tx (pos (margin y tx)))

def tax (tx : Json) (b : Int) : Int :=
  let computed := if ez tx then divR .down (b * 331) 100000
    else if qualifiesRetail tx then divR .down (b * 375) 100000 else bp b 75
  -- Tex. Tax Code §171.002(d)(1): "less than $1,000"; disallowed for tiered partnership upper tier (§ 171.1015(d)).
  if !tieredDisallowed tx && computed < 1000 then 0 else computed

/-- Tex. Tax Code ch. 171, Subch. T (§§ 171.9201-171.9209), enacted by S.B. 2206 (89th Leg., R.S. 2025,
  eff. Jan. 1, 2026; § 3(2) repeals Subch. M, § 5(a) applies to reports originally due on or after Jan. 1, 2026,
  § 5(b) bars credit if entity received § 151.3182 sales tax exemption for the period):
  - § 171.9204(a): 8.722 % of (QRE - 50 % of 3-year average prior QRE);
  - § 171.9204(b): 10.903 % if contracting with one or more public/private institutions of higher education;
  - § 171.9204(c)-(d): 4.361 % (5.451 % higher-ed) if no QRE in one or more of the three preceding tax periods. -/
def rdCreditEarned (y : Nat) (tx : Json) : Int :=
  if y < 2026 || nonTaxableEntity tx || noEconomicNexus tx || TaxKernel.K.«rdSalesTaxExempt1513182».bool tx then 0 else
  let qre := pos (if TaxKernel.K.«rdExpenses».has tx then TaxKernel.K.«rdExpenses».int tx else TaxKernel.K.«qualifiedResearchExpenses».int tx)
  if qre ≤ 0 then 0 else
  let higherEd := TaxKernel.K.«rdHigherEdContract».bool tx
  let priorList := (arr (tx.getObjValD TaxKernel.K.«rdPrior3Expenses».name)).map (fun w => pos (match w with | .num n => numToInt n | _ => 0))
  let hasPriorArr := TaxKernel.K.«rdPrior3Expenses».has tx
  let (hasFullBase, halfAvg) : Bool × Int :=
    if hasPriorArr then
      if priorList.length == 3 && priorList.all (· > 0) then
        (true, divR .halfUp (priorList.foldl (· + ·) 0) 6)
      else (false, 0)
    else if TaxKernel.K.«rdPrior3Avg».has tx && TaxKernel.K.«rdPrior3Avg».int tx > 0 && !TaxKernel.K.«rdNoBase».bool tx then
      (true, divR .halfUp (TaxKernel.K.«rdPrior3Avg».int tx) 2)
    else (false, 0)
  if hasFullBase then
    let rate : Int := if higherEd then 10903 else 8722
    divR .halfUp (pos (qre - halfAvg) * rate) 100000
  else
    let rate : Int := if higherEd then 5451 else 4361
    divR .halfUp (qre * rate) 100000

def franchiseCharges (y : Nat) (tx : Json) : List Charge :=
  let b := base y tx
  let t := tax tx b
  -- Subch. T § 171.9205 (refundable for taxable entity owing no tax under § 171.001(d)/171.002(d), no 50% cap),
  -- § 171.9207 (capped at 50 % of tax due before any other applicable tax credits, incl. carryforward).
  let rdCurr := rdCreditEarned y tx
  let rdCarry := if y ≥ 2026 && !nonTaxableEntity tx && !noEconomicNexus tx then pos (TaxKernel.K.«rdCarryforward».int tx) else 0
  let rdRefund := y ≥ 2026 && !nonTaxableEntity tx && !noEconomicNexus tx && t == 0 && rdCurr > 0
  let rdUsed := if rdRefund then rdCurr else min (rdCurr + rdCarry) (divR .down (t * 50) 100)
  -- § 172.106(b): historic structure credit limited to tax due "after any other applicable tax credits"
  let hist := min (pos (t - rdUsed)) (divR .halfUp (pos (TaxKernel.K.«historicRehabCosts».int tx) * 25) 100)
  let totalCredit := rdUsed + hist
  let main := charge .cit "Texas franchise tax" (pos (TaxKernel.K.«revenue».int tx)) (fun _ => b) (tax tx)
    (credit := totalCredit) (refundable := rdRefund) (level := .state)
    (statute := s!"Tex. Tax Code § 171.0002, § 171.0003 (passive entities), § 171.002 (0.75 %, 0.375 % retail or wholesale; no tax due at or below {noTaxDue y} of total revenue), § 171.101 (margin), § 171.1011 (flow-through funds excluded), § 171.1012, § 171.1013 (compensation capped at {compLimit y} a person), § 171.106 (Texas gross receipts over everywhere), § 171.1016 (EZ 0.331 % up to $20 million){if rdUsed > 0 then s!", ch. 171 Subch. T §§ 171.9204-171.9207 (S.B. 2206, 2025: R&D credit {rdUsed}{if rdRefund then ", refundable under § 171.9205" else ""})" else ""}{if hist > 0 then s!", § 172.106 (historic structure credit 25 %, at most the tax: {hist})" else ""}; Comptroller rate table {if y ≥ 2026 then "2026 and 2027" else "2024 and 2025"}")
  let due := pos (t - totalCredit)
  let pen := if !TaxKernel.K.«daysLate».has tx && !TaxKernel.K.«reportLate».bool tx then 0 else
    let d := TaxKernel.K.«daysLate».int tx
    (if TaxKernel.K.«reportLate».bool tx || d > 0 then 50 else 0)
      + (if d > 30 then divR .halfUp (due * 10) 100 else if d ≥ 1 then divR .halfUp (due * 5) 100 else 0)
  [main] ++ (if pen == 0 then [] else
    [flatCharge .other "Texas franchise tax late filing and payment penalty" pen (level := .state)
      (statute := s!"Tex. Tax Code § 171.362 (Comptroller: $50 a late report; 5 % of the tax paid 1-30 days late, 10 % over 30 days): {TaxKernel.K.«daysLate».int tx} days")])

-- hand figures
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard base 2025 (Json.mkObj [("revenue", toJson (10000000 : Int)), ("cogs", toJson (6000000 : Int))]) == 4000000
#guard base 2025 (Json.mkObj [("revenue", toJson (10000000 : Int)), ("cogs", toJson (6000000 : Int)), ("serviceBusiness", toJson true)]) == 7000000
#guard tax (Json.mkObj [("ezComputation", toJson true)]) 15000000 == 49650
#guard base 2025 (Json.mkObj [("revenue", toJson (5000000 : Int)), ("entityKind", toJson "passiveEntity")]) == 0
#guard base 2026 (Json.mkObj [("revenue", toJson (10000000 : Int)), ("compensationPerPerson", Json.arr #[toJson (900000 : Int)])]) == 7000000

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard rdCreditEarned 2026 (Json.mkObj [("rdExpenses", toJson (500000 : Int)), ("rdPrior3Avg", toJson (400000 : Int))]) == 26166
#guard rdCreditEarned 2026 (Json.mkObj [("rdExpenses", toJson (200000 : Int))]) == 8722
#guard rdCreditEarned 2026 (Json.mkObj [("rdExpenses", toJson (200000 : Int)), ("rdPrior3Avg", toJson (200000 : Int)), ("rdHigherEdContract", toJson true)]) == 10903
#guard rdCreditEarned 2026 (Json.mkObj [("rdExpenses", toJson (200000 : Int)), ("rdHigherEdContract", toJson true)]) == 10902
#guard rdCreditEarned 2025 (Json.mkObj [("rdExpenses", toJson (500000 : Int)), ("rdPrior3Avg", toJson (400000 : Int))]) == 0
#guard (franchiseCharges 2026 (Json.mkObj [("revenue", toJson (10000000 : Int)), ("cogs", toJson (4000000 : Int)), ("rdExpenses", toJson (500000 : Int)), ("rdPrior3Avg", toJson (400000 : Int))])).map (·.due) == [22500]
#guard (franchiseCharges 2026 (Json.mkObj [("revenue", toJson (2000000 : Int)), ("rdExpenses", toJson (200000 : Int))])).map (·.due) == [-8722]
#guard (franchiseCharges 2026 (Json.mkObj [("revenue", toJson (10000000 : Int)), ("cogs", toJson (4000000 : Int))])).map (·.due) == [45000]

-- 2026 hand-figure checks for § 171.002(c), §§ 171.0005/171.001(d), § 171.1014, § 171.1015, 34 TAC § 3.586(f)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (franchiseCharges 2026 (Json.mkObj [("revenue", toJson (5000000 : Int)), ("retail", toJson true), ("selfProducedShare", Json.num ⟨6, 1⟩)])).map (·.due) == [26250]
#guard (franchiseCharges 2026 (Json.mkObj [("revenue", toJson (5000000 : Int)), ("retail", toJson true), ("selfProducedShare", Json.num ⟨4, 1⟩)])).map (·.due) == [13125]
#guard (franchiseCharges 2026 (Json.mkObj [("revenue", toJson (4000000 : Int)), ("newVeteranOwned", toJson true), ("yearsOperating", toJson (2 : Int))])).map (·.due) == [0]
#guard (franchiseCharges 2026 (Json.mkObj [("revenue", toJson (4000000 : Int)), ("newVeteranOwned", toJson true), ("yearsOperating", toJson (5 : Int))])).map (·.due) == [21000]
#guard (franchiseCharges 2026 (Json.mkObj [("revenue", toJson (10000000 : Int)), ("unitaryCombinedGroup", toJson true), ("intercompanySales", toJson (2000000 : Int))])).map (·.due) == [42000]
#guard (franchiseCharges 2026 (Json.mkObj [("revenue", toJson (6000000 : Int)), ("tieredPartnershipElection", toJson true)])).map (·.due) == [31500]
#guard (franchiseCharges 2026 (Json.mkObj [("revenue", toJson (2000000 : Int)), ("tieredPartnershipElection", toJson true)])).map (·.due) == [7500]
#guard (franchiseCharges 2026 (Json.mkObj [("revenue", toJson (6000000 : Int)), ("tieredPartnershipElection", toJson true), ("ezComputation", toJson true)])).map (·.due) == [31500]
#guard (franchiseCharges 2026 (Json.mkObj [("outOfState", toJson true), ("txGrossReceipts", toJson (600000 : Int)), ("revenue", toJson (5000000 : Int))])).map (·.due) == [31500 / 10]
#guard (franchiseCharges 2026 (Json.mkObj [("outOfState", toJson true), ("txGrossReceipts", toJson (400000 : Int)), ("revenue", toJson (5000000 : Int))])).map (·.due) == [0]

end UsGlobal.TexasTaxes
