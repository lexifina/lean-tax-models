import UsGlobal.Pit

/-!
# Texas franchise tax on stated amounts: the `txFranchise` computation (usb3b, 30 Nov 2026)

also from its
archived copies, except Tax Code ch. 172 (archived 2025-05-21). Read instead, through archived copies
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
  (arr (tx.getObjValD "groupMemberRevenue")).foldl (fun s w => s + pos (match w with | .num n => numToInt n | _ => 0)) 0
    - pos (intField tx "groupIntercompanyRevenue")

/-- § 171.1011: total revenue less the stated flow-through funds, plus the group amount. -/
def totalRevenue (tx : Json) : Int :=
  pos (pos (intField tx "revenue") - pos (intField tx "flowThroughFunds") + groupAdd tx)

/-- § 171.1013: wages and cash compensation capped per person, plus benefits; else the stated total. -/
def compensation (y : Nat) (tx : Json) : Int :=
  if has tx "compensationPerPerson" then
    (arr (tx.getObjValD "compensationPerPerson")).foldl (fun s w =>
      s + min (compLimit y) (pos (match w with | .num n => numToInt n | _ => 0)))  0 + pos (intField tx "benefits")
  else intField tx "compensation"

def noCogs (tx : Json) : Bool := boolField tx "serviceBusiness" || strField tx "industry" == "services"

/-- § 171.101(a)(1): the least of the four. A service business has no cost of goods sold (§ 171.1012). -/
def margin (y : Nat) (tx : Json) : Int :=
  let rev := totalRevenue tx
  let cogs := if noCogs tx then 0 else intField tx "cogs"
  min (bp rev 7000) (min (rev - cogs) (min (rev - compensation y tx) (rev - 1000000)))

/-- § 171.106: Texas gross receipts over gross receipts everywhere, when both are stated. -/
def apportion (tx : Json) (x : Int) : Int :=
  if has tx "txGrossReceipts" && has tx "everywhereGrossReceipts" && intField tx "everywhereGrossReceipts" > 0 then
    divR .halfUp (x * pos (intField tx "txGrossReceipts")) (intField tx "everywhereGrossReceipts")
  else x

def ez (tx : Json) : Bool := boolField tx "ezComputation" && totalRevenue tx ≤ 20000000

def exempt (y : Nat) (tx : Json) : Bool :=
  ["generalPartnershipNaturalPersons", "soleProprietor", "passiveEntity"].contains (strField tx "entityKind")
    || totalRevenue tx ≤ noTaxDue y

def base (y : Nat) (tx : Json) : Int :=
  if exempt y tx then 0 else if ez tx then apportion tx (totalRevenue tx) else pos (apportion tx (pos (margin y tx)))

def tax (tx : Json) (b : Int) : Int :=
  let computed := if ez tx then divR .down (b * 331) 100000
    else if boolField tx "retail" then divR .down (b * 375) 100000 else bp b 75
  -- Tex. Tax Code §171.002(d)(1): "less than $1,000"; unchanged for 2025/2026.
  if computed < 1000 then 0 else computed

def franchiseCharges (y : Nat) (tx : Json) : List Charge :=
  let b := base y tx
  let t := tax tx b
  let hist := min t (divR .halfUp (pos (intField tx "historicRehabCosts") * 25) 100)
  let main := charge .cit "Texas franchise tax" (pos (intField tx "revenue")) (fun _ => b) (tax tx) (credit := hist)
    (level := .state)
    (statute := s!"Tex. Tax Code § 171.0002, § 171.0003 (passive entities), § 171.002 (0.75 %, 0.375 % retail or wholesale; no tax due at or below {noTaxDue y} of total revenue), § 171.101 (margin), § 171.1011 (flow-through funds excluded), § 171.1012, § 171.1013 (compensation capped at {compLimit y} a person), § 171.106 (Texas gross receipts over everywhere), § 171.1016 (EZ 0.331 % up to $20 million){if hist > 0 then s!", § 172.106 (historic structure credit 25 %, at most the tax: {hist})" else ""}; Comptroller rate table {if y ≥ 2026 then "2026 and 2027" else "2024 and 2025"}")
  let due := t - hist
  let pen := if !has tx "daysLate" && !boolField tx "reportLate" then 0 else
    let d := intField tx "daysLate"
    (if boolField tx "reportLate" || d > 0 then 50 else 0)
      + (if d > 30 then divR .halfUp (due * 10) 100 else if d ≥ 1 then divR .halfUp (due * 5) 100 else 0)
  [main] ++ (if pen == 0 then [] else
    [flatCharge .other "Texas franchise tax late filing and payment penalty" pen (level := .state)
      (statute := s!"Tex. Tax Code § 171.362 (Comptroller: $50 a late report; 5 % of the tax paid 1-30 days late, 10 % over 30 days): {intField tx "daysLate"} days")])

-- hand figures
#guard base 2025 (Json.mkObj [("revenue", toJson (10000000 : Int)), ("cogs", toJson (6000000 : Int))]) == 4000000
#guard base 2025 (Json.mkObj [("revenue", toJson (10000000 : Int)), ("cogs", toJson (6000000 : Int)), ("serviceBusiness", toJson true)]) == 7000000
#guard tax (Json.mkObj [("ezComputation", toJson true)]) 15000000 == 49650
#guard base 2025 (Json.mkObj [("revenue", toJson (5000000 : Int)), ("entityKind", toJson "passiveEntity")]) == 0
#guard base 2026 (Json.mkObj [("revenue", toJson (10000000 : Int)), ("compensationPerPerson", Json.arr #[toJson (900000 : Int)])]) == 7000000

end UsGlobal.TexasTaxes
