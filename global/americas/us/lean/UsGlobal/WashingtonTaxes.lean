import UsGlobal.Pit

/-!
# Washington capital gains excise tax: the whole RCW 82.87 computation on stated amounts (usb3, 30 Nov 2026)

Official text: RCW chapter 82.87 as in force (app.leg.wa.gov/rcw/default.aspx?cite=82.87&full=true, copy
incl. 2025 c 409 and 2026 c 191); DOR capital gains page (read 2026-11-30):
"The standard deduction for 2025 is $278,000", "Charitable donations in excess of $278,000 for 2025",
"cannot exceed $111,000 for 2025". Years 2025 and 2026.

Optional and absent by default: a line without `waCapitalGains` gives no charge and changes nothing.
The narrower brokerage-sale path in `States.waCapitalCharges` stays as it was; it refuses a household that carries
`waCapitalGains` (its key list), so the two never charge the same gain.

| Key (household or line top level) | Provision |
|---|---|
| `waCapitalGains.longTermGain`: long-term capital gain or loss allocated to Washington (RCW 82.87.100(1): intangibles by domicile at sale, tangible property by situs), every sale of the year netted | RCW 82.87.020, .040(1) |
| `exemptGains.{realEstate, entityRealEstate, retirementAccount, condemnation, livestock, depreciableProperty, timber, commercialFishing, autoDealerGoodwill}`: the gain or loss of exempt sales included in `longTermGain` | RCW 82.87.050(1)-(9) |
| `familyBusinessGain` with `familyBusinessQualified` true (the five-year holding, material participation and revenue tests established) | RCW 82.87.060(3), .070 |
| `charitableDonations` (to qualified organisations principally directed and managed in Washington) | RCW 82.87.060(4), .080 |
| `otherStateGain`, `otherStateTaxPaid` | RCW 82.87.100(2) |
| `boTaxOnSale` (B&O tax imposed under chapter 82.04 RCW on the same sale) | RCW 82.87.160 |
| `returns`: [one object as above per spouse or domestic partner filing separately, each with `standardDeductionClaimed`] | RCW 82.87.060(1): one combined standard deduction |
-/
namespace UsGlobal.WashingtonTaxes
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

def arr (j : Json) : List Json := match j with | .arr a => a.toList | _ => []

/-- RCW 82.87.060(1), .150; DOR: $278,000 for 2025; $290,000 for 2026 (DOR updated amounts, as
`States.waCapitalDeduction`). -/
def stdDeduction (year : Nat) : Int := if year ≥ 2026 then 290000 else 278000

/-- RCW 82.87.080(1), .150: the minimum qualifying donation is $250,000 indexed by the same factor as the standard
deduction (DOR: "in excess of $278,000 for 2025"). -/
def charityFloor (year : Nat) : Int := stdDeduction year

/-- RCW 82.87.080(2), .150: at most $100,000 indexed (DOR: "$111,000 for 2025"). 2026: $111,000 times the CPI factor
that took $278,000 to $290,000 (between 1.04137 and 1.04496), rounded to the nearest $1,000 = $116,000. -/
def charityCap (year : Nat) : Int := if year ≥ 2026 then 116000 else 111000

def exemptKeys : List String := ["realEstate", "entityRealEstate", "retirementAccount", "condemnation", "livestock",
  "depreciableProperty", "timber", "commercialFishing", "autoDealerGoodwill"]

/-- RCW 82.87.040(1)(a): seven percent of Washington capital gains; (1)(b), from January 1, 2025: an additional
2.90 percent of the portion exceeding $1,000,000. Whole dollars, half up. -/
def taxOn (taxable : Int) : Int := divR .halfUp (pos taxable * 700 + pos (taxable - 1000000) * 290) BP

structure Result where
  gains : Int
  relieved : Int
  gross : Int
  credit : Int
  stdUsed : Int

def compute (year : Nat) (o : Json) (stdLeft : Int) : Result :=
  let ex := o.getObjValD "exemptGains"
  -- RCW 82.87.050: "This chapter does not apply to the sale or exchange of" the listed assets: gains and losses
  -- of those sales are taken out of the netted long-term gain.
  let gains := intField o "longTermGain" - exemptKeys.foldl (fun s k => s + intField ex k) 0
  -- RCW 82.87.060(1): $250,000 indexed per individual; spouses or domestic partners: combined, joint or separate.
  let std := if has o "standardDeductionClaimed" then min stdLeft (pos (intField o "standardDeductionClaimed")) else stdLeft
  -- RCW 82.87.070(1): adjusted capital gain from the sale of a qualified family-owned small business.
  let fam := if boolField o "familyBusinessQualified" then pos (intField o "familyBusinessGain") else 0
  -- RCW 82.87.080(1)-(3): donations above the floor, up to the cap, no carry forward or back.
  let char := min (charityCap year) (pos (intField o "charitableDonations" - charityFloor year))
  -- RCW 82.87.040(3): gains below zero: no tax due and no carryover.
  let relieved := if gains ≤ 0 then 0 else pos (gains - std - fam - char)
  let gross := taxOn relieved
  -- RCW 82.87.100(2)(a): lesser of the tax under this chapter derived from the assets taxed elsewhere (here: the
  -- tax in proportion of those gains to the Washington capital gains) and the tax paid there; nonrefundable, no carry.
  let og := min (pos (intField o "otherStateGain")) (pos gains)
  let derived := if gains ≤ 0 then 0 else divR .halfUp (gross * og) gains
  let c1 := min derived (pos (intField o "otherStateTaxPaid"))
  -- RCW 82.87.160(1)-(2): from tax year 2025, equal to the B&O tax on the same sale, not above the tax, nonrefundable.
  let c2 := min (pos (intField o "boTaxOnSale")) (pos (gross - c1))
  { gains, relieved, gross, credit := c1 + c2, stdUsed := if gains ≤ 0 then 0 else min std gains }

def input (g : CanonGlobal) : Option Json :=
  if has g.household.raw "waCapitalGains" then some (g.household.raw.getObjValD "waCapitalGains")
  else if has g.raw "waCapitalGains" then some (g.raw.getObjValD "waCapitalGains") else none

def statute : String :=
  "RCW 82.87.040(1)(a)-(b), (3), .050(1)-(9), .060(1), (3), (4), .070, .080, .100(2), .150, .160 (2025 c 409; 2026 c 191); DOR standard deduction and charitable amounts 2025 $278,000 / $111,000, 2026 $290,000 / $116,000 (indexed)"

def charges (g : CanonGlobal) : List Charge :=
  match input g with
  | none => []
  | some o =>
    if g.entity == .company || !(g.year == 2025 || g.year == 2026) then [] else
    let rets := if has o "returns" then arr (o.getObjValD "returns") else [o]
    let step := fun (acc : Int × List Charge) (p : Json × Nat) =>
      let r := compute g.year p.1 acc.1
      (pos (acc.1 - r.stdUsed),
       acc.2 ++ [charge .pit "Washington capital gains excise tax" r.gains (fun _ => r.relieved) (fun _ => r.gross)
        (credit := r.credit) (event := if rets.length > 1 then s!"return {p.2 + 1}" else "annual capital gains")
        (level := .state) (statute := statute)])
    (rets.zipIdx.foldl step (stdDeduction g.year, [])).2

def family : Family :=
  { name := "1100 Washington capital gains excise tax (RCW 82.87, stated amounts)", covers := [.pit],
    run := fun _ g _ => charges g }

def families : List Family := [family]

-- hand figures from the statute
#guard taxOn 322000 == 22540
#guard taxOn 1200000 == 89800
#guard (compute 2025 (Json.mkObj [("longTermGain", toJson (800000 : Int))]) 278000).relieved == 522000
#guard (compute 2025 (Json.mkObj [("longTermGain", toJson (-50000 : Int))]) 278000).gross == 0
#guard (compute 2025 (Json.mkObj [("longTermGain", toJson (800000 : Int)), ("charitableDonations", toJson (389000 : Int))]) 278000).relieved == 411000

end UsGlobal.WashingtonTaxes
