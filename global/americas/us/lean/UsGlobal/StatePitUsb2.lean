import UsGlobal.Pit
import UsGlobal.Y2026.Pit.Compare.Us
import UsGlobal.IncomePaymentFacts

/-!
# United States: state personal income taxes of Illinois (and, later, OH MI IN NC GA VA MD AZ)

Kept apart from `UsGlobal.States` so the state builders do not edit one file; `States.statePit` dispatches here.
Every amount is read from the statute named beside it, for tax years 2025 and 2026 only.

Illinois (35 ILCS 5), household keys (all optional):
| key | provision |
|---|---|
| `taxExemptInterest`, `nonIlMuniInterest`, `municipalBondInterestOutOfState` | 203(a)(2)(A): interest excluded from federal AGI is added |
| `bonusDepreciationAdj` (168(k) bonus deduction taken), `ilBonusDepreciationSubtraction` ("x" of (Z)) | 203(a)(2)(D-15), (Z) |
| adults[] `pension`, `iraDistributions`, `rothConversion`, household `retirementIncome`; adults[] `socialSecurity` | 203(a)(2)(F), (W), (L): subtracted as included in federal AGI |
| `usTreasuryInterest` (the part of `interest` paid on U.S. obligations) | 203(a)(2)(N) |
| `militaryPay` (household or adults[]; the part of wages paid as a member of the Armed Forces or National Guard) | 203(a)(2)(E) |
| `il529Contribution` (household or adults[]), `ilAbleContribution` | 203(a)(2)(Y) ($10,000 a taxpayer), (HH) ($10,000) |
| adults[] `blind`, household `blind` (one filer), `claimedAsDependent` | 204(b), (c), (d), (g) |
| `resident` = false with `ilSourceIncome` (or `ilSourceWages`) | 204(a), 212(a), Article 3 (base income allocable to Illinois) |
| `propertyTaxPaid` (principal residence in Illinois) | 208 |
| `k12Expenses`, `k12Pupils` (default 1) | 201(m) |
| `ilTeacherSupplies` (paid by a teacher of at least 900 hours) | 225 |
| `volunteerEmergencyWorker` (household: one person; or adults[]) | 234 |
-/

namespace UsGlobal.StatePitB
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def arr (j : Json) : List Json := match j with | .arr a => a.toList | _ => []
def hr (g : CanonGlobal) : Json := g.household.raw

/-- Set one key of a JSON object (any other value is returned unchanged). -/
def setKey (j : Json) (k : String) (v : Json) : Json :=
  match j with
  | .obj _ => j.setObjVal! k v
  | _ => j

/-- The input line with the retirement and social security amounts set to zero (each adult and the household). -/
def zeroRetirement (j : Json) : Json :=
  let adults := (arr (j.getObjValD "adults")).map fun a =>
    ["pension", "socialSecurity", "iraDistributions", "rothConversion", "inheritedIraDistribution"].foldl
      (fun a k => if (a.getObjVal? k).toOption.isSome then setKey a k (toJson (0 : Nat)) else a) a
  let j := setKey j "adults" (Json.arr adults.toArray)
  if (j.getObjVal? "retirementIncome").toOption.isSome then setKey j "retirementIncome" (toJson (0 : Nat)) else j

/-- Ages moved into 25-64 for a return with no qualifying child (35 ILCS 5/212 (b-5), (b-10)). -/
def eitcAges (j : Json) : Json :=
  let adults := (arr (j.getObjValD "adults")).map fun a =>
    let age := intField a "age" 40
    if 18 ≤ age && age < 25 then setKey a "age" (toJson (25 : Nat))
    else if 65 ≤ age then setKey a "age" (toJson (64 : Nat)) else a
  setKey j "adults" (Json.arr adults.toArray)

/-- Federal AGI and EITC of the matching year's Form 1040 model, with the routed extra incomes (as Georgia). -/
def fedAgiEitc? (g : CanonGlobal) (raw : Json) : Option (Int × Int) :=
  let a := routedAdd g
  if g.year == 2026 then
    match Compare26.parseCanon raw with
    | .error _ => none
    | .ok c =>
      let c := { c with interest := c.interest + a.interest, dividends := c.dividends + a.dividends,
        capitalGains := c.capitalGains + a.capitalGains, rentalIncome := c.rentalIncome + a.rentalIncome }
      let r := Compare26.Us.compute c
      some (r.agi, r.eitc)
  else if g.year == 2025 then
    match Compare.parseCanon raw with
    | .error _ => none
    | .ok c =>
      let c := { c with interest := c.interest + a.interest, dividends := c.dividends + a.dividends,
        capitalGains := c.capitalGains + a.capitalGains, rentalIncome := c.rentalIncome + a.rentalIncome }
      let r := Compare.Us.compute c
      some (r.agi, r.eitc)
  else none

/-- Sum of a key over the household and its adults. -/
def hhAdultSum (h : Json) (k : String) : Int :=
  pos (intField h k) + isum ((arr (h.getObjValD "adults")).map (fun a => pos (intField a k)))

/-! ## Illinois -/

/-- 35 ILCS 5/204 (b) (7), (d-5): $2,050 plus the cost-of-living adjustment, $2,050 times the rise of the CPI-U
(average of the 12 months to August 31) of the preceding calendar year over 2011, rounded down to a multiple of $25.
CPI-U (BLS, 1982-84 = 100): Sep 2010-Aug 2011 average 222.433; Sep 2023-Aug 2024 310.955 (+39.80 %, adjustment
$815.8 -> $800): $2,850 for 2025; Sep 2024-Aug 2025 319.205 (+43.51 %, $891.9 -> $875): $2,925 for 2026. -/
def ilBasicAmount (y : Nat) : Int := if y == 2026 then 2925 else 2850

/-- 35 ILCS 5/204 (g), 208, 201 (m): no exemption or credit above $500,000 (spouses filing jointly) or $250,000. -/
def ilAgiCap (married : Bool) : Int := if married then 500000 else 250000

structure IlResult where
  agi : Int
  base : Int
  allocable : Int
  exemption : Int
  net : Int
  tax : Int
  nonref : Int
  eic : Int
  ctc : Int
  deriving Inhabited

def ilCompute (g : CanonGlobal) : Option IlResult := do
  let h := hr g
  let y := g.year
  guard (y == 2025 || y == 2026)
  let (agi, eitc) ← fedAgiEitc? g g.raw
  let (agiNoRet, _) ← fedAgiEitc? g (zeroRetirement g.raw)
  let married := g.household.married
  let filers := if married then g.household.adults.take 2 else g.household.adults.take 1
  let adultsJ := arr (h.getObjValD "adults")
  let filersJ := if married then adultsJ.take 2 else adultsJ.take 1
  -- 203 (a) (2) (A), (D-15): additions
  let additions := pos (intField h "taxExemptInterest") + pos (intField h "nonIlMuniInterest")
    + pos (intField h "municipalBondInterestOutOfState") + pos (intField h "bonusDepreciationAdj")
  -- (F), (W), (L): retirement distributions, Roth conversions and social security included in federal AGI
  let retSs := pos (agi - agiNoRet)
  -- (N): U.S. obligation interest, as part of the interest in federal AGI
  let usOblig := min (pos (intField h "usTreasuryInterest")) (pos g.household.interest + (routedAdd g).interest)
  -- (E): Armed Forces and National Guard pay, as part of the wages in federal AGI
  let wages := isum (g.household.adults.map (·.wages))
  let military := min (hhAdultSum h "militaryPay") (pos wages)
  -- (Y): $10,000 a taxpayer (each spouse of a joint return is a taxpayer; a separate return is one taxpayer's)
  let nTaxpayers : Int := if married && boolField h "filingSeparately" then 1 else filers.length
  let c529 := min (hhAdultSum h "il529Contribution") (10000 * nTaxpayers)
  -- (HH): "a maximum of $10,000" to an Illinois ABLE account, years 2018-2027
  let able := min (pos (intField h "ilAbleContribution")) 10000
  let zSub := pos (intField h "ilBonusDepreciationSubtraction")
  let base := agi + additions - retSs - usOblig - military - c529 - able - zSub
  -- 204 (a), Article 3: a nonresident's base income allocable to Illinois
  let nonres := (h.getObjValD "resident") == Json.bool false
  let src := pos (intField h "ilSourceIncome") + pos (intField h "ilSourceWages")
  let allocable := if nonres then min src (pos base) else base
  -- 204 (b), (c): basic amount for the taxpayer and each further exemption under IRC 151 (spouse, dependents)
  let basic := ilBasicAmount y
  let dependentFiler := boolField h "claimedAsDependent"
  let nEx : Int := filers.length + g.household.children.length
  let basicPart := if dependentFiler && base > basic then basic * (nEx - 1) else basic * nEx
  -- 204 (d): $1,000 for each filer 65 or older, $1,000 for each blind filer
  let nAged : Int := (filers.filter (fun a => a.age ≥ 65)).length
  let nBlind : Int := (filersJ.filter (fun a => boolField a "blind")).length
    + (if filersJ.all (fun a => !boolField a "blind") && boolField h "blind" then 1 else 0)
  let fullEx := if agi > ilAgiCap married then 0 else basicPart + 1000 * (nAged + nBlind)
  let exemption := if nonres then (if base ≤ 0 then 0 else (fullEx * allocable) / base) else fullEx
  let net := pos (allocable - exemption)
  -- 201 (b) (5.4): 4.95 %
  let tax := divR .down (net * 495) BP
  -- nonrefundable credits: 208 (5 % of residence property tax), 201 (m), 225, 234
  let capOk := agi ≤ ilAgiCap married
  let propCr := if capOk && !nonres then divR .down (pos (intField h "propertyTaxPaid") * 5) 100 else 0
  let pupils := max 1 (intField h "k12Pupils" 1)
  let k12 := if capOk && !nonres then min 750 (divR .down (pos (pos (intField h "k12Expenses") - 250 * pupils) * 25) 100) else 0
  let teacher := min 500 (hhAdultSum h "ilTeacherSupplies")
  let nVol : Int := (adultsJ.filter (fun a => boolField a "volunteerEmergencyWorker")).length
    + (if adultsJ.all (fun a => !boolField a "volunteerEmergencyWorker") && boolField h "volunteerEmergencyWorker" then 1 else 0)
  let vol := 500 * nVol
  let nonref := min tax (propCr + k12 + teacher + vol)
  -- 212: 20 % of the federal EITC, refundable; (b-5), (b-10): no age requirement for ages 18-24 and 65+
  let noKids := g.household.children.isEmpty
  let eitcAgeFree ← if noKids then (fedAgiEitc? g (eitcAges g.raw)).map (·.2) else some eitc
  let eic0 := divR .down (eitcAgeFree * 20) 100
  let eic := if nonres then (if base ≤ 0 then 0 else (eic0 * allocable) / base) else eic0
  -- 244: 40 % of the 212 credit (2025 on) with a qualifying child under 12 at year end, refundable
  let ctc := if g.household.children.any (fun c => c.age < 12) then divR .down (eic * 40) 100 else 0
  pure { agi, base, allocable, exemption, net, tax, nonref, eic, ctc }

def ilCharges (g : CanonGlobal) : List Charge :=
  match ilCompute g with
  | none => []
  | some r =>
    [charge .pit "Illinois income tax" r.allocable (fun _ => r.net) (fun _ => r.tax)
      (credit := r.nonref + r.eic + r.ctc) (refundable := true) (level := .state)
      (statute := s!"35 ILCS 5/201 (b) (5.4) (4.95 %), 203 (a) (federal AGI {r.agi}; additions (A), (D-15); subtractions (E), (F), (L), (N), (W), (Y), (Z), (HH)), 204 (b), (c), (d), (g) (basic amount {ilBasicAmount g.year} a person and dependent, $1,000 aged / blind, none above $250,000/$500,000 AGI; exemption {r.exemption}), Article 3 (nonresident allocation), 208, 201 (m), 225, 234 (nonrefundable {r.nonref}), 212 (20 % of the federal EITC, ages 18-24 and 65+ included: {r.eic}), 244 (40 % of it with a child under 12: {r.ctc}); tax years 2025, 2026")]

def ilNotes (g : CanonGlobal) : List String :=
  let h := hr g
  if strField h "usState" != "IL" then [] else
  (if g.year != 2025 && g.year != 2026 then ["1100 incomplete: Illinois income tax is read only for 2025 and 2026"] else []) ++
  (if g.household.married && boolField h "filingSeparately" then
    ["1100 incomplete: Illinois separate returns of spouses (35 ILCS 5/502 (c)) are not modelled: the federal model files married couples jointly; the 203 (a) (2) (Y) cap is one taxpayer's $10,000"] else []) ++
  (if g.household.adults.length == 2 && !g.household.married then
    ["1100 incomplete: two unmarried adults: Illinois 204 (g), 208 and 201 (m) AGI limits are tested on the household's combined federal AGI, not each return's"] else []) ++
  (if (h.getObjValD "entityType") == Json.str "trust" then
    ["1100 incomplete: Illinois trust and estate income tax and replacement tax (201 (b) (5.4), (c), (d)) are not modelled for a household line"] else []) ++
  (if (intField h "otherStateTaxPaid") > 0 then
    ["1100 incomplete: Illinois credit for tax paid to other states (601 (b) (3)) is not modelled"] else [])

end UsGlobal.StatePitB
