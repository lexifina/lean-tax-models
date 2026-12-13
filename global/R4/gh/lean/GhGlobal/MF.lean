import GhGlobal.Model
import GhGlobal.Y2026.Model
import GhGlobal.Cover
import GhGlobal.CxeConcepts
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# GH: statutory corrections to the household and company lines (cover/MF), 2025 and the 2026 key

Ghana, Income Tax Act 2015 (Act 896) as amended (Acts 1094, 1134 checked; held OCR text `act896_ocr.txt`).

* Household `dividends` and `rentalIncome` (residential): final withholding of 8 % (s. 115, 119, First Schedule para 8 (1) (b)): the model's own `incomes` families, run on the aggregate.
* Household `interest`: interest paid to a resident individual by a resident financial institution or on government securities is exempt (s. 7); other interest bears the final 8 % withholding of First Schedule para 8 (1) (b). The aggregate is taxed when `incomePayers.interest.payer` is company, individual, fund or other.
* Company `dividendsReceived`: s. 58 (3): a dividend paid to a resident company by another resident company is exempt where the recipient controls at least 25 % of the payer's voting power.

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace GhGlobal.MF
open TaxKernel TaxKernel.Global Lean

def pct (bp x : Int) : Int := divR .down (bp * x) BP

/-- An adult's wages raised by `d` (the year's own PIT then taxes the amount at its scale). -/
def addWages (c : HouseholdLine) (i : Nat) (d : Int) : HouseholdLine :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with wages := a.wages + d } else a),
           raw := let as := TaxKernel.K.«adults».arr c.raw
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«wages».name (toJson (TaxKernel.K.«wages».int a + d)))) else c.raw }

/-- Income tax (the 1100 charges of the year's PIT line) with `prev ++ adds` added to the adults' wages, less with
`prev` alone: the amounts taxed at the scale on top of the income already there. -/
def stackedFrom (m : GlobalModel) (args : List String) (g : CanonGlobal) (prev adds : List (Nat × Int)) : Int :=
  if adds.all (·.2 == 0) then 0 else
  let c := m.route g
  let c0 := prev.foldl (fun c (i, d) => addWages c i d) c
  jsonIncomeTax (m.pit args (adds.foldl (fun c (i, d) => addWages c i d) c0)) - jsonIncomeTax (m.pit args c0)

/-- A household total split between the adults as the kernel splits investment income (half each for a couple). -/
def split (g : CanonGlobal) (x : Int) : List (Nat × Int) :=
  if 2 ≤ g.household.adults.length then [(0, half1 (pos x)), (1, half2 (pos x))] else [(0, pos x)]

/-- Each adult's self-employment income. -/
def seOf (g : CanonGlobal) : List (Nat × Int) := g.household.adults.zipIdx.map fun (a, i) => (i, pos a.selfEmployment)

/-- Who pays a household aggregate (`incomePayers.<k>.payer`: bank, company, government, fund, individual, other;
"" when not given). -/
def payerOf (g : CanonGlobal) (k : String) : String :=
  match g.raw.getObjVal? TaxKernel.K.«incomePayers».name with
  | .ok o => (match o.getObjVal? k with
      | .ok f => (match f.getObjVal? TaxKernel.K.«payer».name with | .ok (.str s) => s | _ => "")
      | _ => "")
  | _ => ""

/-- The year's own family of that name run on a household aggregate as one more `incomes` record of the kind: the
charges of that record (rates, bands and dates as the family applies them), booked under `event`. -/
def viaRecord (m : GlobalModel) (args : List String) (g : CanonGlobal) (name : String) (k : IncomeKind) (x : Int)
    (event : String) : List Charge :=
  if x ≤ 0 then [] else
  match m.families.find? (·.name == name) with
  | none => []
  | some f =>
    let n := g.incomes.length
    let g' : CanonGlobal := { g with incomes := g.incomes ++ [{ kind := k, amount := x }] }
    -- L057 (reviewer D10): the record's charges by the index the making rule tags (`Charge.record`), not by the event text
    ((f.run args g' []).filter (fun c => c.record == some n)).map fun c => { c with event := event, record := none }

/-- An adult stated as not resident (`adults[i].resident = false`). -/
def nrAdult (g : CanonGlobal) (i : Nat) : Bool := (adultNationality g i).resident == some false

/-- The part of a household total that belongs to non-resident adults (the kernel's split). From 2026 that part bears
the non-resident final withholding rates the GRA lists (Withholding Tax page, official secondary; Act 896 First Schedule
para 8 scan not read): "Non-residential Person Income Rate% Dividends 8 ... Royalties, natural resources payments and
rents 15 ... Interest income (excluding individuals) 8". Dividends are 8 % for both, so only rent and interest move. -/
def nrPart (g : CanonGlobal) (x : Int) : Int := sumInts (((split g x).filter (fun (i, _) => nrAdult g i)).map (·.2))

/-- An adult's self-employment income raised by `d` (the year's PIT adds it in full to the assessable income). -/
def addSe (c : HouseholdLine) (i : Nat) (d : Int) : HouseholdLine :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with selfEmployment := a.selfEmployment + d } else a),
           raw := let as := TaxKernel.K.«adults».arr c.raw
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«selfEmployment».name (toJson (TaxKernel.K.«selfEmployment».int a + d)))) else c.raw }

/-- Act 896 s. 6 (1) (a) (ii): income from an investment includes "a gain from the realisation of an investment asset";
First Schedule para 1 (3) (Act 1094 s. 13 (a)): the individual "may elect that the gain ... is taxed at the rate of
twenty-five per cent". A household `capitalGains` total given without disposal records is that gain (net of the year):
taxed as the model taxes a disposal record, the lower of the scale on top of the other income and 25 %. With disposal
records on the line the records are the gain and the total is not charged again. -/
def gainsAggregate (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  let x := g.household.capitalGains
  if x ≤ 0 || !g.disposals.isEmpty || !(m.year == 2025 || m.year == 2026) then [] else
  let c := m.route g
  let base := jsonIncomeTax (m.pit args c)
  let due := sumInts ((split g x).map fun (i, d) =>
    if d ≤ 0 then 0 else min (jsonIncomeTax (m.pit args (addSe c i d)) - base) (pct 2500 d))
  [flatCharge .pit "Income tax on gains from the realisation of investment assets (household total; 25 % election)" due
    (statute := "Income Tax Act 2015 (Act 896) s. 6 (1) (a) (ii), s. 35 (1); First Schedule para 1 (3) as substituted by Act 1094 (2023) s. 13 (a): the lower of the scale and 25 % of the gain")]

/-- Act 896 First Schedule para 1 (4) as substituted by Act 1094 (2023) s. 13 (a): "Where an individual receives a gift
other than a gift received in respect of business or employment, the individual may elect to pay tax at the rate of
twenty-five per cent"; para 1 (5): the remainder of the chargeable income at the para 1 (1) rates. A gift a household
adult receives from an unrelated person (`transfers`, kind gift, relation unrelated) is charged the lower of the scale
on top of the adult's other income (and of a household gains total) and 25 %. Gifts from relatives are not charged
here (no exemption text was read for them; left as before). -/
def giftsReceived (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if !(m.year == 2025 || m.year == 2026) then [] else
  let c := m.route g
  let gains := if g.household.capitalGains > 0 && g.disposals.isEmpty then split g g.household.capitalGains else []
  (g.household.adults.zipIdx.filterMap fun (_, i) =>
    let x := sumInts ((g.transfers.filter fun t => t.kind == .gift && t.relation == .unrelated && t.person == i).map fun t => pos t.value)
    if x ≤ 0 then none else
    let c0 := gains.foldl (fun c (k, d) => if k == i then addSe c k d else c) c
    let due := min (jsonIncomeTax (m.pit args (addSe c0 i x)) - jsonIncomeTax (m.pit args c0)) (pct 2500 x)
    some (flatCharge .pit "Income tax on a gift received (not in respect of business or employment; 25 % election)" due
      (statute := "Income Tax Act 2015 (Act 896) First Schedule para 1 (4), (5) as substituted by Act 1094 (2023) s. 13 (a): the lower of the scale and 25 % of the gift")))

set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let h := g.household
  gainsAggregate m args g ++
  giftsReceived m args g ++
  (if (m.year == 2025 || m.year == 2026) && (true) then viaRecord m args g "1100 Final withholding tax on dividends paid by resident companies (8 %)" .dividend (h.dividends) "household dividends" else [])
  ++ (if (m.year == 2025 || m.year == 2026) && (true) then viaRecord m args g "1100 Final withholding tax on rent paid to a resident individual for residential property (8 %)" .rent (h.rentalIncome - (if m.year == 2026 then nrPart g h.rentalIncome else 0)) "household rent" else [])
  ++ (if m.year == 2026 then (let y := nrPart g h.rentalIncome; if 0 < y then [charge .pit "Final withholding tax on rent paid to a non-resident person (15 %)" y id (fun z => pct 1500 z) (eventTag := some .householdRent) (statute := "GRA Withholding Tax page (non-residential person: rents 15 %, final); Act 896 s. 115, First Schedule para 8")] else []) else [])
  ++ (if m.year == 2026 then (let y := nrPart g h.interest; if 0 < y && payerOf g "interest" != "individual" then [charge .pit "Final withholding tax on interest paid to a non-resident person (8 %)" y id (fun z => pct 800 z) (event := "household interest") (statute := "GRA Withholding Tax page (non-residential person: interest income, excluding interest paid by individuals, 8 %, final); Act 896 s. 115, First Schedule para 8")] else []) else [])
  ++ (if (m.year == 2025 || m.year == 2026) then ((let x := h.interest - (if m.year == 2026 then nrPart g h.interest else 0); let p := payerOf g "interest"; if 0 < x && (p == "company" || p == "individual" || p == "fund" || p == "other") then [charge .pit "Final withholding tax on interest paid to a resident individual (8 %)" x id (fun y => pct 800 y) (event := "household interest") (statute := "Act 896 s. 115, First Schedule para 8 (1) (b) (8 %, final); interest from resident financial institutions and government securities exempt (s. 7)")] else [])) else [])

/-- Dividends a company receives that the statute leaves out of its taxable profit (participation or intercorporate
dividend rule; see the module doc). `company.foreignDividendsReceived`: the part of `dividendsReceived` paid by
non-resident companies, outside the domestic rule (absent: 0). -/
def exemptDivs (m : GlobalModel) (g : CanonGlobal) : Int :=
  let co := g.company
  let dom := pos (co.dividendsReceived - pos (TaxKernel.K.«foreignDividendsReceived».int (match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Json.null) 0))
  min (pos co.dividendsReceived) ((if (m.year == 2025 || m.year == 2026) && decide (2500 ≤ g.company.participationBp) then pct 10000 dom else 0))

def dropDivs (g : CanonGlobal) (ex : Int) : CanonGlobal :=
  let co := g.company
  let co' : Company := { co with profit := co.profit - ex, dividendsReceived := co.dividendsReceived - ex }
  { g with company := co' }

/-- The corporate income tax families see the company with the exempt dividends taken out of profit. -/
def wrapCit (m : GlobalModel) (f : Family) : Family :=
  if f.covers.any (· == .cit) then
    { f with run := fun a g p =>
        let ex := if g.entity == .company then exemptDivs m g else 0
        if ex ≤ 0 then f.run a g p else f.run a (dropDivs g ex) p }
  else f

set_option linter.unusedVariables false in
def coCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else []

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", covers := [],
     run := fun args g _ => charges m args g ++ coCharges m args g }

def withMF (m : GlobalModel) : GlobalModel := { m with families := m.families.map (wrapCit m) ++ [family m] }

-- base: GhGlobal.Cover.dated
def before : DatedModel := GhGlobal.Cover.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end GhGlobal.MF

-- B8 statute tests: begin
/- B8 (wrong-number detection): the 2026 household heads of `GhGlobal.MF.charges` on the 2026 model, by hand.
Act 896 First Schedule para 8 with s. 115 and the GRA Withholding Tax page: rent paid to a non-resident 15 % final
(1,000,000 -> 150,000); interest paid by a company to a non-resident 8 % (1,000,000 -> 80,000); interest paid by a
company to a resident individual 8 % final (1,000,000 -> 80,000). First Schedule para 1 (3) (Act 1094 s. 13 (a)): a
household gain of 1,000,000 with no other income is charged the lower of the scale and 25 %: the 2026 scale on top of
nothing is (8 x 303,244 + 4 x 303,453) / 12 = 303,313 (Act 1111 bands as printed, 0 / 5 / 10 / 17.5 / 25 / 30 /
35 % over 5,880 / 7,200 / 8,760 / 46,760 / 238,760 / 600,000: 66 + 156 + 6,650 + 48,000 + 108,372 + 140,000 = 303,244;
Act 1178 bands over 7,056 / 8,016 / 9,216 / 44,016 / 236,016 / 600,000: 48 + 120 + 6,090 + 48,000 + 109,195 + 140,000
= 303,453), so 25 % = 250,000 is due. s. 59 (participation exemption as modelled, 25 % holding): a resident company holding 25 % of the
payer leaves 1,000,000 of domestic dividends out of profit; at 24.99 % nothing. -/
-- provenance: statute (Income Tax Act 2015 (Act 896) First Schedule paras 1 (3) and 8, s. 115; GRA Withholding Tax page 2026, via anchor anchor_GhGlobal_Y2026_Pit_sched26 / anchor_GhTax_schedExplicit)
#guard (match Lean.Json.parse "{\"id\":\"g\",\"year\":2026,\"household\":{\"adults\":[{\"age\":40,\"resident\":false}],\"rentalIncome\":1000000}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with | .ok g => ((GhGlobal.MF.charges GhGlobal.Y2026.model [] g).filter (·.due != 0)).map (·.due) == [150000] | .error _ => false) | .error _ => false)
#guard (match Lean.Json.parse "{\"id\":\"g\",\"year\":2026,\"household\":{\"adults\":[{\"age\":40,\"resident\":false}],\"interest\":1000000},\"incomePayers\":{\"interest\":{\"payer\":\"company\"}}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with | .ok g => ((GhGlobal.MF.charges GhGlobal.Y2026.model [] g).filter (·.due != 0)).map (·.due) == [80000] | .error _ => false) | .error _ => false)
#guard (match Lean.Json.parse "{\"id\":\"g\",\"year\":2026,\"household\":{\"adults\":[{\"age\":40}],\"interest\":1000000},\"incomePayers\":{\"interest\":{\"payer\":\"company\"}}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with | .ok g => ((GhGlobal.MF.charges GhGlobal.Y2026.model [] g).filter (·.due != 0)).map (·.due) == [80000] | .error _ => false) | .error _ => false)
#guard ((GhGlobal.MF.gainsAggregate GhGlobal.Y2026.model [] { id := "g", household := { id := "g", adults := [{ age := 40 }], capitalGains := 1000000 } }).map (·.due)) == [250000]
#guard GhGlobal.MF.exemptDivs GhGlobal.Y2026.model { id := "c", entity := .company, household := { id := "c" }, company := { dividendsReceived := 1000000, participationBp := 2500 } } == 1000000
#guard GhGlobal.MF.exemptDivs GhGlobal.Y2026.model { id := "c", entity := .company, household := { id := "c" }, company := { dividendsReceived := 1000000, participationBp := 2499 } } == 0
-- B8 statute tests: end

-- B8 statute tests (2): begin
/- B8 (wrong-number detection), more of the 2026 path. Act 896 Fifth Schedule para 1 (a) (GRA Personal Tax Relief page,
law/gh_gra_personal_tax_relief_page_2026-11-26.html: "The relief is GH¢1,200 per Year"): a married single earner (either
spouse order) claims 1,200 of reliefs; with two children of 8 and 10, 1,200 + 2 x 600 = 2,400. Act 896 First Schedule
para 8 (8 %, final) on 2026 MF.charges: resident dividends and residential rent of 1,000,000 -> 80,000 each. A company
holding 25 % with 1,000,000 of dividends of which 500,000 foreign: only the 500,000 domestic part leaves profit. -/
-- provenance: statute (Act 896 s. 51, Fifth Schedule para 1 (a), (d), First Schedule para 8, via anchor anchor_GhGlobal_divWht / anchor_GhGlobal_rentWht)
#guard (GhGlobal.Y2026.Pit.k26.computeWith [] GhGlobal.Y2026.Pit.hM1).detail.lookup "reliefs" == some (Lean.toJson (1200 : Int))
#guard (GhGlobal.Y2026.Pit.k26.computeWith [] GhGlobal.Y2026.Pit.hM2).detail.lookup "reliefs" == some (Lean.toJson (1200 : Int))
#guard (GhGlobal.Y2026.Pit.k26.computeWith [] (GhGlobal.Y2026.Pit.hW36 [{ age := 8 }, { age := 10 }])).detail.lookup "reliefs" == some (Lean.toJson (2400 : Int))
#guard ((GhGlobal.MF.charges GhGlobal.Y2026.model [] { id := "d", household := { id := "d", adults := [{ age := 40 }], dividends := 1000000 } }).map (·.due)) == [80000]
#guard ((GhGlobal.MF.charges GhGlobal.Y2026.model [] { id := "r", household := { id := "r", adults := [{ age := 40 }], rentalIncome := 1000000 } }).map (·.due)) == [80000]
#guard (match Lean.Json.parse "{\"id\":\"c\",\"year\":2026,\"entity\":\"company\",\"company\":{\"dividendsReceived\":1000000,\"foreignDividendsReceived\":500000,\"participationBp\":2500}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with | .ok g => GhGlobal.MF.exemptDivs GhGlobal.Y2026.model g == 500000 | .error _ => false) | .error _ => false)
-- B8 statute tests (2): end
