import KeGlobal.Model
import KeGlobal.Y2026.Model
import KeGlobal.Cover
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# KE: statutory corrections to the household and company lines (cover/MF), 2025 and the 2026 key

Kenya, Income Tax Act (Cap. 470), consolidation of 2025-07-01 (`world/B10-anglophone-africa/ke/law/ita_2025-07-01.txt`), unchanged for these rules in the 2026 key (KRA Finance Act 2026 summary).

* Household `interest` and `dividends`: resident withholding tax, Third Schedule Head B para 5 (a) dividends 15 %, (b) (ii) interest from other sources 15 %, final (the rates the model's `incomes` families already apply).
* Household `rentalIncome`: s. 6A residential rental income tax, 7.5 % of gross receipts (Head B para 10) when the year's rent is above KES 288,000 and not above KES 15,000,000; outside that band rent is income under s. 3 (2) (b), taxed at the Head B para 1 bands with the person's other income.
* Adults' `selfEmployment`: gains or profits from a business, s. 3 (2) (a), taxed at the Head B para 1 bands on top of employment income, with the Affordable Housing Levy of 1.5 % of gross income not from employment (Affordable Housing Act 2024 s. 4 (2) (b)); the year's PIT line computes both when the amount is stacked on the wages.
* Social Health Insurance Fund: a household whose income is not from salaried employment pays 2.75 % of household income, at least KES 300 a month (Social Health Insurance (General) Regulations 2024 reg. 18 (1)-(2)); the business income stands for the household income of the means-testing instrument.
* Company `dividendsReceived`: s. 7 (2): a dividend received by a resident company that controls 12.5 % or more of the voting power of the payer is not chargeable (financial institutions of the Fourth Schedule excepted, s. 7 (3): no input).

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace KeGlobal.MF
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

/-- An adult stated as not resident (`adults[i].resident = false`). -/
def nrAdult (g : CanonGlobal) (i : Nat) : Bool := (adultNationality g i).resident == some false

/-- The part of the household rent that belongs to non-resident adults (the kernel's split). From 2026: ITA s. 6B (1)
(Act No. 19 of 2026 s. 4): "Where the income of a non-resident person is accrued in or derived from the use or
occupation of property situated in Kenya, a tax to be known as non-resident rental income tax shall be payable by that
non-resident person at the rate specified in the Third Schedule which shall be a final tax on the income"; Third
Schedule Head B para 3 (c) (i): "in respect of a rent premium or similar consideration for the use or occupation of
immovable property, thirty per cent of the gross amount payable". That share leaves the resident rules (s. 6A, s. 3). -/
def nrRent (g : CanonGlobal) (x : Int) : Int := sumInts (((split g x).filter (fun (i, _) => nrAdult g i)).map (·.2))

set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let h := g.household
  (if (m.year == 2025 || m.year == 2026) then (let x := h.interest; if 0 < x then [charge .pit "Withholding tax on interest (resident)" x (fun y => pct 10000 (pos y)) (fun y => pct 1500 y) (event := "household interest") (statute := "ITA s. 35 (1); Third Schedule Head B para 5 (b) (ii) (15 %, other sources)")] else []) else [])
  ++ (if (m.year == 2025 || m.year == 2026) then (let x := h.dividends; if 0 < x then [charge .pit "Withholding tax on dividends (resident)" x (fun y => pct 10000 (pos y)) (fun y => pct 1500 y) (event := "household dividends") (statute := "ITA s. 35 (1); Third Schedule Head B para 5 (a) (15 %)")] else []) else [])
  ++ (if (m.year == 2025 || m.year == 2026) then (let a := seOf g; if a.any (0 < ·.2) then [flatCharge .pit "Income tax and Affordable Housing Levy on business income" (stackedFrom m args g ([]) a) (event := "business income") (statute := "ITA s. 3 (2) (a), Third Schedule Head B para 1 (bands, on top of employment income); Affordable Housing Act 2024 s. 4 (2) (b) (1.5 % of gross income not from employment)") (base := sumInts (a.map (·.2)))] else []) else [])
  ++ (if m.year == 2026 then (let y := nrRent g h.rentalIncome; if 0 < y then [charge .pit "Non-resident rental income tax" y (fun z => pct 10000 (pos z)) (fun z => pct 3000 z) (eventTag := some .householdRent) (statute := "ITA s. 6B (1) (Act No. 19 of 2026 s. 4); Third Schedule Head B para 3 (c) (i) (30 % of the gross rent of immovable property, final)")] else []) else [])
  ++ (if (m.year == 2025 || m.year == 2026) then (let x := h.rentalIncome - (if m.year == 2026 then nrRent g h.rentalIncome else 0); if 0 < x then (if (decide (288000 < x) && (decide (15000000 < 0) || decide (x ≤ 15000000))) then [charge .pit "Residential rental income tax" x (fun y => pct 10000 (pos y)) (fun y => pct 750 y) (eventTag := some .householdRent) (statute := "ITA s. 6A (1); Third Schedule Head B para 10 (7.5 % of gross rent between KES 288,000 and 15,000,000 a year)")] else (let a := (split g h.rentalIncome).filter (fun (i, _) => !(m.year == 2026 && nrAdult g i)); [flatCharge .pit "Income tax and Affordable Housing Levy on rental income" (stackedFrom m args g (([]) ++ (if (m.year == 2025 || m.year == 2026) then seOf g else [])) a) (eventTag := some .householdRent) (statute := "ITA s. 3 (2) (b), Third Schedule Head B para 1 (rent outside the s. 6A band, at the bands); Affordable Housing Act 2024 s. 4 (2) (b)") (base := x)])) else []) else [])
  ++ (if (m.year == 2025 || m.year == 2026) then ((let se := sumInts ((seOf g).map (·.2)); if 0 < se && sumInts (h.adults.map (·.wages)) ≤ 0 then [charge .sscSelf "Social Health Insurance Fund contribution (household not in salaried employment)" se id (fun y => max 3600 (pct 275 y)) (event := "household") (level := .social) (statute := "Social Health Insurance (General) Regulations 2024 reg. 18 (1)-(2): 2.75 % of household income, at least KES 300 a month")] else [])) else [])

/-- ITA s. 7 (2): the exclusion applies unless the receiving company "controls directly or indirectly less than
twelve and one-half per cent of the voting power" of the payer (basis points). -/
def divParticipationMinBp : Int := 1250

/-- Dividends a company receives that the statute leaves out of its taxable profit (participation or intercorporate
dividend rule; see the module doc). `company.foreignDividendsReceived`: the part of `dividendsReceived` paid by
non-resident companies, outside the domestic rule (absent: 0). -/
def exemptDivs (m : GlobalModel) (g : CanonGlobal) : Int :=
  let co := g.company
  let dom := pos (co.dividendsReceived - pos (TaxKernel.K.«foreignDividendsReceived».int (match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Json.null) 0))
  min (pos co.dividendsReceived) ((if (m.year == 2025 || m.year == 2026) && decide (divParticipationMinBp ≤ g.company.participationBp) then pct 10000 dom else 0))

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

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", covers := [.sscSelf], run := fun args g _ => charges m args g }

def withMF (m : GlobalModel) : GlobalModel := { m with families := m.families.map (wrapCit m) ++ [family m] }

def dated : DatedModel := { KeGlobal.Cover.dated with base := withMF KeGlobal.Cover.dated.base, years := KeGlobal.Cover.dated.years.map withMF }

end KeGlobal.MF

-- B8 statute tests: begin
/- B8 (wrong-number detection): the 2026 household heads of `KeGlobal.MF.charges` on the 2026 model, by hand.
ITA s. 6A with Third Schedule Head B para 10: residential rent "more than two hundred and eighty-eight thousand
shillings" and not above fifteen million: 7.5 % of the gross rent: 288,001 -> 21,600 (21,600.075, the shilling
dropped); 15,000,000 -> 1,125,000; 15,000,001 and 288,000 fall outside the band (Head B para 1 bands, s. 3 (2) (b)).
Head B para 5 (b) (ii), (a): 15 % on resident interest and dividends: 1,000,000 -> 150,000. Social Health Insurance
(General) Regulations 2024 reg. 18: a household not in salaried employment pays 2.75 % of household income, at least
KES 300 a month: business income 1,000,000 -> 27,500; 100,000 -> 2,750 < 3,600 (12 x 300) -> 3,600. -/
-- provenance: statute (ITA Cap. 470 s. 6A, Third Schedule Head B paras 5 and 10; SHI (General) Regulations 2024 reg. 18, via anchor anchor_KeGlobal_rentTax / anchor_KeGlobal_intWht_a21)
#guard ((KeGlobal.MF.charges KeGlobal.Y2026.model [] { id := "r", household := { id := "r", adults := [{ age := 40 }], rentalIncome := 288001 } }).map (·.due)) == [21600]
#guard ((KeGlobal.MF.charges KeGlobal.Y2026.model [] { id := "r", household := { id := "r", adults := [{ age := 40 }], rentalIncome := 15000000 } }).map (·.due)) == [1125000]
#guard ((KeGlobal.MF.charges KeGlobal.Y2026.model [] { id := "r", household := { id := "r", adults := [{ age := 40 }], rentalIncome := 15000001 } }).map (·.tax)) == ["Income tax and Affordable Housing Levy on rental income"]
#guard ((KeGlobal.MF.charges KeGlobal.Y2026.model [] { id := "r", household := { id := "r", adults := [{ age := 40 }], rentalIncome := 288000 } }).map (·.tax)) == ["Income tax and Affordable Housing Levy on rental income"]
#guard ((KeGlobal.MF.charges KeGlobal.Y2026.model [] { id := "i", household := { id := "i", adults := [{ age := 40 }], interest := 1000000 } }).map (·.due)) == [150000]
#guard ((KeGlobal.MF.charges KeGlobal.Y2026.model [] { id := "d", household := { id := "d", adults := [{ age := 40 }], dividends := 1000000 } }).map (·.due)) == [150000]
#guard (((KeGlobal.MF.charges KeGlobal.Y2026.model [] { id := "s", household := { id := "s", adults := [{ age := 40, selfEmployment := 1000000 }] } }).filter (·.oecd == .sscSelf)).map (·.due)) == [27500]
#guard (((KeGlobal.MF.charges KeGlobal.Y2026.model [] { id := "s", household := { id := "s", adults := [{ age := 40, selfEmployment := 100000 }] } }).filter (·.oecd == .sscSelf)).map (·.due)) == [3600]
/- ITA s. 6B (1) with Third Schedule Head B para 3 (c) (i): rent of immovable property paid to a non-resident, 30 % of the
gross amount, final; that share leaves the s. 6A band: 1,000,000 -> 300,000 and nothing else. Business income of a
household in 2026 is charged at the bands (s. 3 (2) (a)) and, with no wages, SHIF (reg. 18). s. 7 (2): a resident
company controlling twelve and one-half per cent or more of the payer's voting power leaves the dividend out of its
taxable profit: 1,000,000 at 12.5 % -> 1,000,000 exempt; at 12.49 % -> none. -/
-- provenance: statute (ITA Cap. 470 s. 6B (1), Third Schedule Head B para 3 (c) (i), s. 3 (2) (a), s. 7 (2); SHI (General) Regulations 2024 reg. 18, via anchor anchor_KeGlobal_nonResident_a21)
#guard (match Lean.Json.parse "{\"id\":\"n\",\"year\":2026,\"household\":{\"adults\":[{\"age\":40,\"resident\":false}],\"rentalIncome\":1000000}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with | .ok g => (KeGlobal.MF.charges KeGlobal.Y2026.model [] g).map (·.due) == [300000] | .error _ => false) | .error _ => false)
#guard ((KeGlobal.MF.charges KeGlobal.Y2026.model [] { id := "s", household := { id := "s", adults := [{ age := 40, selfEmployment := 1000000 }] } }).map (·.tax)) == ["Income tax and Affordable Housing Levy on business income", "Social Health Insurance Fund contribution (household not in salaried employment)"]
#guard KeGlobal.MF.exemptDivs KeGlobal.Y2026.model { id := "c", entity := .company, household := { id := "c" }, company := { dividendsReceived := 1000000, participationBp := 1250 } } == 1000000
#guard KeGlobal.MF.exemptDivs KeGlobal.Y2026.model { id := "c", entity := .company, household := { id := "c" }, company := { dividendsReceived := 1000000, participationBp := 1249 } } == 0
-- B8 statute tests: end

-- B8 statute tests (2): begin
/- B8 (wrong-number detection), more of the 2026 path. The fixtures' taxable income exactly (the tax itself is rounded to
the shilling, so a one-shilling change of wages can hide in it): 1,200,000 -> 1,078,680 (as above); 2,400,000 -> 2,400,000
- 75,600 - 66,000 - 36,000 = 2,222,400 (ITA s. 22A: NSSF 75,600 below 30 % and 360,000; SHIF 2.75 % of 200,000 x 12; AHL
1.5 % x 12). VAT Act s. 5 (2) (b) 16 % on a registered company's sales of 1,000,025 -> 160,004 (whole-shilling sales tax only: 16 % of
it is a whole number of shillings). -/
-- provenance: statute (ITA Cap. 470 ss. 12C, 22A, Third Schedule Head B para 9; NSSF Act 2013 Third Schedule; VAT Act Cap. 476 s. 5 (2) (b), law/ke_income_tax_act_2026_kra_official.pdf.txt, via anchor anchor_KeGlobal_totCharge_a21 / anchor_KeGlobal_vatK)
#guard KeGlobal.Y2026.Pit.hR.adults.map (fun a => (KeGlobal.Y2026.Pit.person26 none a true).taxable) == [1078680]
#guard KeGlobal.Y2026.Pit.hNR.adults.map (fun a => (KeGlobal.Y2026.Pit.person26 none a true).taxable) == [1078680]
#guard KeGlobal.Y2026.Pit.hHi.adults.map (fun a => (KeGlobal.Y2026.Pit.person26 none a true).taxable) == [2222400]
#guard (match Lean.Json.parse "{\"id\":\"v\",\"year\":2026,\"entity\":\"company\",\"date\":\"2026-03-15\",\"company\":{\"vatRegime\":\"keRegistered2026\",\"vatDomesticResident\":true,\"vatOrdinaryCorporation\":true,\"sales\":[{\"good\":\"other\",\"sub\":\"keOrdinaryDomestic\",\"net\":1000025}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with | .ok g => (KeGlobal.Y2026.keOrdinaryBusiness26 g).map (·.due) == [160004] | .error _ => false) | .error _ => false)
-- B8 statute tests (2): end

-- B8 statute tests (3): begin
/- B8 (wrong-number detection): ITA s. 7 (2) (law/ke_income_tax_act_2026_kra_official.pdf.txt): a resident company controlling
12.5 % or more of a resident payer leaves that dividend out of its profit; of 1,000,000 received, 500,000 paid by
non-resident companies stays taxable: 500,000 exempt (the min with the total had hidden the rate). -/
-- provenance: statute (ITA Cap. 470 s. 7 (2), law/ke_income_tax_act_2026_kra_official.pdf.txt)
#guard (match Lean.Json.parse "{\"id\":\"c\",\"year\":2026,\"entity\":\"company\",\"company\":{\"dividendsReceived\":1000000,\"foreignDividendsReceived\":500000,\"participationBp\":1250}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with | .ok g => KeGlobal.MF.exemptDivs KeGlobal.Y2026.model g == 500000 | .error _ => false) | .error _ => false)
-- B8 statute tests (3): end
