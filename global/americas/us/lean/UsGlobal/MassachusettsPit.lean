import UsGlobal.Pit
import UsGlobal.StateParams26
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Massachusetts personal income tax, tax year 2026: Part A 8.5 % and 12 % gains, exempt contributory pensions, rent
and commuter deductions, No Tax Status and the Limited Income Credit 

The 2026 resident tax of the parameter engine (`StateParams26.pMA`: 5 % on gross income less the social security and
Medicare deduction and the exemptions, 4 % surtax above $1,107,750) taxes every income at 5 % and has none of the rules
below. This module computes the Form 1 tax with them and adds the difference to the engine's charge as one line.

Official text read (Massachusetts Department of Revenue, mass.gov, read on 4 Dec 2026 in the laptop browser; malegislature.gov
refuses every route, so the Department's pages and the 2025 Form 1 booklet, which state the rules of M.G.L. c. 62, are the source):
- Tax Rates page (updated December 30, 2025): "Short-term capital gains from the sale or exchange of capital assets 8.5%";
  "Long-term gains from sale or exchange of collectibles 12.00% (subject to a 50% deduction)"; "Tax year 2026: For income
  exceeding $1,107,750, there is an additional surtax of 4%" (M.G.L. c. 62 s. 4 (a), (b), (c), (d)).
- No Tax Status and Limited Income Credit page (updated January 7, 2026): NTS maximum Massachusetts AGI $8,000 single,
  $14,400 + $1,000 per dependent head of household, $16,400 + $1,000 per dependent joint; LIC maximum $14,000 single,
  $25,200 + $1,750 head of household, $28,700 + $1,750 joint; "Married filing separate taxpayers don't qualify for either"
  (M.G.L. c. 62 s. 5 (a)).
- 2025 Form 1 instruction booklet (mass.gov/doc/2025-form-1-instructions, 637,936 bytes): Massachusetts AGI worksheet = total
  5 % income (Form 1 line 10) less Schedule Y lines 2-9b and 10, plus Schedule B line 35 and Schedule D line 19; Form 1,
  Line 29 Worksheet: "3. Subtract line 2 from line 1 ... 4. Enter ... the amount of tax from Form 1, line 28 ... 5. Multiply
  line 3 by 10% (.10) ... 6. If line 4 is larger than line 5, subtract line 5 from line 4" (the credit); Rental Deduction:
  "one-half (50%) of the rent you paid ... (up to a maximum of $4,000 per return) for your principal residence in
  Massachusetts" (M.G.L. c. 62 s. 3 B (a) (9)); Commuter Deduction: "applies only to the portion of such expended amount
  that exceeds $150, and the total amount deducted cannot exceed $750", joint filers "for each individual" (s. 3 B (a)
  (15)); "exempt pensions include contributory pensions from the U.S. Government or the Commonwealth of Massachusetts and
  its political subdivisions, and noncontributory military pensions" (s. 2 (a) (2) (E)); excess exemptions over 5 % income
  after deductions (Form 1 line 18 over line 17) "may be applied against any interest and dividend income and income taxed
  at 8.5% or 12%. Any remaining excess amount may then be applied against any long-term capital gain income".
- 2025 Schedule B (mass.gov/doc/2025-schedule-b-interest-dividends-and-certain-capital-gains-and-losses): line 37 = line 35
  less the excess exemptions (line 36); line 38 (5 % interest and dividends) = line 37 or line 9, the smaller; line 39 =
  line 37 less line 38 (8.5 % and 12 % gains); booklet "Schedule B, Line 39 Worksheet": 12 % income = the smaller of line 39
  and the long-term gains deduction (line 27) less line 36; 8.5 % income = the rest.

Inputs (all optional; a household without them and above the LIC limits is unchanged):
| Key | Rule |
|---|---|
| household `shortTermCapitalGains` | Part A gains at 8.5 % |
| household `collectiblesGains` | Part A collectibles gain, 50 % deducted, the rest at 12 % |
| adult `contributoryPublicPension` (or `governmentPension`) true | that adult's `pension` is exempt |
| household `rentPaid` (principal residence in Massachusetts) | half, at most $4,000 |
| household `transitExpenses` / `commuterExpenses` (first filer), adult `commuterExpenses` | excess over $150, at most $750 each |
| (none) | No Tax Status and the Limited Income Credit by Massachusetts AGI, filing status and children |
-/
namespace UsGlobal.MassachusettsPit
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

def arr (j : Json) : List Json := match j with | .arr a => a.toList | _ => []

/-- Form 1 tax in 1/10000 dollar: Part B income after deductions `b`, exemptions `e`, Part A interest and dividends
`id`, short-term gains `s`, collectibles gain `c`, long-term gains `l`. -/
def taxBp (b e id s c l : Int) : Int :=
  let b := pos b
  let x := pos (e - b)                     -- excess exemptions (Form 1 line 18 over line 17)
  let bt := pos (b - e)
  let d := divR .down (pos c) 2            -- 50 % collectibles deduction (Schedule B line 27)
  let l35 := pos id + pos s + (pos c - d)
  let l37 := pos (l35 - x)
  let l38 := min l37 (pos id)
  let l39 := l37 - l38
  let y12 := min l39 (pos (d - x))
  let y85 := l39 - y12
  let lc := pos (pos l - pos (x - l35))    -- remaining excess against long-term gains
  let taxable := bt + l37 + lc
  (bt + l38 + lc) * 500 + y85 * 850 + y12 * 1200 + pos (taxable - 1107750) * 400

def rnd (bp : Int) : Int := divR .halfUp bp 10000

/-- Tax after No Tax Status and the Limited Income Credit (Form 1 lines 27-29). -/
def ntsLic (filing : StateEngine26.StFiling) (deps agi tax : Int) : Int :=
  let nts := if filing == UsGlobal.StateEngine26.StFiling.mfj then 16400 + 1000 * deps else if filing == UsGlobal.StateEngine26.StFiling.hoh then 14400 + 1000 * deps else 8000
  let lic := if filing == UsGlobal.StateEngine26.StFiling.mfj then 28700 + 1750 * deps else if filing == UsGlobal.StateEngine26.StFiling.hoh then 25200 + 1750 * deps else 14000
  if filing == UsGlobal.StateEngine26.StFiling.mfs then tax
  else if agi ≤ nts then 0
  else if agi ≤ lic then min tax (divR .halfUp ((agi - nts) * 10) 100)
  else tax

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard rnd (taxBp 58000 4400 0 50000 0 0) == 6930
#guard rnd (taxBp 0 4400 0 50000 0 0) == 3876
#guard rnd (taxBp 58000 4400 0 0 20000 0) == 3880
#guard ntsLic UsGlobal.StateEngine26.StFiling.single 0 9000 161 == 100
#guard ntsLic UsGlobal.StateEngine26.StFiling.mfj 0 20000 414 == 360
#guard ntsLic UsGlobal.StateEngine26.StFiling.single 0 7900 110 == 0

def charges (g : CanonGlobal) : List Charge :=
  let h := g.household.raw
  if g.entity == .company || g.year != 2026 || TaxKernel.K.«usState».str h != "MA" then [] else
  if !TaxKernel.K.«resident».bool h true || TaxKernel.K.«nonresident».bool h false || TaxKernel.K.«partYear».bool h false then [] else
  match StateEngine26.engineCompute StateParams26.pMA g with
  | none => []
  | some r =>
    let married := g.household.married
    let filers := if married then g.household.adults.take 2 else g.household.adults.take 1
    let rawAd := arr (h.getObjValD TaxKernel.K.«adults».name)
    let ra := routedAdd g
    let interest := pos (g.household.interest + ra.interest)
    let usEx := min (pos (TaxKernel.K.«usBondInterest».int h) + pos (TaxKernel.K.«usTreasuryInterest».int h)) interest
    let idv := interest - usEx + g.household.dividends + ra.dividends
    let ltcg := g.household.capitalGains + ra.capitalGains
    let payDed := isum (filers.map (fun a => min 2000 (divR .halfUp (pos a.wages * 765) 10000)))
    -- Part B after the social security and Medicare deduction, as the engine has it
    let partB := r.stAgi - idv - ltcg
    let adultFlag := fun (i : Nat) => ((rawAd.drop i).head?.map (fun j => TaxKernel.K.«contributoryPublicPension».bool j false || TaxKernel.K.«governmentPension».bool j false)).getD false
    let penEx := isum ((filers.zipIdx).map (fun (a, i) => if adultFlag i then pos a.pension else 0))
    let rentDed := min 4000 (divR .down (pos (TaxKernel.K.«rentPaid».int h)) 2)
    let commOf := fun (x : Int) => min 750 (pos (x - 150))
    let comm1 := pos (TaxKernel.K.«transitExpenses».int h) + pos (TaxKernel.K.«commuterExpenses».int h)
    let commAd := isum ((List.range filers.length).map (fun i => ((rawAd.drop i).head?.map (fun j => pos (TaxKernel.K.«commuterExpenses».int j))).getD 0))
    let commDed := if commAd > 0 then
        isum ((List.range filers.length).map (fun i => commOf (((rawAd.drop i).head?.map (fun j => pos (TaxKernel.K.«commuterExpenses».int j))).getD 0 + (if i == 0 then comm1 else 0))))
      else commOf comm1
    let stcg := pos (TaxKernel.K.«shortTermCapitalGains».int h)
    let coll := pos (TaxKernel.K.«collectiblesGains».int h)
    let deps : Int := g.household.children.length
    let base := rnd (taxBp partB r.exemptions idv 0 0 ltcg)
    let full0 := rnd (taxBp (partB - penEx - rentDed - commDed) r.exemptions idv stcg coll ltcg)
    let agi := pos (partB + payDed - penEx) + pos idv + stcg + (coll - divR .down coll 2) + pos ltcg
    let full := ntsLic r.filing deps agi full0
    let delta := full - base
    if delta == 0 then [] else
    [flatCharge .pit "Massachusetts income tax: Part A gains, exempt pensions, rent and commuter deductions, No Tax Status and Limited Income Credit" delta (level := .state) (base := agi)
      (statute := s!"M.G.L. c. 62 ss. 2 (a) (2) (E), 3 B (a) (9), (15), 4, 5 (a) (tax year 2026; DOR Tax Rates, NTS/LIC page, 2025 Form 1 booklet and Schedule B): Form 1 tax {full0} with short-term gains {stcg} at 8.5 %, collectibles {coll} (50 % deducted) at 12 %, exempt contributory pensions {penEx}, rent deduction {rentDed}, commuter deduction {commDed}; Massachusetts AGI {agi}, {r.filing}, dependents {deps}: after No Tax Status / Limited Income Credit {full}; engine tax {base}; difference {delta}")]

def family : Family :=
  { name := "1321 Massachusetts Form 1 rules beyond the parameter engine",
    covers := [],
    run := fun _ g _ => charges g }

def families : List Family := [family]

end UsGlobal.MassachusettsPit
