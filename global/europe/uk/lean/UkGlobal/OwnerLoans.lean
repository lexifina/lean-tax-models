import TaxKernel.Global
import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Loans between an owner-manager and the closely held company (`ownerLoans`, concept-1, GFL 30 Nov 2026)

Reads the concept `ownerLoans` registered in `cover/registry/inputs.jsonl` (`by: GFL`): a list of loans
`{direction ("toOwner" | "fromOwner"), principal, rateBp, monthsOutstanding (absent: 12), repaidWithinMonths (months
after the end of the company's year; absent: not repaid), writtenOff}`. On a company line it is read from
`company.ownerLoans` (the company's side); on a household line from `household.adults[i].ownerLoans` (adult i is the
owner). The interest at `rateBp` is already in the other inputs; this layer adds only what the statute adds.
A line without `ownerLoans` is answered by the model unchanged: the family books nothing (`family_none`).
Statutes wired for this country: see `params` and `params26` at the end of the file.
-/

namespace UkGlobal.OwnerLoans
open TaxKernel TaxKernel.Global Lean

def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok Json.null => false | .ok _ => true | .error _ => false

structure Loan where
  toOwner : Bool
  principal : Int
  rateBp : Int
  months : Int
  repaidIn : Int
  writtenOff : Bool

def loanOf? (j : Json) : Option Loan :=
  let d := TaxKernel.K.«direction».str j
  if d != "toOwner" && d != "fromOwner" then none else
  some { toOwner := d == "toOwner", principal := pos (TaxKernel.K.«principal».int j), rateBp := pos (TaxKernel.K.«rateBp».int j),
         months := if TaxKernel.K.«monthsOutstanding».has j then max 0 (min 12 (TaxKernel.K.«monthsOutstanding».int j)) else 12,
         repaidIn := if TaxKernel.K.«repaidWithinMonths».has j then pos (TaxKernel.K.«repaidWithinMonths».int j) else -1,
         writtenOff := TaxKernel.K.«writtenOff».bool j }

def loansIn (j : Json) : List Loan := (TaxKernel.K.«ownerLoans».arr j).toList.filterMap loanOf?

/-- interest for the months outstanding at `r` bp a year -/
def forMonths (l : Loan) (r : Int) : Int := pos (l.principal * r * l.months / 120000)

/-- repaid (or, with `wo`, written off) within `n` months after the year end (`n` < 0: never counts) -/
def settledWithin (l : Loan) (n : Int) (wo : Bool := true) : Bool :=
  decide (0 ≤ n) && ((decide (0 ≤ l.repaidIn) && decide (l.repaidIn ≤ n)) || (wo && l.writtenOff))

/-- L057 (reviewer D5 2026-12-12): where an owner amount is booked; was a String path ("dividend", "interest", "wages",
"pension", "privateCompanyLoan", "adult:<key>"). `label` is the text the booking helper `addInc` writes. -/
inductive BookAs where
  | none | wages | pension | selfEmployment | dividend | interest | privateCompanyLoan
  | adultField (key : TaxKernel.InputKey)
  deriving Repr
instance : Inhabited BookAs := ⟨.none⟩
def BookAs.label : BookAs → String
  | .none => "" | .wages => "wages" | .pension => "pension" | .selfEmployment => "selfEmployment"
  | .dividend => "dividend" | .interest => "interest" | .privateCompanyLoan => "privateCompanyLoan"
  | .adultField k => "adult:" ++ k.name
def BookAs.isNone : BookAs → Bool
  | .none => true | _ => false

/-- The statute's rules for one year. Every rule is off by default. -/
structure P where
  /-- company: a tax on a loan to the owner, as a share (bp) of the principal -/
  chargeBp : Int := 0
  /-- no charge where the loan is repaid or written off within this many months after the year end (-1: none) -/
  chargeReliefMonths : Int := -1
  chargeTax : String := ""
  chargeStatute : String := ""
  /-- company: interest on a loan to the owner taken into profit at this rate less the rate charged (-1: none) -/
  coDeemedRateBp : Int := -1
  coDeemedStatute : String := ""
  /-- company: a loan from the owner at less than this rate gives the company a deduction for the difference -/
  coImputedRateBp : Int := -1
  coImputedStatute : String := ""
  /-- company: interest paid to the owner above this rate is not deductible (-1: no limit) -/
  coMaxRateBp : Int := -1
  coMaxStatute : String := ""
  /-- company: an employer's contribution (bp) on the owner's benefit `bikRateBp` (borne by the company) -/
  coBikContribBp : Int := 0
  coBikContribTax : String := ""
  coBikContribStatute : String := ""
  /-- owner: the principal of a loan to the owner is income of this kind ("dividend", "interest", "wages"; "": none) -/
  deemedAs : BookAs := .none
  /-- ... unless repaid within this many months after the year end (-1: no such relief) -/
  deemedReliefMonths : Int := -1
  /-- ... only the part of the loans to the owner (together) above this amount -/
  deemedThreshold : Int := 0
  deemedStatute : String := ""
  /-- adult keys set (when absent) on an adult to whom an `adult:<key>` income is added -/
  adultSet : List (String × Int) := []
  /-- owner: a benefit on a loan to the owner at less than this rate: the difference for the months outstanding -/
  bikRateBp : Int := -1
  /-- no benefit where the principal (all loans together) is at most this -/
  bikThreshold : Int := 0
  bikAs : BookAs := .wages
  bikStatute : String := ""
  /-- owner: a loan from the owner at less than this rate: the difference is the owner's income (`imputedAs`) -/
  imputedRateBp : Int := -1
  imputedAs : BookAs := .interest
  imputedThreshold : Int := 0
  imputedStatute : String := ""
  /-- owner: the principal written off is income of this kind ("": none) -/
  writeOffAs : BookAs := .none
  writeOffStatute : String := ""
  /-- owner: the heads the owner's charges move under (empty: all) -/
  ownHeads : List Oecd := []

/-! ## Company side -/

def coJ (g : CanonGlobal) : Json := g.raw.getObjValD TaxKernel.K.«company».name

/-- profit added (+) or deducted (-) by the rules, with the statutes that moved it -/
def coProfitAdj (p : P) (ls : List Loan) : Int × List String :=
  let dI := if p.coDeemedRateBp < 0 then 0 else
    isum ((ls.filter (·.toOwner)).map (fun l => forMonths l (pos (p.coDeemedRateBp - l.rateBp))))
  let tot := isum (ls.map (·.principal))
  let iI := if decide (p.coImputedRateBp < 0) || decide (tot ≤ p.imputedThreshold) then 0 else
    isum ((ls.filter (! ·.toOwner)).map (fun l => forMonths l (pos (p.coImputedRateBp - l.rateBp))))
  let mI := if p.coMaxRateBp < 0 then 0 else
    isum ((ls.filter (! ·.toOwner)).map (fun l => forMonths l (pos (l.rateBp - p.coMaxRateBp))))
  (dI - iI + mI,
   (if dI != 0 then [p.coDeemedStatute] else []) ++ (if iI != 0 then [p.coImputedStatute] else []) ++
   (if mI != 0 then [p.coMaxStatute] else []))

def bikOf (p : P) (ls : List Loan) : Int :=
  let tot := isum ((ls.filter (·.toOwner)).map (·.principal))
  if decide (p.bikRateBp < 0) || decide (tot ≤ p.bikThreshold) then 0 else
    isum ((ls.filter (·.toOwner)).map (fun l => forMonths l (pos (p.bikRateBp - l.rateBp))))

def chargesOf (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge := (m.computeGlobal args g).charges

def sumOf (cs : List Charge) (o : Oecd) (b : Bearer) (l : Level) : Int :=
  isum ((cs.filter (fun c => c.oecd == o && c.bearer == b && c.level == l)).map (·.due))

/-- The charges on `g'` less those on `g`, heading by heading (only `hs` when not empty). -/
def delta (m : GlobalModel) (args : List String) (g g' : CanonGlobal) (hs : List Oecd) (name statute : String)
    (base : Int) : List Charge :=
  let sel := fun (c : Charge) => hs.isEmpty || hs.contains c.oecd
  let a := (chargesOf m args g').filter sel
  let b := (chargesOf m args g).filter sel
  let keys := ((a ++ b).map (fun c => (c.oecd, c.bearer, c.level))).eraseDups
  keys.filterMap fun (o, br, lv) =>
    let d := sumOf a o br lv - sumOf b o br lv
    if d == 0 then none else some (flatCharge o name d (level := lv) (bearer := br) (statute := statute) (base := base))

def companyCharges (m : GlobalModel) (p : P) (args : List String) (g : CanonGlobal) : List Charge :=
  let co := coJ g
  let ls := loansIn co
  let (adj, sts) := coProfitAdj p ls
  let dC := if adj == 0 then [] else
    match parseGlobal (g.raw.setObjVal! TaxKernel.K.«company».name (co.setObjVal! TaxKernel.K.«profit».name (toJson (TaxKernel.K.«profit».int co + adj)))) with
    | .ok g' => delta m args g g' [] "Loans between the owner and the company: profit" (String.intercalate "; " sts) adj
    | .error _ => []
  let base := isum ((ls.filter (fun l => l.toOwner && !(settledWithin l p.chargeReliefMonths))).map (·.principal))
  let sC := if p.chargeBp == 0 || base == 0 then [] else
    [flatCharge .cit p.chargeTax (base * p.chargeBp / 10000) (statute := p.chargeStatute) (base := base)]
  let bik := bikOf p ls
  let kC := if p.coBikContribBp == 0 || bik == 0 then [] else
    [flatCharge .sscEmployer p.coBikContribTax (bik * p.coBikContribBp / 10000) (statute := p.coBikContribStatute)
      (base := bik)]
  dC ++ sC ++ kC

/-! ## Owner side -/

def withRaw (g : CanonGlobal) (r : Json) : CanonGlobal :=
  match parseGlobal r with | .ok g' => g' | .error _ => g

/-- add `x` of income of kind `k` to adult `i`: wages, pension, selfEmployment and `adult:<key>` on the adult (with
the defaults `dflt` where absent), other kinds as an `incomes` record -/
def addInc (dflt : List (String × Int)) (r : Json) (i : Nat) (k : String) (x : Int) : Json :=
  if x == 0 || k == "" then r else
  let isAd := k.startsWith "adult:"
  if k == "wages" || k == "pension" || k == "selfEmployment" || isAd then
    let f := if isAd then (k.drop 6).toString else k
    let h := r.getObjValD TaxKernel.K.«household».name
    let ads := (TaxKernel.K.«adults».arr h).toList
    let setD := fun (a : Json) => if isAd then dflt.foldl (fun a (dk, dv) => if has a dk then a else a.setObjVal! dk (toJson dv)) a else a
    let ads' := ads.zipIdx.map (fun (a, n) => if n == i then setD (a.setObjVal! f (toJson (intField a f + x))) else a)
    r.setObjVal! TaxKernel.K.«household».name (h.setObjVal! TaxKernel.K.«adults».name (Json.arr ads'.toArray))
  else
    let rec0 := Json.mkObj ([("kind", toJson k), ("amount", toJson x), ("person", toJson i)] ++
      (if k == "dividend" then [("payerResident", toJson true), ("payer", toJson "company")] else []) ++
      (if k == "interest" then [("payerResident", toJson true), ("payer", toJson "company")] else []))
    r.setObjVal! TaxKernel.K.«incomes».name (Json.arr ((TaxKernel.K.«incomes».arr r).push rec0))

/-- the owner's added incomes (adult, kind, amount) and the statutes -/
def ownerAdds (p : P) (g : CanonGlobal) : List (Nat × String × Int) × List String :=
  let ads := (TaxKernel.K.«adults».arr (g.raw.getObjValD TaxKernel.K.«household».name)).toList
  ads.zipIdx.foldl (fun (acc : List (Nat × String × Int) × List String) (a, i) =>
    let ls := loansIn a
    if ls.isEmpty then acc else
    let dm := if p.deemedAs.isNone then 0 else pos (
      isum ((ls.filter (fun l => l.toOwner && !l.writtenOff && !(settledWithin l p.deemedReliefMonths false))).map (·.principal))
      - p.deemedThreshold)
    let bk := bikOf p ls
    let tot := isum ((ls.filter (! ·.toOwner)).map (·.principal))
    let im := if decide (p.imputedRateBp < 0) || decide (tot ≤ p.imputedThreshold) then 0 else
      isum ((ls.filter (! ·.toOwner)).map (fun l => forMonths l (pos (p.imputedRateBp - l.rateBp))))
    let wo := if p.writeOffAs.isNone then 0 else isum ((ls.filter (fun l => l.toOwner && l.writtenOff)).map (·.principal))
    let adds := [(i, p.deemedAs.label, dm), (i, p.bikAs.label, bk), (i, p.imputedAs.label, im), (i, p.writeOffAs.label, wo)].filter (fun (_, k, x) => k != "" && x != 0)
    let sts := (if dm != 0 then [p.deemedStatute] else []) ++ (if bk != 0 then [p.bikStatute] else []) ++
      (if im != 0 then [p.imputedStatute] else []) ++ (if wo != 0 then [p.writeOffStatute] else [])
    (acc.1 ++ adds, acc.2 ++ sts)) ([], [])

def ownerCharges (m : GlobalModel) (p : P) (args : List String) (g : CanonGlobal) : List Charge :=
  let (adds, sts) := ownerAdds p g
  if adds.isEmpty then [] else
  let r := adds.foldl (fun r (i, k, x) => addInc p.adultSet r i k x) g.raw
  delta m args g (withRaw g r) p.ownHeads "Loans between the owner and the company: owner"
    (String.intercalate "; " sts.eraseDups) (isum (adds.map (·.2.2)))

/-! ## The family -/

def present (g : CanonGlobal) : Bool :=
  if g.entity == .company then !(loansIn (coJ g)).isEmpty
  else (TaxKernel.K.«adults».arr (g.raw.getObjValD TaxKernel.K.«household».name)).toList.any (fun a => !(loansIn a).isEmpty)

def familyName : String := "loans between the owner and the company (ownerLoans)"

def family (m : GlobalModel) (p : P) : Family :=
  { name := familyName, covers := [],
    run := fun args g _ => if !present g then [] else
      if g.entity == .company then companyCharges m p args g else ownerCharges m p args g }

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- A line without `ownerLoans`: the family books nothing. -/
theorem family_none (m : GlobalModel) (p : P) (args : List String) (g : CanonGlobal) (prev : List Charge)
    (h : present g = false) : (family m p).run args g prev = [] := by
  simp [family, h]

def wrap (p : P) (m : GlobalModel) : GlobalModel := { m with families := m.families ++ [family m p] }

def wrapDated (p25 p26 : P) (d : DatedModel) : DatedModel :=
  { base := wrap p25 d.base,
    years := d.years.map (fun m => if (m.year) ≥ 2026 then wrap p26 m else wrap p25 m) }

/-! ## United Kingdom (statutes checked 30 Nov 2026 against legislation.gov.uk, point in time 6 April 2025)
* CTA 2010 s. 455 (2): "There is due from the company, as if it were an amount of corporation tax chargeable on the
  company for the accounting period in which the loan or advance is made, an amount equal to such percentage of the
  amount of the loan or advance as corresponds to the dividend upper rate specified in section 8(2) of ITA 2007 for the
  tax year in which the loan or advance is made"; s. 455 (3): due on the day following the end of nine months from the
  end of the accounting period; s. 458 (2): relief "if (a) the loan or advance or part of it is repaid to the company,
  or (b) the whole or part of the debt ... is released or written off" (before the due date: nothing is payable).
* ITTOIA 2005 s. 415 (1): "Income tax is charged if (a) a company is or was chargeable to tax under section 455 of
  CTA 2010 ... and (b) the company releases or writes off the whole or part of the debt"; the amount is dividend
  income (ITA 2007 s. 19).
* ITEPA 2003 s. 175 (1): "The cash equivalent of the benefit of the loan is to be treated as earnings from the
  employee's employment for the tax year"; s. 180 (1)-(2): not where the amount outstanding does not exceed £10,000 at
  all times in the year; s. 182: interest at the official rate on the average amount outstanding, times the whole months
  outstanding over 12, less the interest paid; the official rate (s. 181, set under FA 1989 s. 178; HMRC table of actual
  official rates) is 3.75 % from 6 April 2025 and from 6 April 2026. Income tax only (no Class 1 on a benefit);
  SSCBA 1992 s. 10 (1), (4), (5): Class 1A on the cash equivalent at the secondary percentage of s. 9 (2), 15 %,
  borne by the company.
* A loan from the owner to the company: no UK rule beyond the interest itself (taxed as the owner's savings income). -/

/-- 2025-26 -/
def params : P :=
  { chargeBp := 3375, chargeReliefMonths := 9, chargeTax := "Tax on loans to participators",
    chargeStatute := "CTA 2010 s. 455 (2) (dividend upper rate of ITA 2007 s. 8 (2), 33.75 % for 2025-26), s. 455 (3) (due nine months and one day after the end of the accounting period), s. 458 (relief where the loan is repaid, released or written off)",
    writeOffAs := .dividend,
    writeOffStatute := "ITTOIA 2005 s. 415 (1) (release or write-off of a loan within CTA 2010 s. 455: income tax charged on the amount as dividend income, ITA 2007 s. 19)",
    bikRateBp := 375, bikThreshold := 10000, bikAs := .wages,
    bikStatute := "ITEPA 2003 s. 175 (1), s. 180 (1)-(2) (threshold £10,000), s. 182 (official rate 3.75 % for 2025-26, s. 181, on the amount outstanding for the whole months outstanding, less the interest paid)",
    coBikContribBp := 1500, coBikContribTax := "Class 1A National Insurance contributions (cheap loan)",
    coBikContribStatute := "SSCBA 1992 s. 10 (1), (4), (5) with s. 9 (2) (Class 1A at the secondary percentage, 15 %, on the cash equivalent of ITEPA 2003 s. 175)",
    ownHeads := [.pit] }

/-- 2026-27 (the dividend upper rate of ITA 2007 s. 8 (2) as the model's 2026 key reads it: 35.75 %) -/
def params26 : P :=
  { chargeBp := 3575, chargeReliefMonths := 9, chargeTax := "Tax on loans to participators",
    chargeStatute := "CTA 2010 s. 455 (2) (dividend upper rate of ITA 2007 s. 8 (2) as amended by FA 2026, 35.75 % for 2026-27), s. 455 (3), s. 458",
    writeOffAs := .dividend,
    writeOffStatute := "ITTOIA 2005 s. 415 (1) (release or write-off of a loan within CTA 2010 s. 455: income tax charged on the amount as dividend income, ITA 2007 s. 19)",
    bikRateBp := 375, bikThreshold := 10000, bikAs := .wages,
    bikStatute := "ITEPA 2003 s. 175 (1), s. 180 (1)-(2) (threshold £10,000), s. 182 (official rate 3.75 % from 6 April 2026, s. 181)",
    coBikContribBp := 1500, coBikContribTax := "Class 1A National Insurance contributions (cheap loan)",
    coBikContribStatute := "SSCBA 1992 s. 10 (1), (4), (5) with s. 9 (2) (Class 1A at the secondary percentage, 15 %)",
    ownHeads := [.pit] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (loansIn (Json.mkObj [("ownerLoans", Json.arr #[Json.mkObj [("direction", toJson "toOwner"), ("principal", toJson (50000 : Int))]])])).length == 1
#guard settledWithin (Loan.mk true 1 0 12 9 false) 9 == true
#guard settledWithin (Loan.mk true 1 0 12 10 false) 9 == false
#guard bikOf params [Loan.mk true 50000 0 12 (-1) false] == 1875
#guard bikOf params [Loan.mk true 10000 0 12 (-1) false] == 0

end UkGlobal.OwnerLoans



-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: schema and calendar, a loan without monthsOutstanding runs the whole tax year, 12 months; a year has at most 12 months)
#guard (UkGlobal.OwnerLoans.loanOf? (Lean.Json.mkObj [("direction", Lean.Json.str "toOwner"), ("principal", Lean.toJson (1000 : Int)), ("rateBp", Lean.toJson (500 : Int))])).map (·.months) == some 12
#guard (UkGlobal.OwnerLoans.loanOf? (Lean.Json.mkObj [("direction", Lean.Json.str "toOwner"), ("principal", Lean.toJson (1000 : Int)), ("rateBp", Lean.toJson (500 : Int)), ("monthsOutstanding", Lean.toJson (15 : Int))])).map (·.months) == some 12
#guard (UkGlobal.OwnerLoans.loanOf? (Lean.Json.mkObj [("direction", Lean.Json.str "toOwner"), ("principal", Lean.toJson (1000 : Int)), ("rateBp", Lean.toJson (500 : Int)), ("monthsOutstanding", Lean.toJson (7 : Int))])).map (·.months) == some 7
-- provenance: property (independent expected value: simple interest, 1,200,000 at 5 % a year (500 bp) for 6 of 12 months = 30,000)
example : UkGlobal.OwnerLoans.forMonths ({ toOwner := true, principal := 1200000, rateBp := 500, months := 6, repaidIn := default, writtenOff := false } : UkGlobal.OwnerLoans.Loan) 500 = 30000 := by decide
-- provenance: property (independent expected value: a full year (12 months) at 10 % (1,000 bp) of 50,000 = 5,000)
example : UkGlobal.OwnerLoans.forMonths ({ toOwner := true, principal := 50000, rateBp := 1000, months := 12, repaidIn := default, writtenOff := false } : UkGlobal.OwnerLoans.Loan) 1000 = 5000 := by decide
-- B1 helper tests: end
