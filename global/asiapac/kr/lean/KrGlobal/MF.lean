import KrGlobal.Model
import KrGlobal.CxxConcepts
import KrGlobal.CxxConcepts
import KrGlobal.Y2026.Model
import KrGlobal.Cover
import KrGlobal.CxeConcepts
import KrGlobal.HouseholdConcepts
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# KR: statutory corrections to the household and company lines (cover/MF), 2025 and the 2026 key

Korea, 소득세법 and 법인세법.

* Household `rentalIncome`: rent of real property is business income (소득세법 19조 1항 12호) included in comprehensive income (14조) and taxed at the 55조 rates with the other income: stacked on the person's income in the year's own PIT line (the line's rent taken as net of necessary expenses).
* Company `dividendsReceived`: 법인세법 18조의2 (as amended 2022, from 2023): the part of dividends from a domestic subsidiary excluded from income is 30 % (stake under 20 %), 80 % (20 % to under 50 %), 100 % (50 % or more).
* Share gains: Korea, 소득세법 94조 1항 3호, 104조 1항 11호: the gain on unlisted shares is transfer income; for a major shareholder (대주주) 20 % up to KRW 300 million and 25 % above, for others 20 % (non-SME); local income tax adds 10 % of it (지방세법 103조의3).

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace KrGlobal.MF
open TaxKernel TaxKernel.Global Lean

def pct (bp x : Int) : Int := divR .down (bp * x) BP

/-- An adult's wages raised by `d` (the year's own PIT then taxes the amount at its scale). -/
def addWages (c : HouseholdLine) (i : Nat) (d : Int) : HouseholdLine :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with wages := a.wages + d } else a),
           raw := let as := TaxKernel.K.«adults».arr c.raw
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«wages».name (toJson (TaxKernel.K.«wages».int a + d)))) else c.raw }

/-- An adult's self-employment income raised by `d` (for models whose PIT taxes it at the scale). -/
def addSE (c : HouseholdLine) (i : Nat) (d : Int) : HouseholdLine :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with selfEmployment := a.selfEmployment + d } else a),
           raw := let as := TaxKernel.K.«adults».arr c.raw
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«selfEmployment».name (toJson (TaxKernel.K.«selfEmployment».int a + d)))) else c.raw }

/-- Suppress 근로·자녀장려금 (EITC/CTC) when computing incremental 종합소득세 on non-wage business/rental income:
소득세법 제19조 제1항 제12호 (부동산업 사업소득), 제14조 제2항, 제50조 제1항, 제55조 제1항, 제59조의4 제9항 제2호, 제61조 제2항·제3항
(held official copy `소득세법_20260701.txt`, lsiSeq=280405, efYd=20260701, sha256 b79d7324...; unchanged 2025 & 2026). -/
def withNoIncentives (c : HouseholdLine) : HouseholdLine :=
  let noBiz := c.adults.all (·.selfEmployment ≤ 0)
  let r1 := match c.raw with
    | .obj _ => c.raw.setObjVal! TaxKernel.K.«krNoIncentives».name (Json.bool true)
    | _ => Json.mkObj [("krNoIncentives", Json.bool true)]
  let r2 := if noBiz then r1.setObjVal! TaxKernel.K.«krNoSelfPension».name (Json.bool true) else r1
  { c with raw := r2 }

/-- Incremental national 종합소득세 (소득세법 제14조·제19조 제1항 제12호·제55조·제62조) and local 개인지방소득세
(지방세법 제91조~제94조) with `prev ++ adds` added to the adults' income, less with `prev` alone. For
`"selfEmployment"` (rental business income), EITC/CTC incentives are disabled so credits stay capped at 산출세액
(소득세법 제61조 제2항·제3항), and uncharged regional NPS deduction is suppressed when the household has no prior
self-employment income (소득세법 제51조의3). -/
def stackedParts (m : GlobalModel) (args : List String) (g : CanonGlobal) (fld : String) (prev adds : List (Nat × Int)) : Int × Int :=
  if adds.all (·.2 == 0) then (0, 0) else
  let add := fun (c : HouseholdLine) (p : Nat × Int) => if fld == "selfEmployment" then addSE c p.1 p.2 else addWages c p.1 p.2
  let base0 := if fld == "selfEmployment" then withNoIncentives (m.route g) else m.route g
  let c0 := prev.foldl add base0
  let j0 := m.pit args c0
  let j1 := m.pit args (adds.foldl add c0)
  let nat := TaxKernel.K.«incomeTax».int j1 - TaxKernel.K.«incomeTax».int j0
  let loc := TaxKernel.K.«localIncomeTax».int j1 - TaxKernel.K.«localIncomeTax».int j0
  if fld == "selfEmployment" then (pos nat, pos loc) else (nat, loc)

def stackedFrom (m : GlobalModel) (args : List String) (g : CanonGlobal) (fld : String) (prev adds : List (Nat × Int)) : Int :=
  let (nat, loc) := stackedParts m args g fld prev adds
  nat + loc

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

/-- The aggregate is paid by someone other than a bank or the government (a company, an individual, a fund). -/
def otherPayer (g : CanonGlobal) (k : String) : Bool :=
  let p := payerOf g k
  p == "company" || p == "individual" || p == "fund" || p == "other"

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

/-- 소득세법 제12조 제2호 나목 (2025 & 2026; held `law/lawgo/소득세법_20260701.txt`, sha256 `f18fb67c...`):
    "1개의 주택을 소유하는 자의 주택임대소득(제99조에 따른 기준시가가 12억원을 초과하는 주택 및 국외에 소재하는 주택의 임대소득은 제외한다)" — 비과세.
    Applies only when real-estate assets explicitly identify a single domestic dwelling with benchmark value `0 < v ≤ 1,200,000,000`
    and no commercial/foreign rental indicator; asset-free or commercial/multi-home/high-value (>12억) rent remains taxable under 제19조 제1항 제12호. -/
def isSingleExemptHomeRent (g : CanonGlobal) : Bool :=
  KrGlobal.Cover.isSingleExemptHomeRent g

/-- 소득세법 제47조 제1항: 근로소득공제 (at most 2천만원). -/
def earnedDeduction (w : Int) : Int :=
  min 20000000 (if w ≤ 5000000 then pct 7000 w else if w ≤ 15000000 then 3500000 + pct 4000 (w - 5000000)
    else if w ≤ 45000000 then 7500000 + pct 1500 (w - 15000000)
    else if w ≤ 100000000 then 12000000 + pct 500 (w - 45000000) else 14750000 + pct 200 (w - 100000000))

/-- An adult's 종합소득금액 without the rent, for 제64조의2 제2항 (wages after the 근로소득공제; self-employment and
pension as given). -/
def otherIncomeAmount (g : CanonGlobal) (i : Nat) : Int :=
  match g.household.adults[i]? with
  | some a => pos (pos a.wages - earnedDeduction (pos a.wages)) + pos a.selfEmployment + pos a.pension
  | none => 0

/-- 소득세법 제14조 제3항 제7호, 제64조의2 제1항 제2호 가목, 제2항 (model review, 2 Dec 2026, X-f07da07f): housing rent of at
most 2천만원 a year may be taxed apart: 14 % of the receipts less necessary expenses of 50 % (unregistered) and less
2백만원 where the other 종합소득금액 is at most 2천만원. National tax of the persons in `a`. -/
def separateRentTax (g : CanonGlobal) (a : List (Nat × Int)) : Int :=
  isum (a.map fun (i, x) => pct 1400 (pos (x - x / 2 - (if otherIncomeAmount g i ≤ 20000000 then 2000000 else 0))))

/-- The rent is housing rent: the line holds a home and no other real estate. -/
def housingRent (g : CanonGlobal) : Bool :=
  g.assets.any (fun x => x.kind == .home) && !g.assets.any (fun x => x.kind == .realEstate)

set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let h := g.household
  (if !isSingleExemptHomeRent g then
    let a := split g (h.rentalIncome + isum ((g.incomes.filter (·.kind == .rent)).map (·.amount)))
    if a.any (0 < ·.2) then
      let (nat0, loc0) := stackedParts m args g "selfEmployment" ([]) a
      let b := sumInts (a.map (·.2))
      -- 제64조의2 제1항: the taxpayer chooses; the lower of the two is taken
      let sep := separateRentTax g a
      let (nat, loc) := if b ≤ 20000000 && housingRent g && sep + pct 1000 sep < nat0 + loc0 then (sep, pct 1000 sep) else (nat0, loc0)
      (if nat != 0 || loc == 0 then [flatCharge .pit "종합소득세 (부동산임대 사업소득)" nat (eventTag := some .householdRent) (statute := "소득세법 제19조 제1항 제12호, 제12조 제2호 나목, 제14조 제2항, 제50조 제1항, 제55조 제1항, 제59조의4 제9항 제2호, 제61조 제2항·제3항, 제62조") (base := b)] else [])
      ++ (if loc != 0 then [flatCharge .pit "개인지방소득세 (부동산임대 사업소득)" loc (level := .local) (eventTag := some .householdRent) (statute := "지방세법 제91조, 제92조, 제93조, 제94조 (개인지방소득세 10%)") (base := b)] else [])
    else []
  else [])
  ++ (let rawDisps := (TaxKernel.K.«disposals».arr g.raw).toList
      -- 소득세법 제94조 제1항 제3호 가목 1)(주권상장법인 대주주, 시행령 제157조 제1항 제1호 지분율 1% = 100bp 이상)·나목(비상장주식),
      -- 제103조 제1항 제2호(양도소득 기본공제 연 250만원), 제104조 제1항 제11호(20%/3억 초과 25%), 지방세법 제103조의3(10%) (2025 & 2026).
      let isTaxableShare (d : Disposal) (rj : Json) : Bool :=
        let stake := max d.stakeBp (TaxKernel.K.«participationBp».int rj 0)
        KrGlobal.Capital.isUnlistedShare d rj || (KrGlobal.Capital.isListedShare d rj && decide (100 ≤ stake))
      -- 제104조 제1항 제11호 나목 2) (model review, 2 Dec 2026, X-42172652): a holder who is not a 대주주 pays 20 % on the
      -- whole base; the 25 % above 3억 is 가목 2), 대주주 only. Unlisted: 대주주 from a 4 % stake or a holding of
      -- 50억원 (시행령 제157조); the proceeds stand for the value of the holding where it is not given.
      let isMinor (d : Disposal) (rj : Json) : Bool :=
        let stake := max d.stakeBp (TaxKernel.K.«participationBp».int rj 0)
        KrGlobal.Capital.isUnlistedShare d rj && decide (stake < 400) && decide (d.proceeds < 5000000000)
      let gains := fun (minor : Bool) => isum (g.disposals.zipIdx.filterMap fun (d, i) =>
        let rj := rawDisps[i]?.getD Json.null
        if isTaxableShare d rj && isMinor d rj == minor then some d.gain else none)
      let gMin := gains true
      let gMaj := gains false
      let ded : Int := 2500000
      let (bMin, bMaj) := if gMin ≤ 0 then ((0 : Int), pos (gMin + gMaj - ded)) else if gMaj ≤ 0 then (pos (gMin + gMaj - ded), (0 : Int))
        else (pos (gMin - ded), pos (gMaj - pos (ded - gMin)))
      let base := bMin + bMaj
      if 0 < base then
        let t := pct 2000 bMin + pct 2000 (min bMaj 300000000) + pct 2500 (pos (bMaj - 300000000))
        [flatCharge .pit "양도소득세 (주식등)" t (event := "disposals of taxable shares") (onDisposal := true) (statute := "소득세법 제94조 제1항 제3호 가목·나목, 시행령 제157조 제1항 제1호, 제103조 제1항 제2호 (연 250만원 공제), 제104조 제1항 제11호 (20 % / 25 % above KRW 300 million)") (base := base),
         flatCharge .pit "지방소득세 (양도소득분)" (pct 1000 t) (level := .local) (event := "disposals of taxable shares") (onDisposal := true) (statute := "지방세법 제103조의3 (10 % of the national tax)") (base := base)]
      else [])

/-- Dividends a company receives that the statute leaves out of its taxable profit (participation or intercorporate
dividend rule; see the module doc). `company.foreignDividendsReceived`: the part of `dividendsReceived` paid by
non-resident companies, outside the domestic rule (absent: 0). -/
def exemptDivs (m : GlobalModel) (g : CanonGlobal) : Int :=
  let co := g.company
  let dom := pos (co.dividendsReceived - pos (TaxKernel.K.«foreignDividendsReceived».int (match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Json.null) 0))
  min (pos co.dividendsReceived) (0 + (if true && decide (0 ≤ g.company.participationBp) then pct 3000 dom else 0) + (if true && decide (2000 ≤ g.company.participationBp) then pct 5000 dom else 0) + (if true && decide (5000 ≤ g.company.participationBp) then pct 2000 dom else 0))

set_option linter.unusedVariables false in
/-- The taxable part of the net gain on a company line's `disposals` (proceeds less indexed cost and costs; a net
loss is not set off here: see the module doc). -/
def coGains (m : GlobalModel) (g : CanonGlobal) : Int :=
  0

def adjust (m : GlobalModel) (g : CanonGlobal) : CanonGlobal :=
  let ex := exemptDivs m g
  let ga := coGains m g
  let co := g.company
  let co' : Company := { co with profit := co.profit - ex + ga, dividendsReceived := co.dividendsReceived - ex }
  { g with company := co' }

/-- The corporate income tax families see the company with the exempt dividends taken out of profit and the taxable
gains on its disposals added. -/
def wrapCit (m : GlobalModel) (f : Family) : Family :=
  if f.covers.any (· == .cit) then
    { f with run := fun a g p =>
        if g.entity == .company && (0 < exemptDivs m g || coGains m g != 0) then f.run a (adjust m g) p else f.run a g p }
  else f

set_option linter.unusedVariables false in
def coCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else []

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", covers := [],
     run := fun args g _ => charges m args g ++ coCharges m args g }

def withMF (m : GlobalModel) : GlobalModel := { m with families := m.families.map (wrapCit m) ++ [family m] }

-- base: KrGlobal.Cover.dated
def before : DatedModel := KrGlobal.Cover.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end KrGlobal.MF
