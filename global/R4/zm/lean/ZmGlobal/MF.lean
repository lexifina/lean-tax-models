import ZmGlobal.Model
import ZmGlobal.Y2026.Model
import ZmGlobal.Cover
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# ZM: statutory corrections to the household and company lines (cover/MF), 2025 and the 2026 key

Zambia, Income Tax Act Cap. 323 (held `owners/ZM/law/zm_ita_cap323.pdf`, sha256 `ee9fc06fdd8bf7f88c345fbb26cb6cf7439731ae65114fe8af18d71aa0d950c2`; amending Acts 2017-2025 checked).

* Household `dividends`: withholding of 15 %, final for resident individuals (s. 81, Charging Schedule): the model's own `incomes` family, run on the aggregate.
* Household `interest`: interest on individual savings/deposit accounts with licensed financial service providers is exempt (0 %, Charging Schedule para 7 (i), Act 43/2021 s. 13 (g) (i)); other non-government interest (company, individual, fund, other) bears 15 % final WHT (s. 82A (1) (b), Charging Schedule para 7 (ii), Act 43/2021 s. 13 (g) (i)); Treasury Bills and Government bonds (`payer == "government"`) bear 15 % prior to 19 Aug 2025 (para 7 (ii)) and 20 % from 19 Aug 2025 and in 2026 (Charging Schedule para 7 (xi), Act No. 10 of 2025 s. 4 (a) (ii), unchanged by Act No. 17 of 2025; undated 2025 lines split pro-rata 230/365 at 15 % + 135/365 at 20 %).
* Company domestic intercompany dividends (`dividendsReceived` less `foreignDividendsReceived`, 2025 and 2026): excluded from CIT assessment under ITA Cap. 323 s. 63 (1) proviso (i) (`shall not include in any such assessment ... dividends from which tax in respect of that charge year has been deducted under section eighty-one`) and s. 81 (1) (15 % final WHT at source); foreign-source dividends remain chargeable under s. 14 (1) (b).
* Company capital gains on disposal of shares (`shareGain`, 2025 and 2026): outside Corporate Income Tax under ITA Cap. 323 ss. 14 (1), 17 (income tax charges income; no CGT; Zambian-situs share transfers governed separately by Property Transfer Tax Act Cap. 340 s. 4 (2) (e)).

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace ZmGlobal.MF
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

/-- JSON object for `incomePayers.<k>` (or `Json.null` when omitted). -/
def payerObjOf (g : CanonGlobal) (k : String) : Json :=
  match g.raw.getObjVal? TaxKernel.K.«incomePayers».name with
  | .ok o => (match o.getObjVal? k with | .ok f => f | _ => Json.null)
  | _ => Json.null

/-- ITA Cap. 323 s. 2 (1) (`"savings group" includes village banking and a co-operative society`) & Charging Schedule
para 7 item (x) (Income Tax (Amendment) Act No. 24 of 2022 ss. 2, 13 (f) (ii), held `R4/fetch/zm9/zm_act_10830.pdf`,
sha256 `e86eebd91b5ae7cc4987f897afb5106402cae55ad65f750c74b93f61cf6540f8`, pp. 533, 539; unchanged 2025 & 2026):
`"(x) tax required to be deducted from a payment of interest under section 82A arising from interest earnings by an
individual with a savings group shall be deducted at the rate of zero percent per annum;"`. -/
def isSavingsGroupInterest (p : String) (rj : Json) : Bool :=
  ["savingsGroup", "savings_group", "villageBanking", "village_banking", "cooperative", "co-operative", "cooperativeSociety"].contains p
    || TaxKernel.K.«savingsGroup».bool rj false

/-- ITA Cap. 323 Charging Schedule para 7 item (xi) [to 18 Aug 2025] / renumbered item (xii) [from 19 Aug 2025 & 2026
per Act No. 10 of 2025 s. 4 (a) (iii)], inserted by Income Tax (Amendment) Act No. 24 of 2022 s. 13 (f) (iii)
(held `R4/fetch/zm9/zm_act_10830.pdf`, sha256 `e86eebd91b5ae7cc4987f897afb5106402cae55ad65f750c74b93f61cf6540f8`,
p. 540; unchanged 2026 per Act 17/2025):
`"(xi) tax required to be deducted from a payment of interest under section 82A arising from green bonds listed on a
securities exchange in the Republic with maturity of at least three years shall be at the rate of zero percent per annum;"`.
All three statutory conditions (green bond, listed on a Zambian securities exchange, maturity >= 3 years) are required. -/
def isListedGreenBond3Yr (rj : Json) : Bool :=
  let inst := TaxKernel.K.«instrument».str rj ""
  let isGb := TaxKernel.K.«greenBond».bool rj false || inst == "greenBond" || inst == "green_bond"
  let isListed := TaxKernel.K.«listedOnZambianExchange».bool rj false || TaxKernel.K.«listed».bool rj false
  let mat := TaxKernel.K.«maturityYears».int rj 0
  isGb && isListed && 3 ≤ mat

/-- ITA Cap. 323 Charging Schedule para 7 item (xii) [to 18 Aug 2025] / renumbered item (xiii) [from 19 Aug 2025 & 2026
per Act No. 10 of 2025 s. 4 (a) (iii)], inserted by Income Tax (Amendment) Act No. 24 of 2022 s. 13 (f) (iii)
(held `R4/fetch/zm9/zm_act_10830.pdf`, sha256 `e86eebd91b5ae7cc4987f897afb5106402cae55ad65f750c74b93f61cf6540f8`,
p. 540; unchanged 2026 per Act 17/2025):
`"(xii) tax required to be deducted from the payment of interest to individual life insurance policy holders shall be
at the rate of zero percent."`. -/
def isLifeInsuranceInterest (p : String) (rj : Json) : Bool :=
  ["lifeInsurance", "life_insurance", "lifeInsurer"].contains p
    || TaxKernel.K.«lifeInsurancePolicy».bool rj false
    || TaxKernel.K.«instrument».str rj "" == "lifeInsurance"

/-- Domestic interest WHT charge for a given tax year, payer, date, amount, residency (`res = true` resident, `false` non-resident)
and optional record metadata `rj`:
ITA Cap. 323 s. 82A (1) (b) & Charging Schedule para 7 (i) [0 % BFSA individual bank accounts, Act 43/2021 s. 13 (g) (i)],
para 7 (ii) [15 % resident non-bank/other], para 7 (ix) [20 % non-resident interest, Act 15/2019 s. 11, Act 43/2021 s. 13 (g) (iii),
Act 10/2025 s. 4 (a) (i)], para 7 (x) [0 % individual savings groups, Act 24/2022 s. 13 (f) (ii)],
para 7 (xi) [20 % Treasury Bills & Government bonds from 19 Aug 2025 & 2026, Act 10/2025 s. 4 (a) (ii)],
para 7 (xi)/(xii) [0 % listed Zambian green bonds maturity >= 3 yrs, Act 24/2022 s. 13 (f) (iii) & Act 10/2025 s. 4 (a) (iii)],
and para 7 (xii)/(xiii) [0 % individual life insurance policy holders, Act 24/2022 s. 13 (f) (iii) & Act 10/2025 s. 4 (a) (iii)]. -/
def interestWhtCharge (yr p dt : String) (x : Int) (event : String) (res : Bool := true) (rj : Json := Json.null) : List Charge :=
  if x ≤ 0 then []
  else if isSavingsGroupInterest p rj then []
  else if isListedGreenBond3Yr rj then []
  else if isLifeInsuranceInterest p rj then []
  else if p == "company" || p == "individual" || p == "fund" || p == "other" then
    if res then
      [charge .pit "Withholding tax on interest received by resident individuals (15 %, final)" x id (fun y => pct 1500 y)
        (event := event)
        (statute := "Income Tax Act Cap. 323 s. 82A (1) (b), Charging Schedule para 7 (ii) (Act 43/2021 s. 13 (g) (i)): 15 %, final; individual bank savings/deposit accounts exempt under para 7 (i)")]
    else
      [charge .pit "Withholding tax on interest received by non-resident individuals (20 %, final)" x id (fun y => pct 2000 y)
        (event := event)
        (statute := "Income Tax Act Cap. 323 s. 82A (1) (b), Charging Schedule para 7 (ix) (Act 15/2019 s. 11, Act 43/2021 s. 13 (g) (iii), Act 10/2025 s. 4 (a) (i); unchanged 2026 per Act 17/2025): 20 % final WHT on interest paid to a non-resident")]
  else if p == "government" then
    if yr == "2026" then
      [charge .pit "Withholding tax on Treasury Bills and Government bonds interest (20 %, final)" x id (fun y => pct 2000 y)
        (event := event)
        (statute := "Income Tax Act Cap. 323 s. 82A (1) (b), Charging Schedule para 7 (xi) (Act 10/2025 s. 4 (a) (ii), unchanged 2026 per Act 17/2025): 20 % on Treasury Bills and Government bonds")]
    else if dt != "" && dt < "2025-08-19" then
      [charge .pit "Withholding tax on Treasury Bills and Government bonds interest (15 %, to 18 Aug 2025)" x id (fun y => pct 1500 y)
        (event := event)
        (statute := "Income Tax Act Cap. 323 s. 82A (1) (b), Charging Schedule para 7 (ii) (Act 43/2021 s. 13 (g) (i)): 15 % prior to 19 Aug 2025")]
    else if dt != "" then
      [charge .pit "Withholding tax on Treasury Bills and Government bonds interest (20 %, from 19 Aug 2025)" x id (fun y => pct 2000 y)
        (event := event)
        (statute := "Income Tax Act Cap. 323 s. 82A (1) (b), Charging Schedule para 7 (xi) (Act 10/2025 s. 4 (a) (ii), from 19 Aug 2025): 20 % on Treasury Bills and Government bonds")]
    else
      [charge .pit "Withholding tax on Treasury Bills and Government bonds interest (2025 pro-rata 15 % / 20 %)" x id
        (fun y => divR .down (230 * 1500 * y + 135 * 2000 * y) (365 * 10000))
        (event := event)
        (statute := "Income Tax Act Cap. 323 s. 82A (1) (b), Charging Schedule para 7 (ii) (15 %, 1 Jan-18 Aug 2025) & para 7 (xi) (20 %, from 19 Aug 2025, Act 10/2025 s. 4 (a) (ii))")]
  else []

/-- Domestic household aggregate dividend WHT charge for a given residency (`res = true` 15 %, `false` 20 %). -/
def aggDivCharge (x : Int) (event : String) (res : Bool) : List Charge :=
  if x ≤ 0 then [] else
  if res then
    [charge .pit "Withholding tax on dividends received by resident individuals (15 %, final)" x id (fun y => pct 1500 y)
      (event := event)
      (statute := "Income Tax Act Cap. 323 s. 81 (1) (companies incorporated in the Republic) & Charging Schedule (15 % final for residents; held owners/ZM/law/zm_ita_cap323.pdf & ZRA WHT leaflet 2023)")]
  else
    [charge .pit "Withholding tax on dividends received by non-resident individuals (20 %, final)" x id (fun y => pct 2000 y)
      (event := event)
      (statute := "Income Tax Act Cap. 323 s. 81 (1) & Charging Schedule para 6 (1) (b) (i) (Act No. 17 of 2018 s. 17 (c), held R4/fetch/zm9/zm_act_7852.pdf; unchanged 2025 & 2026): 20 % final WHT on dividends payable to non-residents")]

set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let h := g.household
  let nAdults := h.adults.length
  let lineDt := TaxKernel.K.«date».str g.raw ""
  let r0 := ZmGlobal.adultIsResident g 0
  let r1 := if 2 ≤ nAdults then ZmGlobal.adultIsResident g 1 else r0
  -- ITA Cap. 323 s. 81 (1) & Charging Schedule para 6 (1) (a)-(c): domestic dividend WHT (0 % mining operations per Act 1/2009 s. 17 (e); 15 % resident; 20 % non-resident); foreign dividends routed to PIT only for residents under s. 14 (1) (b)
  let ipDiv := payerObjOf g "dividends"
  let domDivCs :=
    if !ZmGlobal.aggIsForeign g "dividends" && 0 < h.dividends && !ZmGlobal.isMiningDividendJson ipDiv then
      if r0 && r1 then
        viaRecord m args g "1100 Withholding tax on dividends received by resident individuals (15 %, final)" .dividend (h.dividends) "household dividends"
      else if 2 ≤ nAdults then
        aggDivCharge (half1 h.dividends) "household dividends (adult 1)" r0 ++ aggDivCharge (half2 h.dividends) "household dividends (adult 2)" r1
      else
        aggDivCharge h.dividends "household dividends" r0
    else []
  -- ITA Cap. 323 s. 82A (1) (b) & Charging Schedule para 7 (i)-(ii), (ix)-(xiii): domestic aggregate interest + per-record incomes[i] (respecting per-record payer, payerResident, date, green bond / savings group / life insurance exemptions & adult taxResident)
  let ipInt := payerObjOf g "interest"
  let aggIntCs :=
    if 0 < h.interest && !ZmGlobal.aggIsForeign g "interest" then
      let p := payerOf g "interest"
      if r0 && r1 then
        interestWhtCharge (toString m.year) p lineDt h.interest "household interest" true ipInt
      else if 2 ≤ nAdults then
        interestWhtCharge (toString m.year) p lineDt (half1 h.interest) "household interest (adult 1)" r0 ipInt ++
          interestWhtCharge (toString m.year) p lineDt (half2 h.interest) "household interest (adult 2)" r1 ipInt
      else
        interestWhtCharge (toString m.year) p lineDt h.interest "household interest" r0 ipInt
    else []
  let rawIncs := TaxKernel.K.«incomes».arr g.raw
  let fallbackPayer := payerOf g "interest"
  let recIntCs :=
    (g.incomes.zipIdx).foldl (fun acc (r, i) =>
      if r.kind != .interest || r.amount ≤ 0 || ZmGlobal.recIsForeign g i r then acc else
      let rj := if hi : i < rawIncs.size then rawIncs[i] else Json.null
      let rp := let s := TaxKernel.K.«payer».str rj ""; if s != "" then s else fallbackPayer
      let rdt := let s := TaxKernel.K.«date».str rj ""; if s != "" then s else lineDt
      let idx := if r.person < nAdults then r.person else 0
      acc ++ interestWhtCharge (toString m.year) rp rdt r.amount s!"income {i + 1} (interest)" (ZmGlobal.adultIsResident g idx) rj
    ) []
  domDivCs ++ aggIntCs ++ recIntCs

/-- Dividends a company receives that the statute leaves out of its taxable profit (participation or intercorporate
dividend rule; see the module doc). `company.foreignDividendsReceived`: the part of `dividendsReceived` paid by
non-resident companies, outside the domestic rule (absent: 0). -/
def exemptDivs (m : GlobalModel) (g : CanonGlobal) : Int :=
  let co := g.company
  let dom := pos (co.dividendsReceived - pos (TaxKernel.K.«foreignDividendsReceived».int (match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Json.null) 0))
  min (pos co.dividendsReceived) (0 + (if true && decide (0 ≤ g.company.participationBp) then pct 10000 dom else 0))

set_option linter.unusedVariables false in
/-- The taxable part of the net gain on a company line's `disposals` (proceeds less indexed cost and costs; a net
loss is not set off here: see the module doc). -/
def coGains (m : GlobalModel) (g : CanonGlobal) : Int :=
  0

set_option linter.unusedVariables false in
/-- Amounts the statute adds to or takes from the company's profit (Income Tax Act Cap. 323 ss. 14 (1), 17 (capital gains on share disposals outside CIT; Zambian-situs share transfers governed separately by Property Transfer Tax Act Cap. 340)). -/
def coBase (m : GlobalModel) (g : CanonGlobal) : Int :=
  (if true then (-(pos (TaxKernel.K.«shareGain».int (g.raw.getObjValD TaxKernel.K.«company».name) 0))) else 0)

def adjust (m : GlobalModel) (g : CanonGlobal) : CanonGlobal :=
  let ex := exemptDivs m g
  let ga := coGains m g + coBase m g
  let co := g.company
  let co' : Company := { co with profit := co.profit - ex + ga, dividendsReceived := co.dividendsReceived - ex }
  { g with company := co' }

/-- The corporate income tax families see the company with the exempt dividends taken out of profit and the taxable
gains on its disposals added. -/
def wrapCit (m : GlobalModel) (f : Family) : Family :=
  if f.covers.any (· == .cit) then
    { f with run := fun a g p =>
        if g.entity == .company && (0 < exemptDivs m g || coGains m g + coBase m g != 0) then f.run a (adjust m g) p else f.run a g p }
  else f

set_option linter.unusedVariables false in
def coCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else []

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", covers := [],
     run := fun args g _ => charges m args g ++ coCharges m args g }

/-- MF4: `incomes[]` records of the kinds no family of this model reads (rent) are the household's
aggregates for the income tax (the composer lands such income as aggregates for this model; a line given records directly
was taxed 0 on them). -/
def foldRecords (ks : List IncomeKind) (g : CanonGlobal) (c : HouseholdLine) : HouseholdLine :=
  -- ITA Cap. 323 s. 14 (1) (a)-(b): territorial charge excludes foreign-source rent (!r.foreign)
  let s (k : IncomeKind) : Int := if ks.contains k then isum ((g.incomes.filter (fun r => r.kind == k && !r.foreign)).map (·.amount)) else 0
  let i := s .interest
  let d := s .dividend
  let r := s .rent
  if i == 0 && d == 0 && r == 0 then c else
  { c with interest := c.interest + i, dividends := c.dividends + d, rentalIncome := c.rentalIncome + r,
           raw := ((c.raw.setObjVal! TaxKernel.K.«interest».name (toJson (c.interest + i))).setObjVal! TaxKernel.K.«dividends».name
             (toJson (c.dividends + d))).setObjVal! TaxKernel.K.«rentalIncome».name (toJson (c.rentalIncome + r)) }

def withMF (m : GlobalModel) : GlobalModel := { m with route := fun g => foldRecords [.rent] g (ZmGlobal.routeForeignAggs g (m.route g)), families := m.families.map (wrapCit m) ++ [family m] }

def dated : DatedModel := { ZmGlobal.Cover.dated with base := withMF ZmGlobal.Cover.dated.base, years := ZmGlobal.Cover.dated.years.map withMF }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (foldRecords [.rent] { id := "fr1", household := { id := "fr1", adults := [{ age := 40 }] }, incomes := [{ kind := .rent, amount := 200000, foreign := false }] } { id := "fr1", adults := [{ age := 40 }] }).rentalIncome == 200000
#guard (foldRecords [.rent] { id := "fr2", household := { id := "fr2", adults := [{ age := 40 }] }, incomes := [{ kind := .rent, amount := 200000, foreign := true }] } { id := "fr2", adults := [{ age := 40 }] }).rentalIncome == 0
#guard (interestWhtCharge "2025" "company" "" 100000 "income 1 (interest)").map (·.due) == [15000]
#guard (interestWhtCharge "2025" "company" "" 100000 "income 1 (interest)" false).map (·.due) == [20000]
#guard (interestWhtCharge "2026" "company" "" 100000 "income 1 (interest)" false).map (·.due) == [20000]
#guard (interestWhtCharge "2025" "bank" "" 100000 "income 1 (interest)").map (·.due) == []
#guard (interestWhtCharge "2025" "bank" "" 100000 "income 1 (interest)" false).map (·.due) == []
#guard (interestWhtCharge "2025" "government" "2025-08-18" 100000 "income 1 (interest)").map (·.due) == [15000]
#guard (interestWhtCharge "2025" "government" "2025-08-19" 100000 "income 1 (interest)").map (·.due) == [20000]
#guard (interestWhtCharge "2026" "government" "2026-03-01" 100000 "income 1 (interest)").map (·.due) == [20000]
#guard (aggDivCharge 100000 "household dividends" true).map (·.due) == [15000]
#guard (aggDivCharge 100000 "household dividends" false).map (·.due) == [20000]
-- Charging Schedule para 7 (x)-(xiii) (Act No. 24 of 2022 s. 13 (f) (ii)-(iii) & Act No. 10 of 2025 s. 4 (a) (iii)): 0 % WHT exemptions (2025 & 2026)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (interestWhtCharge "2025" "savingsGroup" "" 100000 "income 1 (interest)" true).map (·.due) == []
#guard (interestWhtCharge "2026" "villageBanking" "" 100000 "income 1 (interest)" false).map (·.due) == []
#guard (interestWhtCharge "2025" "cooperative" "" 100000 "income 1 (interest)" true).map (·.due) == []
#guard (interestWhtCharge "2025" "company" "" 100000 "income 1 (interest)" true (Lean.Json.mkObj [("greenBond", Lean.Json.bool true), ("listed", Lean.Json.bool true), ("maturityYears", Lean.Json.num 3)])).map (·.due) == []
#guard (interestWhtCharge "2026" "company" "" 100000 "income 1 (interest)" false (Lean.Json.mkObj [("greenBond", Lean.Json.bool true), ("listedOnZambianExchange", Lean.Json.bool true), ("maturityYears", Lean.Json.num 5)])).map (·.due) == []
#guard (interestWhtCharge "2025" "company" "" 100000 "income 1 (interest)" true (Lean.Json.mkObj [("greenBond", Lean.Json.bool true), ("listed", Lean.Json.bool true), ("maturityYears", Lean.Json.num 2)])).map (·.due) == [15000]
#guard (interestWhtCharge "2026" "company" "" 100000 "income 1 (interest)" false (Lean.Json.mkObj [("greenBond", Lean.Json.bool true), ("listed", Lean.Json.bool false), ("maturityYears", Lean.Json.num 5)])).map (·.due) == [20000]
#guard (interestWhtCharge "2025" "lifeInsurance" "" 100000 "income 1 (interest)" true).map (·.due) == []
#guard (interestWhtCharge "2026" "company" "" 100000 "income 1 (interest)" false (Lean.Json.mkObj [("lifeInsurancePolicy", Lean.Json.bool true)])).map (·.due) == []

end ZmGlobal.MF
