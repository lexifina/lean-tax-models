import NgGlobal.Model
import NgGlobal.Y2026.Model
import NgGlobal.Cover
import NgGlobal.CxeConcepts
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# NG: statutory corrections to the household and company lines (cover/MF), 2025 and the 2026 key

Nigeria. 2025: Personal Income Tax Act and the withholding regulations (FIRS public notice on WHT); Companies Income Tax Act s. 80 (3). 2026: the 2026 key's own families (Nigeria Tax Act 2025) where they exist.

* Household `dividends`: final withholding of 10 % on dividends received by individuals: the model's own `incomes` family, run on the aggregate (in each year where the year's model has it).
* Household `interest` (2025): interest received by individuals bears the final 10 % withholding of the same regulations (PITA s. 70; Withholding Tax Regulations).
* Company `dividendsReceived`: CITA s. 80 (3): dividends a Nigerian company receives from another Nigerian company are franked investment income, not charged to tax again (no holding threshold); likewise the Nigeria Tax Act 2025 for 2026.

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace NgGlobal.MF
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

-- PITA Cap. P8 s. 75(1) proviso & Third Sch. (2025) and Nigeria Tax Act 2025 NASS s. 162(1)(s) / LIRS s. 163(1)(s) (2026): foreign-source dividend or interest brought into Nigeria through approved channels is exempt; unremitted/non-approved-channel foreign investment income of a resident individual is taxed at progressive PIT rates (PITA ss. 3(1), 11; NTA 2025 ss. 12(1)(a), 28(2)(a)(iii), 58 & Fourth Schedule; NTAA 2025 s. 51(3) franking applies only to Nigerian-company dividends).
def approvedForEx (j : Json) : Bool :=
  TaxKernel.K.«ngApprovedChannelRemittance».bool j || TaxKernel.K.«documentationHeld».bool j ||
  TaxKernel.K.«ngForeignApprovedChannelInterest».bool j || TaxKernel.K.«ngForeignApprovedChannelDividend».bool j

def jNonRes (j : Json) : Bool :=
  TaxKernel.K.«ngNonResident».bool j || (match j.getObjVal? TaxKernel.K.«resident».name with | .ok (.bool false) => true | _ => false)

def addSelfEmp (c : HouseholdLine) (i : Nat) (d : Int) : HouseholdLine :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with selfEmployment := a.selfEmployment + d } else a),
           raw := let as := TaxKernel.K.«adults».arr c.raw
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«selfEmployment».name (toJson (TaxKernel.K.«selfEmployment».int a + d)))) else c.raw }

def stackedEnsureAdult (m : GlobalModel) (args : List String) (g : CanonGlobal) (prev adds : List (Nat × Int)) : Int :=
  if adds.all (·.2 == 0) then 0 else
  let cRouted := m.route g
  let c := if cRouted.adults.isEmpty then
    { cRouted with adults := [NgTax.adultW 0], raw := cRouted.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr #[Json.mkObj [("wages", toJson (0 : Int)), ("selfEmployment", toJson (0 : Int))]]) }
  else cRouted
  let c0 := prev.foldl (fun acc (i, d) => addSelfEmp acc i d) c
  pos (jsonIncomeTax (m.pit args (adds.foldl (fun acc (i, d) => addSelfEmp acc i d) c0)) - jsonIncomeTax (m.pit args c0))

def foreignPitStatute (yr : String) : String :=
  if yr == "2025" then
    "PITA Cap. P8 ss. 3(1), 11 & First Schedule (worldwide investment income of resident individual; s. 75(1) proviso exempts foreign dividend/interest only when brought into Nigeria through Government approved channels)"
  else
    "Nigeria Tax Act 2025 ss. 12(1)(a), 28(1), 28(2)(a)(iii), 58 & Fourth Schedule; NTAA 2025 s. 51(3) (franking limited to dividends distributed by a Nigerian company; s. 162(1)(s) / s. 163(1)(s) exempts foreign dividend/interest only when brought into Nigeria through approved channels)"

set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let h := g.household
  let hhFor := TaxKernel.K.«foreign».bool g.raw || TaxKernel.K.«foreign».bool h.raw
  let hhApp := approvedForEx g.raw || approvedForEx h.raw
  let hhNr := jNonRes g.raw || jNonRes h.raw
  let rawIncs := (TaxKernel.K.«incomes».arr g.raw).toList
  let hhDivCs : List Charge :=
    if h.dividends ≤ 0 then []
    else if !hhFor then
      viaRecord m args g "1100 Withholding tax on dividends received by individuals (10 %, final)" .dividend h.dividends "household dividends"
    else if hhApp || hhNr then []
    else
      let adds := split g h.dividends
      let due := stackedEnsureAdult m args g [] adds
      [charge .pit "Personal income tax on non-exempt foreign dividends" h.dividends (fun y => pos y) (fun _ => due) (event := "household dividends") (statute := foreignPitStatute (toString m.year))]
  let recForDivItems : List (Nat × Int × String) :=
    (g.incomes.zipIdx.filter (fun (x, _) => x.kind == .dividend && x.foreign && x.amount > 0)).filterMap fun (x, i) =>
      let ij := (rawIncs[i]?).getD Json.null
      if approvedForEx ij || hhApp || hhNr || jNonRes ij then none
      else
        let pIdx := if x.person < h.adults.length then x.person else 0
        some (pIdx, pos x.amount, s!"income {i + 1} (dividend)")
  let initPrevDiv : List (Nat × Int) := if hhFor && !hhApp && !hhNr && h.dividends > 0 then split g h.dividends else []
  let (prevAfterDiv, recForDivCs) := recForDivItems.foldl (fun (prev, cs) (pIdx, amt, ev) =>
    let adds := [(pIdx, amt)]
    let due := stackedEnsureAdult m args g prev adds
    (prev ++ adds, cs ++ [charge .pit "Personal income tax on non-exempt foreign dividends" amt id (fun _ => due) (event := ev) (statute := foreignPitStatute (toString m.year))])) (initPrevDiv, ([] : List Charge))
  let intCs25 : List Charge :=
    if m.year != 2025 then [] else
    let domHhInt := if !hhFor then pos h.interest else 0
    let domRecInt := isum ((g.incomes.filter (fun x => x.kind == .interest && !x.foreign)).map (·.amount))
    let domInt := domHhInt + domRecInt
    let domCs := if 0 < domInt then
      [charge .pit "Withholding tax on interest received by individuals (10 %, final)" domInt (fun y => pct 10000 (pos y)) (fun y => pct 1000 y) (event := "household interest") (statute := "PITA s. 70; Withholding Tax Regulations (FIRS public notice on WHT, 10 %, final for individuals)")]
    else []
    let hhForIntItems : List (Nat × Int × String) :=
      if hhFor && !hhApp && !hhNr && h.interest > 0 then
        (split g h.interest).map (fun (pIdx, amt) => (pIdx, amt, "household interest"))
      else []
    let recForIntItems : List (Nat × Int × String) :=
      (g.incomes.zipIdx.filter (fun (x, _) => x.kind == .interest && x.foreign && x.amount > 0)).filterMap fun (x, i) =>
        let ij := (rawIncs[i]?).getD Json.null
        if approvedForEx ij || hhApp || hhNr || jNonRes ij then none
        else
          let pIdx := if x.person < h.adults.length then x.person else 0
          some (pIdx, pos x.amount, s!"income {i + 1} (interest)")
    let (_, forIntCs) := (hhForIntItems ++ recForIntItems).foldl (fun (prev, cs) (pIdx, amt, ev) =>
      let adds := [(pIdx, amt)]
      let due := stackedEnsureAdult m args g prev adds
      (prev ++ adds, cs ++ [charge .pit "Personal income tax on non-exempt foreign interest" amt id (fun _ => due) (event := ev) (statute := foreignPitStatute (toString m.year))])) (prevAfterDiv, ([] : List Charge))
    domCs ++ forIntCs
  hhDivCs ++ recForDivCs ++ intCs25

/-- Dividends a company receives that the statute leaves out of its taxable profit (participation or intercorporate
dividend rule; see the module doc). `company.foreignDividendsReceived`: the part of `dividendsReceived` paid by
non-resident companies, outside the domestic rule (absent: 0). -/
def exemptDivs (m : GlobalModel) (g : CanonGlobal) : Int :=
  let co := g.company
  let dom := pos (co.dividendsReceived - pos (TaxKernel.K.«foreignDividendsReceived».int (match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Json.null) 0))
  min (pos co.dividendsReceived) ((if true && decide (0 ≤ g.company.participationBp) then pct 10000 dom else 0))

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

/-- MF4: `incomes[]` records of the kinds no family of this model reads (rent) are the household's
aggregates for the income tax (the composer lands such income as aggregates for this model; a line given records directly
was taxed 0 on them). -/
def foldRecords (ks : List IncomeKind) (g : CanonGlobal) (c : HouseholdLine) : HouseholdLine :=
  let s (k : IncomeKind) : Int := if ks.contains k then isum ((g.incomes.filter (·.kind == k)).map (·.amount)) else 0
  let i := s .interest
  let d := s .dividend
  let r := s .rent
  if i == 0 && d == 0 && r == 0 then c else
  { c with interest := c.interest + i, dividends := c.dividends + d, rentalIncome := c.rentalIncome + r,
           raw := ((c.raw.setObjVal! TaxKernel.K.«interest».name (toJson (c.interest + i))).setObjVal! TaxKernel.K.«dividends».name
             (toJson (c.dividends + d))).setObjVal! TaxKernel.K.«rentalIncome».name (toJson (c.rentalIncome + r)) }

def withMF (m : GlobalModel) : GlobalModel := { m with route := fun g => foldRecords [.rent] g (m.route g), families := m.families.map (wrapCit m) ++ [family m] }

-- base: NgGlobal.Cover.dated
def before : DatedModel := NgGlobal.Cover.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

/-- 2025 domestic interest received by an individual: FIRS public notice on WHT (2015-06-10, R4/fetch/p13/ng_wht_notice.pdf)
s. 3 item 1 'Interest, Rents & Dividend: 10 % (individuals)', final. 123,456 x 10 % = 12,345.6, rounded down = 12,345. -/
def intT25 : CanonGlobal := { id := "h", household := { id := "h", interest := 123456 } }
-- provenance: statute (FIRS WHT notice s. 3 item 1, 10 % on interest for individuals; hand arithmetic 123456 * 0.10 = 12345.6 -> 12345)
#guard ((charges before.base [] intT25).map (·.due)) == [12345]

end NgGlobal.MF
