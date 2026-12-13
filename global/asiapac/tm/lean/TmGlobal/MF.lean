import TmGlobal.Model
import TmGlobal.Y2026.Model
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# TM: statutory corrections to the household and company lines (owners/TM; generated from owners/TM/work/cfg/tm.json), 2025 and the 2026 key

TM: `incomes[]` records of the kinds no family of this model reads (dividend, rent) are added to the household's aggregates the income tax sees (MF6; BS9 item 9, MF4's records scan): the composer lands such income as aggregates for this model, and the same amount given as a record was taxed 0. That record folding is retained.

Domestic company debt interest: Tax Code arts. 183, 184(1)(a): "проценты по долговым обязательствам любого вида"; art. 187(1)(т) exempts "суммы процентов по банковским вкладам, депозитным сертификатам физических лиц". Art. 192(1): "Налоговая ставка устанавливается в размере 10 процентов"; art. 185(3) applies art. 188 deductions to this base; art. 193(4): "50 тенге и более – округляются до целого маната". The year's PIT is evaluated with and without the interest in the recipient's ordinary base, so the existing stated baseValue allowance is consumed once and whole-manat rounding follows that PIT. This does not change wages or employer levies in the input.

Scope: ordinary individual taxpayers, explicit payer=company and payerResident=true; records must also be domestic and name an existing adult. Bank/deposit interest, unknown payers, foreign interest and fund pension accumulation are outside this correction. Personal exemptions/reductions in art. 187(5), extra art. 188 deductions, unknown annual baseValue and foreign tax credits remain unmodelled; this is not a complete personal-tax assessment. Aggregate income uses the existing equal-spouse allocation convention; records use their person index.

Official source: https://www.mejlis.gov.tm/single-code/10?lang=ru; fetched 2026-11-26, identical to held 2026-11-20 HTML, SHA256 5f853c0e47d1f051ab622cc12a5e74e59b76b953f26c063b7a86aa054347b7f0. Held text SHA256 754787d7f03e65e672ea3407934d895c2cdea4f8ebac2dac3728df950d9704fb. Relevant text last amended 2016 (184), 2008 (185), 2022 (187), 2017 (188), 2023 (192); served consolidation contains amendments through 30 September 2025. Same read provisions used for 2025 and 2026; later unconsolidated amendments not established. Source notes and generator input: owners/TM/FIXES.md and owners/TM/work/cfg/tm.json. The added interest is combined with the nonnegative wage amount used by the existing PIT, so a negative wage input cannot offset this interest. The interest increment also includes the same rent and dividend income records as the main PIT route, so a shared unused personal deduction cannot be applied twice.

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace TmGlobal.MF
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

/-- Income tax (the 1100 charges of the year's PIT line) with `prev ++ adds` added to the adults' wages, less with
`prev` alone: the amounts taxed at the scale on top of the income already there. -/
def stackedFrom (m : GlobalModel) (args : List String) (g : CanonGlobal) (fld : String) (prev adds : List (Nat × Int)) : Int :=
  if adds.all (·.2 == 0) then 0 else
  let add := fun (c : HouseholdLine) (p : Nat × Int) => if fld == "selfEmployment" then addSE c p.1 p.2 else addWages c p.1 p.2
  let c0 := prev.foldl add (m.route g)
  jsonIncomeTax (m.pit args (adds.foldl add c0)) - jsonIncomeTax (m.pit args c0)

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

set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let h := g.household
  (if (m.year == 2025 || m.year == 2026) then (let a := (let domestic (j : Json) : Bool := TaxKernel.K.«payer».str j == "company" && TaxKernel.K.«payerResident».bool j
    let facts := match g.raw.getObjVal? TaxKernel.K.«incomePayers».name with
      | .ok j => match j.getObjVal? TaxKernel.K.«interest».name with | .ok x => x | _ => Json.null
      | _ => Json.null
    let agg := if domestic facts then split g h.interest else []
    let js := TaxKernel.K.«incomes».arr g.raw
    agg ++ g.incomes.zipIdx.filterMap fun (x, i) =>
      if x.kind == .interest && !x.foreign && domestic (js[i]?.getD Json.null) && x.person < h.adults.length then
        some (x.person, pos x.amount) else none)
    if a.any (0 < ·.2) then
      let c0 := m.route g
      let d := isum ((g.incomes.filter (·.kind == .dividend)).map (·.amount))
      let r := isum ((g.incomes.filter (·.kind == .rent)).map (·.amount))
      let raw := (c0.raw.setObjVal! TaxKernel.K.«dividends».name (toJson (c0.dividends + d))).setObjVal! TaxKernel.K.«rentalIncome».name (toJson (c0.rentalIncome + r))
      let c := if d == 0 && r == 0 then c0 else
        { c0 with dividends := c0.dividends + d, rentalIncome := c0.rentalIncome + r, raw := raw }
      let c' := a.foldl (fun c (i, x) =>
        if x <= 0 then c else
        let w := (c.adults[i]?.getD {}).wages
        addWages c i (x - min w 0)) c
      let due := jsonIncomeTax (m.pit args c') - jsonIncomeTax (m.pit args c)
      [flatCharge .pit "Налог на проценты по долговым обязательствам" due (event := "domestic company interest")
        (statute := "Налоговый кодекс ст. 183, 184(1)(а), 185(3), 187(1)(т), 188, 192(1), 193(4): ordinary domestic company debt interest, 10 percent with stated deductions and whole-manat rounding; personal reliefs under art. 187(5) and additional art. 188 deductions not modelled; official Mejlis text read 2026-11-26 for 2025 and 2026") (base := sumInts (a.map (·.2)))]
    else []) else [])

set_option linter.unusedVariables false in
def coCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else []

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", covers := [],
     run := fun args g _ => charges m args g ++ coCharges m args g }

/-- MF4: `incomes[]` records of the kinds no family of this model reads (dividend, rent) are the household's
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

def withMF (m : GlobalModel) : GlobalModel :=
  { m with families := m.families ++ [family m], route := fun g => foldRecords [.dividend, .rent] g (m.route g) }

-- base: TmGlobal.dated
def before : DatedModel := TmGlobal.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end TmGlobal.MF
