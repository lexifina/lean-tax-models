import CaGlobal.Y2026.Pit
import TaxKernel.Global
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# CA: a non-resident adult (`household.adults[0].resident = false`), 2025 and 2026 keys (G-gfr2b-CA)

The model computes every household as resident in Ontario all year. For an individual who at no time in the year is
resident in Canada and who works in Ontario, the law charges otherwise (Income Tax Act, R.S.C. 1985, c. 1 (5th Supp.),
consolidated text held at `ca/law/I-3.3.txt`; Taxation Act, 2007, S.O. 2007, c. 11, Sched. A, text in force from
2026-07-01 held at `ca/law/on_07t11.txt`; read 2026-11-30):
* ITA s. 2 (3) and s. 115 (1) (a) (i): Part I tax only on taxable income earned in Canada, the income "if (a) the
  non-resident person had no income other than (i) incomes from the duties of offices and employments performed by the
  non-resident person in Canada"; the CPP deductions of subdivision e (s. 60 (e)) apply to that income as for anyone.
* ITA s. 118.94: "Sections 118 to 118.07 and 118.2, subsections 118.3(2) and (3) and sections 118.8 and 118.9 do not
  apply for the purpose of computing the tax payable under this Part for a taxation year by an individual who at no
  time in the year is resident in Canada unless all or substantially all the individual's income for the year is
  included in computing the individual's taxable income earned in Canada for the year." The s. 118.7 CPP and EI credit
  remains. "All or substantially all" is read as 90 % or more of world income (wages, dividends, interest, rent,
  Canadian or foreign).
* ITA s. 120 (1) and (4) ("individual's income for the year" (b): for a non-resident throughout the year, taxable income
  earned in Canada): no federal surtax, as all of it is employment income earned in Ontario.
* ITA s. 212 (1): "Every non-resident person shall pay an income tax of 25% on every amount that a person resident in
  Canada pays or credits ... as ... (b) interest that (i) is not fully exempt interest and is paid or payable (A) to a
  person with whom the payer is not dealing at arm's length ... or (ii) is participating debt interest; ... (d) rent";
  s. 212 (2): 25 % on "a taxable dividend" paid by a corporation resident in Canada. Arm's-length interest is not
  charged (no input states a non-arm's-length payer or participating debt). No s. 216 election is entered.
* Taxation Act, 2007 s. 4 (1) para. 3: an individual "not resident in Ontario on the last day of the year but who has
  income earned in Ontario for the year" pays Ontario tax; s. 10.1: such an individual not resident in Canada "is
  entitled to deduct only the amounts described in subsections 9 (9), (12), (14), (15), (21) and (22)" (s. 9 (9): the
  CPP and EI credit) unless all or substantially all of the income is included in taxable income earned in Canada;
  s. 16 surtax applies; s. 20 (9) (b), (c): no Ontario tax reduction for an individual not resident in Canada; s. 21.1:
  no LIFT credit (not resident in Canada at the beginning of the year); s. 24 (1): the Ontario Health Premium is paid
  only by individuals described in paragraph 1 or 2 of s. 4 (1) (resident in Ontario on the last day of the year).
* ITA s. 122.7 (CWB) needs residence in Canada throughout the year: it is reversed with the resident lines.

Scope (anything else is computed as before): one adult stated non-resident (`resident` or `taxResident` false), no children, wages and the household's
dividends, interest and rent (aggregates or `incomes` records of those kinds) only, no self-employment, pension,
capital gains, disposals, charitable or pension contributions; a record paid from abroad (`foreign`, or
`payerResident: false`) is not charged under Part XIII but counts in world income for s. 118.94. The resident income
tax lines (1100: federal, Ontario, health premium, stacked capital income) are reversed in one line and the
non-resident charges added; CPP and EI are unchanged. Benefits (GST/HST credit, Ontario Trillium Benefit) are not
changed by this layer.
-/

namespace CaGlobal.Residence
open TaxKernel TaxKernel.Global Lean

def adult0 (hh : Json) : Json := (TaxKernel.K.«adults».arr hh).toList.getD 0 Json.null

/-- One adult, stated non-resident (`resident: false`, or `taxResident: false` as the CXX concept layer names it). -/
def nonResAdult (hh : Json) : Bool :=
  (TaxKernel.K.«adults».arr hh).size == 1 &&
    (!(TaxKernel.K.«resident».bool (adult0 hh) true) || !(TaxKernel.K.«taxResident».bool (adult0 hh) true))

/-- The `incomes` records of the line (top level, else the household's). -/
def incomeRecs (g : CanonGlobal) : Array Json :=
  if (TaxKernel.K.«incomes».arr g.raw).size > 0 then TaxKernel.K.«incomes».arr g.raw else TaxKernel.K.«incomes».arr g.household.raw

def kindOf (j : Json) : String :=
  match TaxKernel.K.«kind».str j with
  | "dividends" => "dividend" | "rentalIncome" => "rent" | s => s

/-- Paid from abroad: `foreign: true` or `payerResident: false`. -/
def foreignRec (j : Json) : Bool := TaxKernel.K.«foreign».bool j false || !(TaxKernel.K.«payerResident».bool j true)

def payerFacts (g : CanonGlobal) (k : String) : Json :=
  match g.raw.getObjVal? TaxKernel.K.«incomePayers».name with
  | .ok o => (match o.getObjVal? k with | .ok f => f | _ => Json.null)
  | _ => Json.null

def inScope (g : CanonGlobal) : Bool :=
  let h := g.household.raw
  let a := adult0 h
  g.entity == .household && nonResAdult h && (TaxKernel.K.«children».arr h).size == 0 &&
    TaxKernel.K.«selfEmployment».int a == 0 && TaxKernel.K.«pension».int a == 0 && g.household.capitalGains == 0 &&
    TaxKernel.K.«charitable».int h == 0 && TaxKernel.K.«pensionContributions».int h == 0 && g.disposals.isEmpty &&
    (incomeRecs g).all (fun j => ["dividend", "interest", "rent"].contains (kindOf j))

/-- ((Canadian-source dividends, interest, rent), income from abroad), whole dollars. -/
def amounts (g : CanonGlobal) : (Int × Int × Int) × Int :=
  let h := g.household
  let rs := (incomeRecs g).toList
  let sumK := fun (k : String) (fgn : Bool) =>
    isum ((rs.filter (fun j => kindOf j == k && foreignRec j == fgn)).map (fun j => pos (TaxKernel.K.«amount».int j)))
  let dF := foreignRec (payerFacts g "dividends")
  let iF := foreignRec (payerFacts g "interest")
  (((if dF then 0 else pos h.dividends) + sumK "dividend" false,
    (if iF then 0 else pos h.interest) + sumK "interest" false,
    pos h.rentalIncome + sumK "rent" false),
   (if dF then pos h.dividends else 0) + (if iF then pos h.interest else 0) + sumK "dividend" true +
     sumK "interest" true + sumK "rent" true)

/-- s. 118.94 "all or substantially all" (90 % or more) of world income is taxable income earned in Canada. -/
def substAll (wages world : Int) : Bool := decide (10 * wages ≥ 9 * world)

/-- (federal Part I tax, Ontario tax) in cents of a non-resident whose only Part I income is `wages` (dollars) from
employment in Ontario. With `all` (s. 118.94 and Taxation Act s. 10.1 met) every credit of a resident is allowed;
otherwise only the CPP and EI credit (ITA s. 118.7; Taxation Act s. 9 (9)). Ontario: tax before the s. 20 reduction and
the s. 21.1 LIFT credit, neither of which a non-resident gets. -/
def nrCents (y : Nat) (age : Nat) (wages : Int) (all : Bool) : Int × Int :=
  let yp := CaTax26.ypFor y
  let p : CaTax26.Person := { age, wages := CaTax26.dol wages, se := 0, pension := 0, interest := 0, dividends := 0,
                              capitalGains := 0, rent := 0, rrsp := 0 }
  let inc := CaTax26.income p yp
  let f : CaTax26.Family := { spouseNet := none, eligibleDependant := false, onDependants := 0, familyNet := inc.net,
                              gifts := 0 }
  if all then ((CaTax26.fedTax p inc f yp).tax, (CaTax26.onTax p inc f yp).beforeReduction)
  else
    let fb := yp.fedSchedule.tax { mode := .halfUp } inc.taxable
    let fed := pos (fb - CaTax26.pct yp.lowRate inc.social.creditBase)
    let ob := yp.onSchedule.tax { mode := .halfUp } inc.taxable
    let t53 := pos (ob - CaTax26.pct CaTax26.onLowRate inc.social.creditBase)
    let sur := CaTax26.pct CaTax26.onSurtaxR1 (pos (t53 - yp.onSurtaxT1)) +
      CaTax26.pct CaTax26.onSurtaxR2 (pos (t53 - yp.onSurtaxT2))
    (fed, t53 + sur)

def toDollars (x : Int) : Int := divR .halfUp x 100

def nrCharges (y : Nat) (g : CanonGlobal) : List Charge :=
  let a := adult0 g.household.raw
  let w := pos (TaxKernel.K.«wages».int a)
  let ((d, i, r), fgn) := amounts g
  let all := substAll w (w + d + i + r + fgn)
  let (fc, oc) := nrCents y (TaxKernel.K.«age».nat a 40) w all
  [flatCharge .pit "Federal income tax on taxable income earned in Canada (employment), non-resident" (toDollars fc)
     (base := w) (statute := if all then "ITA ss. 2 (3), 115 (1) (a) (i), 117, 118, 118.7 (all or substantially all income earned in Canada: s. 118.94)"
       else "ITA ss. 2 (3), 115 (1) (a) (i), 117, 118.7; s. 118.94 (personal credits denied)"),
   flatCharge .pit "Ontario income tax on income earned in Ontario, non-resident" (toDollars oc) (base := w) (level := .state)
     (statute := "Taxation Act, 2007 ss. 4 (1) para. 3, 6, 9 (9), 10.1, 16; s. 20 (9) (b), (c) (no reduction); s. 21.1 (no LIFT); s. 24 (1) (no health premium)"),
   flatCharge .pit "Part XIII tax 25 % on dividends and rent paid by residents of Canada (non-resident)"
     (divR .halfUp (2500 * (d + r)) BP) (base := d + r)
     (statute := "ITA s. 212 (1) (d), (2); s. 212 (1) (b) (arm's-length interest not charged)")]

/-- Last family: for a non-resident in scope, the resident income tax lines are reversed and the non-resident charges
added. -/
def family (y : Nat) : TaxKernel.Global.Family :=
  { name := "non-resident individual (ITA ss. 115, 118.94, 212; Taxation Act, 2007 ss. 4, 10.1, 20, 21.1, 24)", covers := [],
    run := fun _ g prev =>
      if !inScope g then [] else
      let resIT := isum ((prev.filter (·.oecd == .pit)).map (·.due))
      [flatCharge .pit "Income tax computed as for a resident of Ontario, not charged to a non-resident" (-resIT)
         (statute := "ITA ss. 2 (3), 115 (1), 118.94, 122.7 (1); Taxation Act, 2007 ss. 10.1, 20 (9), 21.1, 24 (1)")] ++ nrCharges y g }

def withNR (m : GlobalModel) : GlobalModel :=
  { m with families := m.families ++ [family (m.year.toNat?.getD 2025)] }

def dated (d : DatedModel) : DatedModel := { d with base := withNR d.base, years := d.years.map withNR }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard substAll 100 100 && !substAll 100 170 && substAll 90 100

end CaGlobal.Residence
