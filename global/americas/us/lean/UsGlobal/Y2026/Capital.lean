import UsGlobal.Capital
import UsGlobal.Y2026.PitLine
import TaxKernel.Keys
import UsGlobal.FamilyIds

/-!
# United States 2026: 1100 capital income and gains stacked on the 2026 PIT

The 2025 family stacks disposals and extra capital income on the 2025 1.x model (`pitOf`); for 2026 the same family is
stacked on the 2026 PIT (`Y2026.pitOf26`: § 1 (h) rates not amended; § 1 (j) (5) (B) maximum zero-rate and 15-percent
amounts 98,900 / 49,450 / 66,200 and 613,700 / 545,500 / 579,600, Rev. Proc. 2025-32 § 4.03). § 121 (b) ($250,000; $500,000 on a
joint return, (b) (2) (A)) and § 1222 (one year) not amended (united-states-law, Title 26 amendments 2025-01-01..2026-11-22).
-/

namespace UsGlobal.Y2026.Capital
open TaxKernel TaxKernel.Global AmerCommon UsGlobal UsGlobal.Capital

def capF : Family :=
  { name := "1100 capital income and gains (all disposals) stacked on the 1.x model", id := some UsGlobal.FamilyIds.capitalGains, covers := [],
    run := fun args g _ =>
      if g.entity == .company then [] else
      if UsGlobal.CapitalX.isExtended g then UsGlobal.CapitalX.charges (Y2026.pitOf26 args) g (UsGlobal.CapitalX.xAdd 2026 g) "Income tax on additional capital income and gains (2026 PIT, stacked)" else
      let a := addAll g
      let tot := a.capitalGains + a.interest + a.dividends + a.rentalIncome
      if tot == 0 then [] else
      [charge .pit "Income tax on additional capital income and gains (2026 PIT, stacked)" tot id
        (fun _ => stackedTax (Y2026.pitOf26 args) g.household a) (event := "capital income")
        (statute := "26 U.S.C. §§ 1 (h) (long-term rates), 1 (j) (5) (B) (Rev. Proc. 2025-32 § 4.03), 1222 (1 year), 121 (b) ($250,000 home exclusion, $500,000 on a joint return); 2026 PIT (stackedTax)")] }

/-! ## Foreign tax credit on foreign portfolio dividends and interest (IRC §§ 901, 904)

An `incomes` record with `foreign: true` carries the foreign tax withheld (`withheld`; the composer passes the tax the
treaty allows where the treaty is claimed: an amount refundable under the treaty is not a compulsory payment, Treas.
Reg. § 1.901-2 (e)). The credit is limited by § 904 (a) for the passive basket (§ 904 (d) (1) (A), (d) (2) (B)):
US tax before credits × foreign-source taxable income in the basket ÷ worldwide taxable income. § 904 (b) (2) (B):
qualified dividends and net capital gain enter the fraction reduced by their rate differential portion
((37 % − the rate applied) / 37 %, § 904 (b) (3) (D), (E)); the foreign dividend is taken as qualified (§ 1 (h) (11):
a company in a treaty country or listed in the US). § 904 (j): with $300 ($600 joint) or less of foreign tax the limit
does not apply. The 3.8 % NIIT (§ 1411) is not income tax under chapter 1 and is not reduced by the credit. Not applied:
the allocation of expenses to foreign income (Reg. § 1.861-8), the high-tax kick-out (§ 904 (d) (2) (F)), carryovers
(§ 904 (c)) and the AMT foreign tax credit (§ 59 (a)). -/

/-- Foreign portfolio dividends and interest (passive category). -/
def ftcItems (g : CanonGlobal) : List Income :=
  g.incomes.filter fun i => i.foreign && (i.kind == .dividend || i.kind == .interest)

/-- Rate on qualified dividends (bp) at taxable income `ti`: § 1 (h) (1), (j) (5) (B), 2026 maximum zero-rate and
15-percent amounts (Rev. Proc. 2025-32 § 4.03). -/
def qdRateBp (filing : String) (ti : Int) : Int :=
  let z : Int := if filing == "mfj" || filing == "qss" then 98900 else if filing == "hoh" then 66200 else 49450
  let f : Int := if filing == "mfj" || filing == "qss" then 613700 else if filing == "hoh" then 579600
    else if filing == "mfs" then 306850 else 545500
  if ti > f then 2000 else if ti > z then 1500 else 0

/-- The § 904 limit and the credit: min (foreign tax, limit). -/
def ftcCredit (args : List String) (g : CanonGlobal) : Int :=
  let its := ftcItems g
  let paid := isum (its.map fun i => pos i.withheld)
  if paid == 0 then 0 else
  let cw := addToRaw g.household (addAll g)
  let d := (Y2026.pitLine26 args cw.raw).getObjValD TaxKernel.K.«detail».name
  let reg := Compare.Extra.gi d "regularTax"
  let ti := Compare.Extra.gi d "taxableIncome"
  let filing : String := match d.getObjValD TaxKernel.K.«filing».name with
    | Lean.Json.arr a => (match a[0]? with | some (Lean.Json.str x) => x | _ => "single")
    | _ => "single"
  let r := qdRateBp filing ti
  let fDiv := isum ((its.filter (·.kind == .dividend)).map (·.amount))
  let fInt := isum ((its.filter (·.kind == .interest)).map (·.amount))
  let num := pos (fInt + fDiv * r / 3700)
  let den := pos (ti - pos (cw.dividends + cw.capitalGains) * (3700 - r) / 3700)
  let deMin : Int := if filing == "mfj" then 600 else 300
  let limit := if paid ≤ deMin then reg else if den == 0 then 0 else reg * (min num den) / den
  max 0 (min paid (min limit reg))

def ftcF : Family :=
  { name := "1100 foreign tax credit (IRC §§ 901, 904), passive basket", covers := [],
    run := fun args g _ =>
      if g.entity == .company then [] else
      let c := ftcCredit args g
      if c == 0 then [] else
      [flatCharge .pit "Foreign tax credit (IRC §§ 901, 904)" (-c) (event := "foreign income")
        (base := isum ((ftcItems g).map fun i => pos i.withheld))
        (statute := "26 U.S.C. §§ 901 (b) (1), 904 (a), (b) (2) (B), (d) (1) (A), (j); 26 CFR 1.901-2 (e) (tax refundable under a treaty is not paid); § 1411 NIIT not reduced")] }

def families : List Family := [capF, ftcF]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard qdRateBp "single" 1400000 == 2000
#guard qdRateBp "single" 100000 == 1500
#guard qdRateBp "mfj" 90000 == 0

end UsGlobal.Y2026.Capital
