import GrGlobal.Y2026.Pit.Params

-- Copied from the vendored 1.x `GRTax/Calc.lean` by y2026/tools/pit_copy.py (namespace GRTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# Greece: one taxpayer's tax, and the household

Unit of assessment (ΚΦΕ art. 67 par. 4(α)): spouses file one joint return, but "Ο φόρος ... που αναλογούν στα
εισοδήματα εκάστου συζύγου βεβαιώνεται χωριστά": each spouse is taxed alone on the art. 15 scale, with the art. 16
reduction for the dependent children of the household (art. 11 par. 1(β); both spouses count them, as the OECD's
BTC for M100_67 shows: 853.75 + 1,020.82). A separate return (art. 67 par. 4(β)) changes nothing in this model
(par. 4(γ): art. 11 applies to each return), so `kernel Unit` is `separate` for spouses.
-/

namespace GRTax26
open TaxKernel

structure Person where
  wages : Int := 0          -- cents, gross cash remuneration
  wageBenefit : Int := 0    -- cents, art.13 benefit value; no payroll contribution inferred
  insurableInKind : Int := 0 -- cents, ν.4387/2016 art.38(1) documented insurable in-kind remuneration
  employeeContributionsPaid : Option Int := none -- ΚΦΕ art.14(1)(δ): documented compulsory wage-related employee premiums, cents
  pension : Int := 0
  pensionResourceExempt : Bool := false -- ν.4387/2016 art.20(1),(5)-(6): non-covered pension or statutory exception
  pensionNoSupplementary : Bool := false -- art.20(3)(a): no supplementary insurance
  selfEmp : Int := 0        -- business profit (cents)
  age : Nat := 40
  kids : Nat := 0           -- dependent children for art. 16 (and the 2026 rates)
  interest : Int := 0
  dividends : Int := 0
  rent : Int := 0           -- gross rent
  gains : Int := 0
  substantial : Bool := false   -- art. 42: holding ≥ 0.5 %
  art5G : Bool := false         -- art. 5Γ: 50 % of wage income exempt (relocated worker, 7 years)
  cardSpent : Option Int := none -- art. 15 par. 6 card spending (cents); none = requirement met
  presumedMin : Int := 0        -- art. 28Α minimum (cents; 0 = not applied)
  publicSector : Bool := false  -- wages from the public sector (art. 43Α in 2022, art. 72 par. 74)
  voluntaryPension : Int := 0   -- art. 14 par. 1 (ε): the employee's own pension insurance contributions (cents)
  donations : Int := 0          -- art. 19 par. 1: donations to the recognised bodies (cents)
  deriving Repr, Inhabited

structure Calc where
  efka : Int := 0
  employeeContributionsDeducted : Int := 0 -- art.14(1)(δ): actual supplied deduction, separate from assessed SSC
  pensionResource : Int := 0 -- ν.4387/2016 art.20: separately identified employee resource
  pensionTaxable : Int := 0 -- ΚΦΕ art. 14(1)(δ): pension after statutory insurance deductions
  wageTaxable : Int := 0     -- wages − EFKA (− the art. 5Γ half)
  exempt5G : Int := 0
  business : Int := 0        -- profit after the art. 28Α minimum
  scaleBase : Int := 0       -- art. 15 base: wages + pensions + business
  taxScale : Int := 0        -- art. 15 tax (cents)
  wageShareTax : Int := 0    -- the part of it on wages and pensions (art. 29 par. 1)
  creditFull : Int := 0      -- art. 16 amount after the taper
  creditUsed : Int := 0
  mainTax : Int := 0
  cardPenalty : Int := 0
  rentTax : Int := 0
  divTax : Int := 0
  intTax : Int := 0
  gainTax : Int := 0
  solidarity : Int := 0      -- art. 43Α special solidarity contribution (2022: pensions, public wages)
  deriving Repr, Inhabited

def Calc.incomeTax (k : Calc) : Int := k.mainTax + k.rentTax + k.divTax + k.intTax + k.gainTax

/-- Rent after the 5 % deduction of art. 39. -/
def rentNet (rent : Int) : Int := rent - divR .down (rent * rentDeduction) BP

/-- Business profit after ΚΦΕ art. 28Α: not below the presumed minimum (capped at 50,000 €). -/
def businessAfterMin (profit presumed : Int) : Int :=
  if presumed > 0 then max profit (min presumedCap presumed) else profit

/-- ΚΦΕ art. 29 par. 1 (2025 wording, codif. fn 223): profits "φορολογούνται με την κλίμακα της παραγράφου 1 του
άρθρου 15, αφού προστεθούν σε τυχόν εισοδήματα από μισθούς και συντάξεις. Για τα κέρδη από επιχειρηματική
δραστηριότητα δεν εφαρμόζονται οι μειώσεις του άρθρου 16": the reduction is capped by the scale tax in proportion
to the wage and pension income (the εκκαθαριστικό's pro-rata split). -/
def wageShare (tax base wp : Int) : Int := if base ≤ 0 then 0 else divR .down (tax * wp) base

def personCalc (year : Nat) (p : Person) (oecd : Bool := false) (es : Bool := false) (em : Bool := false) : Calc :=
  -- ν.4387/2016 art.38(1), replaced by ν.4670/2020 art.34: «επί των πάσης φύσεως αποδοχών».
  let e := efkaAmount year (p.wages + pos p.insurableInKind) oecd es em
  -- ΚΦΕ art.14(1)(δ): «οι κρατήσεις υπέρ των ασφαλιστικών ταμείων, οι οποίες επιβάλλονται με νόμο».
  -- Held official codification06.04.2026, SHA256167f10cf4bf77f297d3dc9736a090c3a1c0d922cd617985478a30edc78441f39;
  -- documented actual compulsory deductions take precedence over the ordinary-payroll estimate in both2025/2026.
  let eDeduct := pos (p.employeeContributionsPaid.getD e)
  -- ν.4387/2016 art.20(3)(a),(4), ν.5078/2023 art.114: charge separately from ordinary contributions.
  let resource := pensionResource year p.wages p.pension p.pensionResourceExempt p.pensionNoSupplementary
  -- ν. 4387/2016 art. 44(a): «συνταξιούχων καθορίζεται σε ποσοστό 6%, και υπολογίζεται επί του καταβαλλόμενου ποσού κύριας σύνταξης»; no pensioner solidarity amount is supplied.
  let pensionHealth := divR .halfUp (pos p.pension * 600) BP
  -- ΚΦΕ art. 14(1)(δ): «οι κρατήσεις υπέρ των ασφαλιστικών ταμείων, οι οποίες επιβάλλονται με νόμο» are excluded from wage and pension income.
  let pensionNet := pos (p.pension - pensionHealth)
  -- ΚΦΕ arts.13(2),14(1)(δ): include the car value; deduct only legally imposed contributions, not EFKA on synthetic cash wages.
  -- ΚΦΕ art. 14(1)(ε) (ν. 5078/2023 art. 106, ΦΕΚ Α΄ 211): «οι ασφαλιστικές εισφορές για συνταξιοδοτικές παροχές που
  -- καταβάλλει ο εργαζόμενος ... οι οποίες δεν υπερβαίνουν το είκοσι τοις εκατό (20%) του ακαθάριστου εισοδήματος
  -- του εργαζομένου από μισθωτή εργασία» are left out of employment income (from 2024).
  let volPen := if year ≥ 2024 then min (pos p.voluntaryPension) (divR .down (pos (p.wages + pos p.wageBenefit) * 2000) BP) else 0
  let wt0 := pos (p.wages + pos p.wageBenefit - eDeduct - volPen) -- arts.13(2),14(1)(δ): deduction against total wage income, including benefit
  let ex := if p.art5G then divR .down wt0 2 else 0
  let wt := wt0 - ex
  -- ΚΦΕ art. 28Β, ν. 5073/2023 arts. 16, 59(3), tax years 2023+: «μειώνεται κατά ποσό που αντιστοιχεί στο εισόδημα ... από τη μισθωτή εργασία, τη σύνταξη».
  -- Net statutory-income bases under art. 14(1)(δ); art. 5Γ exempts tax on income, so its wage portion remains in the art. 28Β offset.
  let minimum := if year ≥ 2023 then pos (min presumedCap p.presumedMin - wt0 - pensionNet) else 0
  let bus := businessAfterMin p.selfEmp minimum
  let base := pos (wt + pensionNet) + pos bus  -- ΚΦΕ art. 27(1): «η ζημία αυτή μεταφέρεται για να συμψηφισθεί με τα επιχειρηματικά κέρδη διαδοχικά στα επόμενα πέντε (5) φορολογικά έτη».
  let sch := scaleFor year p.kids p.age
  let t := sch.tax Rule.unitHalfUp base
  let wp := wt + pensionNet
  let ws := wageShare t base wp
  let cr := if wp > 0 then (creditTaper year p.kids em).amount wp else 0  -- ν. 5045/2023 arts. 43, 72(5): statutory start 2024; em selects the existing 2023 convention.
  let allocated := min t (min cr ws)  -- ΚΦΕ art. 16(1): «η μείωση του φόρου περιορίζεται στο ποσό του αναλογούντος φόρου».
  -- ΚΦΕ arts.15,16(1)-(2): subtract the exact proportional credit before the existing final half-up cent rounding.
  -- Art.16(2): «μειώνεται κατά είκοσι (20) ευρώ ανά χίλια (1.000) ευρώ» above12,000; no intermediate cent truncation.
  -- Wage/pension-only assessment; the art.29 mixed-business allocation above is unchanged.
  let netMain := if wp > 0 && wp == base then
    let taper := creditTaper year p.kids em
    let creditNum := max (taper.floor * taper.den) (taper.full * taper.den - taper.num * pos (wp - taper.start))
    divR .halfUp (pos (sch.ticks base * taper.den - creditNum * BP)) (BP * taper.den)
    else t - allocated
  -- Balance the displayed cent amounts to the final rounded assessment.
  let used := t - netMain
  let real := wt0 + pensionNet + pos p.selfEmp
  let pen := match p.cardSpent with
    | none => 0
    | some s => divR .halfUp (cardPenaltyRate * pos (min cardCap (divR .down (real * cardShare) BP) - s)) BP
  { efka := e + pensionHealth + resource, employeeContributionsDeducted := eDeduct, pensionResource := resource, pensionTaxable := pensionNet, wageTaxable := wt, exempt5G := ex, business := bus, scaleBase := base, taxScale := t,
    wageShareTax := ws, creditFull := cr, creditUsed := used,
    -- ΚΦΕ art. 19(1) (codification of 6.4.2026): «Το ποσό του φόρου μειώνεται κατά είκοσι τοις εκατό (20%) επί των
    -- ποσών δωρεών ... εφόσον οι δωρεές υπερβαίνουν ... το ποσό των εκατό (100) ευρώ. Το συνολικό ποσό των δωρεών
    -- δεν μπορεί να υπερβαίνει το πέντε τοις εκατό (5%) του φορολογητέου εισοδήματος.» (the 40 % rate for
    -- foundations and registered civil-society bodies paid through a bank account is not applied: no input states it)
    mainTax := t - used - (if pos p.donations > eur 100 then
      min (t - used) (divR .halfUp (min (pos p.donations) (divR .down (base * 500) BP) * 2000) BP) else 0),
    cardPenalty := pen,
    rentTax := (rentScale year).tax Rule.unitHalfUp (rentNet p.rent),
    -- ΚΦΕ art. 40 par. 1, 2 (as in GRTax/Calc.lean; OWN5, 29 Nov 2026, LR7 REVIEW 712a0c463f46): a negative dividend or
    -- interest amount gives no tax and no offset against the scale tax.
    divTax := divR .halfUp (pos p.dividends * dividendRate) BP,
    intTax := divR .halfUp (pos p.interest * interestRate) BP,
    gainTax := if p.substantial then divR .halfUp (p.gains * gainRate) BP else 0,
    solidarity := solidarity year ((if p.publicSector then wt else 0) + pensionNet) }

/-- Income counted for the child benefit: income before tax after contributions (art. 214 par. 3). -/
def benefitIncome (p : Person) (k : Calc) : Int :=
  pos (k.wageTaxable + k.pensionTaxable + k.business) + k.exempt5G + p.interest + p.dividends + rentNet p.rent + p.gains

/-- The household's child benefit: `parents` is 1 for a lone parent (or an unmarried parent claiming alone),
2 for spouses / partners. -/
def childBenefit (parents : Nat) (kids : Nat) (famIncome : Int) : Int :=
  if kids = 0 then 0 else
  let q := scaleQuarters parents kids
  childBenefitAnnual (divR .down (famIncome * 4) q) kids

-- ΚΦΕ art. 28Β: pension offsets the supplied floor; diagnostic amounts are not annual wage constants.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (personCalc 2026 { pension := eur 15000, selfEmp := eur 1000, presumedMin := eur 14000 }).business == eur 1000
#guard (personCalc 2026 { pension := eur 10000, selfEmp := eur 1000, presumedMin := eur 14000 }).business == eur 4600
#guard (personCalc 2026 { pension := eur 20000, selfEmp := eur 1000, presumedMin := eur 60000 }).business == eur 31200

end GRTax26
