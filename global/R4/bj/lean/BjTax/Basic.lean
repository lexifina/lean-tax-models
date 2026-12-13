import BjTax.Params
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Benin 2025: impôt sur les traitements et salaires (ITS) with the ORTB levy, IRCM, IRF

The ITS (arts. 119-129) is withheld monthly on gross pay with no family allowance of any kind: the 2021 code has no
charges-de-famille reduction (a feature: the household's size never changes the ITS). The year is twelve equal months;
the ORTB levy is added in March (1 000 F) and June (3 000 F, waived when the month's pay is within the first band).
Pension tax treatment is not modelled; CGI art. 472(2) requires declarations for specified foreign or diplomatic/international payers.
W5 pattern A (2026-11-20): the
employee CNSS pension contribution, 3,6 % of all remuneration, is reported (`employeeSocial`) and not deducted: the
ITS base is the gross pay (art. 122 1): "Le salaire mensuel imposable inclut les montants bruts ..."; arts. 120 and
124 exclude no employee contribution). Source: the CNSS page "Procédure de recouvrement des cotisations" (cnss.bj,
fetched 2026-11-20; official secondary: the décret fixing the rates under the Code de sécurité sociale 2003 art. 24 2)
was not reached): "L'assiette de cotisation est l'ensemble des rémunérations perçues par le travailleur ... Pension :
10 % dont : 6.4 % à la charge de l'employeur 3.6 % à la charge du salarié". No ceiling. `"w5Contrib": false` restores
the pre-W5 model.
-/

namespace BjTax
open TaxKernel

def months : List Int := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
def monthOf (annual : Int) (m : Int) : Int := annual * m / 12 - annual * (m - 1) / 12

def monthTax (g : Int) : Int := divR .down (monthly.ticks (pos g)) BP

/-- Art. 125 2): the ORTB levy of month `m` on pay `g` (only when pay is due that month). -/
def ortb (m g : Int) : Int :=
  if g ≤ 0 then 0 else if m == 3 then ortbMarch else if m == 6 then (if g ≤ firstBand then 0 else ortbJune) else 0

def itsYear (w : Int) : Int := sumInts (months.map fun m => monthTax (monthOf w m))

/-- W5 pattern A: CNSS pension, salarié 3,6 % of all remuneration (CNSS page), no ceiling. -/
def cnssSalBp : Int := 360
/-- Loi 98-019, art. 25: « précomptée sur la rémunération de celui-ci lors de chaque paie ».
    Pay is monthly here; downward whole-franc rounding is a model convention. -/
def cnssYear (w : Int) : Int :=
  sumInts (months.map fun month => divR .down (pos (monthOf w month) * cnssSalBp) BP)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard 640 + cnssSalBp = 1000 ∧ cnssYear 1000000 = 35992
def ortbYear (w : Int) : Int := sumInts (months.map fun m => ortb m (monthOf w m))

/-- CGI art. 125: the ITS scale is monthly, on the pay of each month. `adults[].monthsPaid` = n (1 to 11) says the
year's wages are paid in the first n months of the year (January to month n) in equal parts and nothing afterwards;
absent or 12: twelve equal months, as before. -/
def monthOfN (annual : Int) (n : Int) (m : Int) : Int := if m > n then 0 else annual * m / n - annual * (m - 1) / n
def itsYearN (w n : Int) : Int := sumInts (months.map fun m => monthTax (monthOfN w n m))
def cnssYearN (w n : Int) : Int := sumInts (months.map fun month => divR .down (pos (monthOfN w n month) * cnssSalBp) BP)
def ortbYearN (w n : Int) : Int := sumInts (months.map fun m => ortb m (monthOfN w n m))
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard itsYearN 3000000 12 = itsYear 3000000 ∧ ortbYearN 3000000 12 = ortbYear 3000000 ∧ cnssYearN 3000000 12 = cnssYear 3000000

def out (c : HouseholdLine) : Out :=
  let ws : List (Int × Int) := c.adults.zipIdx.map fun (a, i) =>
    let n := intField ((TaxKernel.K.«adults».arr c.raw)[i]?.getD Lean.Json.null) "monthsPaid" 12
    (a.wages, if n < 1 || n > 12 then 12 else n)
  let w5 := (c.bool? "w5Contrib").getD true
  let es := if w5 then sumInts (ws.map fun (w, n) => cnssYearN w n) else 0
  let its := sumInts (ws.map fun (w, n) => itsYearN w n)
  let levy := sumInts (ws.map fun (w, n) => ortbYearN w n)
  let ircm := divR .down (pos c.dividends * dividendRate + pos c.interest * interestRate + pos c.capitalGains * shareGainRate) BP -- art. 86 1): 5 % on share gains of individuals
  let irf := if c.rentalIncome > 0 then divR .down (c.rentalIncome * irfRate) BP + irfOrtb else 0
  let unsup :=
    ["lois de finances 2024 and 2025 not reached: amounts are the CGI 2023 edition's",
     (if w5 then "employeeSocial: CNSS salarié 3,6 % (CNSS page, official secondary), not deducted from the ITS (art. 122)" else "employeeSocial: CNSS employee contribution not modelled (rate not read)")] ++
    (if c.adults.any (·.pension != 0) then ["pension: tax treatment not modelled; CGI art. 472(2) requires declarations by Benin-domiciled recipients for specified foreign or diplomatic/international payers"] else []) ++
    (if c.capitalGains != 0 then ["capitalGains: taken as net gains on disposals of shares by an individual, IRCM 5 % (arts. 68 3), 83 7), 86 1))"] else []) ++
    (if c.adults.any (·.selfEmployment != 0) then ["selfEmployment: taxe professionnelle synthétique / IBA charged in the global families (arts. 63, 64, 178, 183), not in this line"] else [])
  Out.make c "BJ" "XOF" (its + ircm + irf) (surtaxes := [("ORTB", levy)]) (employeeSocial := es)
    (detail := [Out.d "cnssEmployee" es, Out.d "its" its, Out.d "ortb" levy, Out.d "ircm" ircm, Out.d "irf" irf,
                Out.d "taxableIncome" (sumInts (ws.map fun (w, _) => pos w)),
                Out.dStr "note" "CGI 2021-15 (édition 2023): monthly ITS on gross pay art. 125 (0/10/15/19/30 %), ORTB 1 000 + 3 000; IRCM 10 % / 15 %; IRF 12 % + 4 000"])
    (unsupported := unsup)

def country : Country :=
  { code := "BJ", name := "Benin (ITS, ORTB, IRCM, IRF)", currency := "XOF", year := "2025", compute := out }

end BjTax
