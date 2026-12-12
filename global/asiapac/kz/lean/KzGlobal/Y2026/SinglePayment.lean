import KzGlobal.Y2026.Social
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Kazakhstan 2026: the single payment of small businesses (Tax Code 2025 arts. 820-823) and OSMS

Held Russian text global/y2026/workB/fetch/kz/tc2025.html.txt (Adilet, Налоговый кодекс РК 2025, in force 2026):
* ст. 820 п. 2: tax agents for this chapter are individual entrepreneurs and legal persons "являющиеся субъектами микро- и
  малого, среднего предпринимательства, которые выбрали исполнение обязательств по исчислению, удержанию и перечислению
  индивидуального подоходного налога в составе единого платежа" if they apply the special regimes of chapters 78 and 79,
  produce (and process) agricultural or aquaculture products, or are agricultural cooperatives (ст. 16);
* п. 3: the single payment includes IIT withheld at source, ОПВ and ОПВР, social contributions and the OSMS contributions
  and payments (взносы и отчисления на обязательное социальное медицинское страхование);
* ст. 821: the object is the employee's income (ст. 426); ст. 822 п. 1: "с 1 января 2026 года – 24,8 процента"; п. 2: the
  IIT share "от ставки единого платежа" is 7,3 percent in 2026 (7,0 in 2027, 6,9 in 2028: about 1,81 % of income each
  year, so the share is a share of the payment, not points of income).
The OSMS Law art. 27 п. 2-1 sends these employers' OSMS contributions to Tax Code art. 820 п. 2 (Russian text); the Kazakh
text's "802" (ст. 802 is the excess profit tax base) is not followed.

Inputs (company): `kzSinglePayment` (the election), `kzSinglePaymentBasis` specialRegime | agriculture | agriCooperative
(default specialRegime), `kzSme` (default true). Elected: the single payment on `payroll` replaces the separate 2026
employer contributions (ОПВР, СО, ОСМС); absent: every line unchanged.
-/

namespace KzGlobal.Y2026.SinglePayment
open TaxKernel TaxKernel.Global

def cj (g : CanonGlobal) : Lean.Json :=
  match g.raw.getObjVal? TaxKernel.K.«company».name with
  | .ok j => j
  | .error _ => Lean.Json.mkObj []

def elected (g : CanonGlobal) : Bool :=
  g.entity == .company && (TaxKernel.K.«kzSinglePayment».bool (cj g) || g.company.flags.contains "kzSinglePayment")

/-- ст. 820 п. 2. -/
def eligible (g : CanonGlobal) : Bool :=
  let b := TaxKernel.K.«kzSinglePaymentBasis».str (cj g) "specialRegime"
  TaxKernel.K.«kzSme».bool (cj g) true && (b == "specialRegime" || b == "agriculture" || b == "agriCooperative")

def on (g : CanonGlobal) : Bool := elected g && eligible g

/-- ст. 822 п. 1: 24,8 % of the employees' income. -/
def total (g : CanonGlobal) : Int := divR .halfUp (248 * pos g.company.payroll) 1000

/-- ст. 822 п. 2: 7,3 % of the payment is IIT. -/
def iitShare (g : CanonGlobal) : Int := divR .halfUp (73 * total g) 1000

def family : Family :=
  { name := "2200 единый платеж (ст. 820-823)", covers := [.pit, .sscEmployer],
    run := fun _ g _ => if !on g then [] else
      let t := total g
      let i := iitShare g
      [flatCharge .pit "Единый платеж: доля ИПН (7,3 % платежа)" i (event := "company payroll") (bearer := .withheld)
         (statute := "Налоговый кодекс 2025 ст. 820 п. 2-3, 821, 822 п. 1 (24,8 % с 1 января 2026 года), п. 2 (доля ИПН 7,3 процента)") (base := pos g.company.payroll),
       flatCharge .sscEmployer "Единый платеж: ОПВ, ОПВР, СО, ОСМС (92,7 % платежа)" (t - i) (event := "company payroll")
         (level := .social) (bearer := .employer)
         (statute := "Налоговый кодекс 2025 ст. 820 п. 3, 822 п. 1; Закон об ОСМС ст. 27 п. 2-1 (ссылка на ст. 820 п. 2 по русскому тексту)") (base := pos g.company.payroll)] }

/-- The 2026 employer-contribution family, silent for a company that pays the single payment. -/
def social26 : Family :=
  { KzGlobal.Y2026.Social.fam26 with
    run := fun a g p => if on g then [] else KzGlobal.Y2026.Social.fam26.run a g p }

def unsupported (g : CanonGlobal) : List String :=
  if elected g && !eligible g then
    ["2200 единый платеж not applied: ст. 820 п. 2 limits it to micro, small and medium businesses on the chapter 78-79 regimes, agricultural producers and agricultural cooperatives"]
  else if on g then
    ["2200 единый платеж: the split of the 92,7 % between ОПВ, ОПВР, СО and ОСМС is not set by ст. 822; one charge; social tax (3000) left as computed"]
  else []

-- payroll 36 000 000: 8 928 000, of which IIT 651 744
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard divR .halfUp (248 * 36000000) 1000 == 8928000
#guard divR .halfUp (73 * 8928000) 1000 == 651744

end KzGlobal.Y2026.SinglePayment
