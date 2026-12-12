import TaxKernel.World
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Comoros: IRPP on wages, Code général des impôts 2022 (Ministère des Finances, finances.gouv.km
"Comores-CGI-2022.pdf", Internet Archive copy 2022-10-22; `km/law/cgi2022.pdf`), tax year 2025

* art. 57: base = "montant brut des traitements, indemnités, émoluments, salaires, pensions et rentes viagères ainsi que
  de tous les avantages en nature ou en argent".
* art. 59: deduct "a) Les retenues ... en vue de la constitution des pensions ou au titre de la sécurité sociale. b) Les
  versements effectués personnellement par le salarié ... En aucun cas, le total des sommes admises en déduction en vertu
  des dispositions des alinéas a et b ci-dessus ne peut excéder 6 % du montant brut des appointements. c) ... La
  déduction ... des frais professionnels est fixée forfaitairement à 30 % revenu brut après défalcation des retenues
  ou versements visés aux alinéas a et b".
* art. 97: "barème unique progressif : 5 % sur la fraction du revenu compris entre 150.001 et 500.000 FC ; 10 % ...
  entre 500.001 et 1.000.000 FC ; 15 % ... entre 1.000.001 et 1.500.000 FC ; 20 % ... entre 1.500.001 et 2.500.000 FC ;
  25 % ... entre 2.500.001 et 3.500.000 FC ; 30 % sur la fraction du revenu compris entre 3.500.000 FC et plus."
The official CGI 2023 edition and initial 2025 Finance Act were later reviewed; any separate
2025 amending Act and its operative provisions remain unverified. The 2024 finance law (Loi n° 23-019/AU, promulgated by décret
n° 23-134/PR; archived finances.gouv.km copy, scanned) is OCR-checked for art. 59/97 changes (PROGRESS.md). Access B.
Employee social contributions: rate not reached; optional input `socialEmployee` (annual household total; deducted
within the 6 % cap).
-/

namespace KmTax
open TaxKernel

def pct (bp x : Int) : Int := divR .halfUp (x * bp) 10000

/-- art. 97. -/
def sched : Schedule := Schedule.ofList [(0, 0), (150000, 500), (500000, 1000), (1000000, 1500), (1500000, 2000), (2500000, 2500), (3500000, 3000)]

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide
def socCap : Int := 600      -- art. 59 (6 % of gross)
def frais : Int := 3000      -- art. 59 c)

def person (w soc : Int) : Int × Int :=
  let g := pos w
  let s := min (pos soc) (pct socCap g)
  let afterSoc := pos (g - s)
  let taxable := pos (afterSoc - pct frais afterSoc)
  (taxable, sched.tax Rule.unitDown taxable)

/-- Code général des impôts, édition 2023 (Ministère de la Justice, justice.gouv.km, comores-cgi-2023.pdf).
Art. 44 2): « Le revenu global net correspond à la somme des revenus nets catégoriels ci-après : les traitements, salaires,
pensions, et rentes viagères ; les revenus de valeurs mobilières ; les revenus fonciers ; les bénéfices des activités
artisanales, agricoles, industrielles et commerciales ; les bénéfices des professions non commerciales et assimilées »;
art. 62: « Les dividendes sont soumis à l'impôt au titre des valeurs mobilières »; art. 73: the tax on revenus de valeurs
mobilières paid by an individual « s'impute sur le montant » of the income tax (the art. 109 withholding is a credit).
Art. 97: one scale on that income. Art. 98: for business and professional profits « l'impôt ainsi calculé ne peut être
inférieur à 1 % du chiffre d'affaires hors taxes » (5 % without a tax number: not modelled).
Arts. 89-90 (L.F.R. 2022): « La Taxe Professionnelle Unique (TPU) se substitue à l'impôt sur le revenu des contribuables
ayant un chiffre d'affaires inférieur ou égal à 20.000.000 KMF hors taxes »; art. 91: the TPU is one to four times the
patente. The turnover is the adult's `businessRevenue`, and at least the stated profit. Above 20 000 000 KMF the profit
(`selfEmployment`) joins the global income; at or below it the TPU applies and is not computed (the patente is not an input).
Returns (global taxable income, tax, TPU case). -/
def tpuLimit : Int := 20000000
def globalPerson (w soc se rev div : Int) : Int × Int × Bool :=
  let wt := (person w soc).1
  let turn := max (pos rev) (pos se)
  let ctrl := decide (turn > tpuLimit)
  let base := wt + (if ctrl then pos se else 0) + pos div
  let t := sched.tax Rule.unitDown base
  let tmin := if ctrl then pct 100 (pos rev) else 0
  (base, max t tmin, decide (se ≠ 0) && !ctrl)

/- Profit 30 000 000: 17 500 + 50 000 + 75 000 + 200 000 + 250 000 + 30 % x 26 500 000 = 8 542 500. Dividends 1 000 000
alone: 17 500 + 50 000 = 67 500. Profit 100 000 on a turnover of 50 000 000: the 1 % minimum, 500 000. Profit 5 000 000
(turnover not above 20 000 000): TPU, no income tax on it. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (globalPerson 0 0 30000000 0 0).2.1 = 8542500 ∧ (globalPerson 0 0 0 0 1000000).2.1 = 67500
#guard (globalPerson 0 0 100000 50000000 0).2.1 = 500000 ∧ (globalPerson 0 0 5000000 0 0) = (0, 0, true)
#guard (globalPerson 3000000 0 0 0 0).2.1 = (person 3000000 0).2

def out (c : Canon) : Out :=
  let soc := (c.int? "socialEmployee").getD 0
  let n := c.adults.length
  /- W5 review pass 2 (sweep P2-6): the household-total employee contribution is allotted to the adults in
  proportion to their wages (each person's own contribution is deducted from that person's income); it was halved, which
  gave a one-earner couple half its deduction. Halves only when nobody has wages. -/
  let socW : List Int := c.adults.map (fun a => pos a.wages)
  let wsumS := sumInts socW
  let socBy (x : Int) (i : Nat) : Int :=
    if n ≤ 1 then x else if wsumS = 0 then (if i = 0 then half1 x else half2 x)
    else if i = 0 then x - divR .down (x * socW.getD 1 0) wsumS else divR .down (x * socW.getD 1 0) wsumS
  let share (i : Nat) : Int := socBy soc i
  let raws := (TaxKernel.K.«adults».arr c.raw).toList
  let dv : Int := pos c.dividends
  let divShare (i : Nat) : Int := if n ≤ 1 then dv else if i = 0 then half1 dv else half2 dv
  let ps := (c.adults.zip (List.range n)).map fun (a, i) =>
    globalPerson (a.wages + a.pension) (share i) a.selfEmployment (TaxKernel.K.«businessRevenue».int (raws.getD i Lean.Json.null)) (divShare i)
  let tax := sumInts (ps.map (·.2.1))
  let unsup :=
    (if ps.any (·.2.2) then ["business turnover (businessRevenue, at least the profit) not above 20 000 000 KMF: the taxe professionnelle unique replaces the income tax (CGI arts. 89-91: one to four times the patente); the patente is not an input: not computed"] else []) ++
    (if (c.adults.map (·.selfEmployment)).any (· ≠ 0) && !(ps.any (·.2.2)) then ["business profit in the global income (CGI arts. 44, 97), not below 1 % of businessRevenue (art. 98); the 5 % minimum without a tax number not modelled"] else []) ++
    (if c.dividends ≠ 0 then ["dividends in the global income on the art. 97 scale (CGI arts. 44, 62; the art. 109 withholding is a credit, art. 73); split equally for a couple"] else []) ++
    (if c.interest ≠ 0 || c.rentalIncome ≠ 0 || c.capitalGains ≠ 0 then ["interest, rents and gains not modelled"] else []) ++
    (if soc = 0 then ["employee social contributions not modelled (rate not reached): give socialEmployee"] else [])
  Out.make c "KM" "KMF" tax (employeeSocial := soc)
    (detail := [Out.d "taxableIncome" (sumInts (ps.map (·.1))), Out.d "irppWages" tax,
      Out.dStr "note" "IRPP on wages: gross less pension/social deductions (cap 6 %) less 30 % frais (art. 59), art. 97 bands 0/5/10/15/20/25/30 %; individual"])
    (unsupported := unsup ++ ["separate 2025 amending law: enactment and operative text unverified", "wages and pensions summed per person (art. 57)"])

def country : Country := { code := "KM", name := "Comoros (IRPP)", currency := "KMF", year := "2025", compute := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide

/- Hand-computed: 3 000 000 FC gross: taxable 2 100 000; 17 500 + 50 000 + 75 000 + 20 % x 600 000 = 262 500. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (person 3000000 0).2 = 262500

end KmTax
