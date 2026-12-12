import TaxKernel
import EeTax.Params
import EeTax.Model
import EeTax.Withholding
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Estonia 2025: the household (canonical contract) and the exe's output

Individual assessment (no joint return in 2025: the spouse exemption § 23^4 and the joint declaration of the unused
exemption were repealed from 1.1.2024, TuMS § 61(71) "kuni 2024. aasta 1. jaanuarini kehtinud … §-de 23^1, 23^4
ja 25"). Investment income, gifts and III-pillar payments of a couple are split half/half (`half1`/`half2`).
`dividends` = dividends from Estonian companies, on which the company paid 22/78 (reported in detail, not in
`incomeTax`: the individual owes nothing, § 12(2)). `rentalIncome` = residential rent (§ 39^1 20 % deduction).
Amounts in and out in whole euros; everything inside in cents.
-/

namespace EeTax
open TaxKernel Lean

def cents (e : Int) : Int := e * 100
def euros (c : Int) : Int := divR .halfUp c 100

/-- Family benefits a year (PHS §§ 17, 19, 21), cents. -/
def familyBenefits (y : Nat) (n : Nat) (singleUnrecorded : Bool) : Int :=
  let ca := (List.range n).foldl (fun acc i => acc + (if i < 2 then childAllowance12For y else childAllowance3)) 0
  let lf := if n ≥ 7 then largeFamily7For y else if n ≥ 3 then largeFamily3to6For y else 0
  let sp := if singleUnrecorded then singleParentFor y * n else 0
  12 * (ca + lf + sp)

/-- KoPS § 66(1) ("Kohustusliku kogumispensioni makset ei pea tasuma isikud, kes on sündinud enne 1983. aasta
1. jaanuari") and § 7(3) ("Makse tasumise kohustus tekib kohustatud isiku 18-aastaseks saamisele järgneva aasta
1. jaanuaril"): without an explicit `pillar2Rate` input, the 2 % statutory obligation (§ 9(1)) applies to adults
aged at least 19 at year-end who were born in 1983 or later (`c.year ≥ a.age + 1983`). -/
def defaultP2For (year age : Nat) : Int :=
  if age ≥ 19 && year ≥ age + 1983 then pillar2Default else 0

def optBoolField (j : Json) (k : String) : Option Bool :=
  match j.getObjValAs? Bool k with
  | .ok b => some b
  | .error _ => none

def adultIns (c : Canon) (p2Opt : Option Int) (paYears : Nat) (board : Bool) : List PIn :=
  let n := c.adults.length
  let sh (x : Int) (i : Nat) : Int := if n ≤ 1 then cents x else if i = 0 then cents (half1 x) else cents (half2 x)
  (c.adults.zipIdx).map fun (a, i) =>
    let p2r := match p2Opt with | some r => r | none => defaultP2For c.year a.age
    let rawAdult := (TaxKernel.K.«adults».arr c.raw)[i]?.getD Json.null
    { pensionAge := a.age ≥ paYears, boardMember := board, wages := cents a.wages, business := cents a.selfEmployment,
      fieFullYearStatePensioner := optBoolField rawAdult TaxKernel.K.«fieFullYearStatePensioner».name,
      fieReducedWorkAbility := TaxKernel.K.«fieReducedWorkAbility».bool rawAdult,
      -- Sotsiaalmaksuseadus § 2 (7): the trader's yearly minimum is met as far as "tööandja ... poolt tema eest ja
      -- ettevõtlusest saadud tulu alusel makstav sotsiaalmaksu summa kokku on vähemalt võrdne sellelt summalt arvutatud
      -- maksusummaga". From the 2026 key, when the key is not stated, the social tax the line itself charges the
      -- employer on this person's wages (33 % of the pay, at least of 12 x the monthly rate of 886 euros) is counted.
      fieCreditableSocialTaxPaidCents :=
        (if (rawAdult.getObjVal? TaxKernel.K.«fieCreditableSocialTaxPaidCents».name).isOk || c.year < 2026 || a.wages ≤ 0
          then TaxKernel.K.«fieCreditableSocialTaxPaidCents».int rawAdult
          else 33 * max (cents a.wages) 1063200 / 100),
      pension := cents a.pension, interest := sh c.interest i, gains := sh c.capitalGains i,
      rent := max 0 (sh c.rentalIncome i), -- TuMS § 16 (1): tax is charged on rent received; a negative figure is not a deduction from other income
      dividendsEE := sh c.dividends i, gifts := sh c.charitable i,
      pillar3 := sh c.pensionContributions i, p2Rate := p2r, year2026 := c.year ≥ 2026, year := c.year }

/-- § 23^1, § 23^4 and § 28^2(1^1) (2022-2023 only): the extra exemptions, set on each adult. The child exemption
(1848 euro for the second child aged up to 17, 3048 for each further one) goes first to the parent with the larger
§ 23(3) income (the first on a tie), and for a married couple any unused part above that parent's remaining taxable
income transfers to the spouse under § 28^2(1^1) ("kui §-s 23^1 nimetatud mahaarvamine ületab maksumaksja
maksustatavat tulu, võib mahaarvamiste kasutamata jääva osa ... oma maksustatavast tulust maha arvata maksumaksja
abikaasa"). The spouse exemption (married couples): 2160 euro less the spouse's income, if the couple's income is at
most 50 400 euro, and not more than 50 400 less the couple's § 12 gross taxable income (`incomeTaxable`, § 23^4(3)
"50 400 euro ja abikaasade kogu maksustatava tulu vahe"). -/
def withExtras (c : Canon) (ins : List PIn) : List PIn :=
  if !(hasFamilyExemptions c.year) then ins else
  let o := ins.map person
  let tulu := o.map (·.tulu)
  let k := (c.children.filter (·.age ≤ 17)).length
  let kidEx : Int := if k ≥ 2 then childExtra2 + childExtra3 * ((k - 2 : Nat) : Int) else 0
  let t0 := tulu.getD 0 0
  let t1 := tulu.getD 1 0
  let holder : Nat := if ins.length = 2 && t1 > t0 then 1 else 0
  let married := c.married && ins.length = 2
  let tot := t0 + t1
  let grossTaxableTot := (o.map (·.incomeTaxable)).foldl (· + ·) 0
  let spouseEx (other : Int) : Int :=
    if married && tot ≤ spouseCap then min (pos (spouseExtra - pos other)) (pos (spouseCap - grossTaxableTot)) else 0
  let kidUnused := if married then pos (kidEx - (o.map (·.taxable)).getD holder 0) else 0
  (ins.zipIdx).map fun (p, i) =>
    let sx := spouseEx (if i = 0 then t1 else t0)
    let kx := if i == holder then kidEx else kidUnused
    { p with extraEx := kx + sx }

def pjson (o : POut) : Json :=
  Json.mkObj [("tulu_c", toJson o.tulu), ("exemption_c", toJson o.exemption), ("ui_c", toJson o.ui),
    ("pillar2_c", toJson o.p2), ("fieSocialTax_c", toJson o.fieSocial), ("deductionsGifts_c", toJson o.dedGifts),
    ("deductionsPillar3_c", toJson o.dedP3), ("taxable_c", toJson o.taxable), ("tax_c", toJson o.tax)]

def sumBy (l : List POut) (f : POut → Int) : Int := l.foldl (fun a o => a + f o) 0

/-- Optional input `monthlyWages`: the first adult's twelve monthly wage payments (euros) from the payer holding
the exemption application (§ 42(1)-(2)); the output then shows the withholding, the annual tax on those wages alone
and the settlement on the return (refund > 0, bill < 0). -/
def monthlyList (c : Canon) : Option (List Int) :=
  match c.raw.getObjVal? TaxKernel.K.«monthlyWages».name with
  | .ok (.arr a) => some (a.toList.filterMap fun j => match j.getInt? with | .ok i => some i | _ => none)
  | _ => none

def out (c : Canon) : Out :=
  let p2Opt := c.int? "pillar2Rate"
  let paYears := ((c.int? "pensionAgeYears").getD (pensionAgeYears : Int)).toNat
  let board := (c.bool? "boardMember").getD false
  let ins := withExtras c (adultIns c p2Opt paYears board)
  let outs := ins.map person
  let p2rate := match ins.head? with | some p => p.p2Rate | none => p2Opt.getD pillar2Default
  let oecd := (withExtras c (adultIns c (some 0) paYears board)).map person      -- the OECD convention: no II-pillar member (F1)
  let tax := sumBy outs (·.tax)
  let soc := sumBy outs POut.social
  let nKids := c.childrenUnder childAgeLimit
  let single := c.adults.length == 1
  let unrec := single && (c.bool? "otherParentUnrecorded").getD false
  let ben := familyBenefits c.year nKids unrec
  let spIfElig := if single then 12 * singleParentFor c.year * nKids else 0
  let cit := citOnDividend (cents c.dividends)
  -- withholding: wages paid evenly over 12 months by one payer holding the exemption application
  let wh := (ins.zip outs).foldl (fun acc (p, _) => acc + (if p.pensionAge then 0 else evenWithheld p.p2Rate p.wages)) 0
  Out.make c "EE" "EUR" (euros tax) (employeeSocial := euros soc) (benefits := euros ben)
    (detail := [Out.d "taxableIncome" (euros (sumBy outs (·.taxable))),
      Out.d "taxBeforeCredits" (euros tax),
      Out.d "basicExemption" (euros (sumBy outs (·.exemption))),
      ("persons", Json.arr (outs.map pjson).toArray),
      Out.d "companyCITonDividends" (euros cit),
      Out.d "singleParentAllowanceIfEligible" (euros spIfElig),
      Out.d "withheldEvenMonthlyWages" (euros wh),
      Out.d "oecdNoPillar2_incomeTax" (euros (sumBy oecd (·.tax))),
      Out.d "oecdNoPillar2_taxable" (euros (sumBy oecd (·.taxable))),
      Out.d "oecdNoPillar2_employeeSocial" (euros (sumBy oecd POut.social)),
      Out.d "monthlySettlement" (match monthlyList c with
        | some ws => euros (yearSettlement p2rate (ws.map cents)) | none => 0),
      Out.d "monthlyWithheld" (match monthlyList c with
        | some ws => euros (yearWithheld true p2rate (ws.map cents)) | none => 0),
      Out.dStr "pillar2" s!"{p2rate} bp of wages (KoPS § 9; input pillar2Rate)",
      Out.dStr "note" "amounts computed in cents; dividends = Estonian dividends after the company's 22/78 CIT (companyCITonDividends), counted in the § 23(3) hump income; rentalIncome = residential rent less 20 % (§ 39^1)"])
    (unsupported := ["single-parent child allowance (PHS § 19) only with otherParentUnrecorded=true",
      "elatis/maintenance, vanemahüvitis (parental benefit), housing and subsistence benefits not modelled",
      "foreign income and credits (§ 45), investment-account deferral (§ 17^2) and capital losses not modelled",
      "pension age taken as age ≥ 65 (RPKS § 7: 64 y 9 m for those born 1961)"]
      ++ (if c.year ≤ 2024 then ["years 2022-2024: the pension-age exemption, the FIE minimum/maximum social-tax "
        ++ "bases and the withholding detail use the 2025 amounts"] else []))

def country : Country := { code := "EE", name := "Estonia", currency := "EUR", year := "2025", compute := out }

end EeTax
