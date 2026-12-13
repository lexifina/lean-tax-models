import TaxKernel.World
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Central African Republic: IRPP on wages, Code général des impôts 2017 "Edition officielle mise à jour 2023/DGID"
(finances.gouv.cf, `cf/law/cgi2023.pdf`), tax year 2025

* art. 36: base = "montant net des traitements, indemnités et émoluments, salaires, pensions et rentes viagères ainsi que
  de tous les avantages en argent et en nature".
* art. 38: "en déduisant du montant brut ... les frais strictement professionnels ... évalués à 30%".
* art. 39: "Sont également déductibles ... les allocations familiales ainsi que les cotisations versées à l'Etat, à la
  Caisse Nationale de Sécurité Sociale (CNSS) ...".
* art. 80: "toute fraction de revenu global net inférieur à 1000 F CFA, est négligée".
* art. 84: revenus des capitaux mobiliers "par application de 15% du montant brut des revenus distribués".
* art. 86: "barème annuel ... au revenu global net, c'est-à-dire déduction faite des cotisations sociales et des
  allocations familiales ainsi que de l'abattement pour frais professionnels fixé forfaitairement à 30%": "0- 378.0000 /
  378.001-1.680.000 / 1.680.001-3.360.000 / 3.360.001-5.040.000 / Superieur à 5.040.000 ; Taux 0% 8% 15% 28% 40%".
  The first limit is printed "378.0000" (sic); the next row starts at 378.001, so the limit is read as 378 000 (FINDINGS F2).
Loi de finances 2025 (finances.gouv.cf, scanned; OCR of pp. 1-60 `lf2025.ocr1-60.txt`): its fiscal articles 9-18 amend
CGI arts. 135 bis 4, 249, 275 bis, 344 and LPF arts. 4, 71, 88, 171, 226, 243: no wage-tax article. The 2024 finance
law was obtained from the finance ministry and partly reviewed: Loi 23.0014 du 28 décembre 2023,
https://finances.gouv.cf/sites/default/files/2024-03/Loi%20de%20Finances%202024.pdf,
SHA-256 738aafbbc084ace0a25989f0b02fb7a7751bc08128090873026bcf0a2f16f223. Article 3 states
"Sous réserve des dispositions de la présente Loi, continueront d'être opérées, pendant l'année 2024 ... la perception
des impôts"; other amending instruments remain unverified.
Employee CNSS contributions are fixed outside the CGI and were not reached: optional input `cnssEmployee` (annual
household total, deducted per art. 39), 0 by default. The CDS (arts. 237-243, 10 %) is an employer tax: not modelled.
-/

namespace CfTax
open TaxKernel

/-- CGI art. 35(8), official 2023 edition: "les pensions de retraites versées par le Trésor Public
centrafricain et l’Office Centrafricain de Sécurité Sociale" are exempt. Finance laws for 2025 and 2026
continue prior taxes subject to their provisions; further amendments remain unverified. Source: ministry CGI
https://finances.gouv.cf/sites/default/files/2023-05/CGI%20RCA%202017%20mise%20%C3%A0%20jour%202023.pdf
SHA-256 9a31a1c421ae4d66a4052333dcc2fae8d328dc468fb816ad9326c983b7a22331. -/
def pensionMode (j : Lean.Json) : String :=
  let typ := match j.getObjVal? TaxKernel.K.«pensionType».name with
    | .ok (.str s) => s
    | _ => ""
  let payer := match j.getObjVal? TaxKernel.K.«pensionPayer».name with
    | .ok (.str s) => s
    | _ => ""
  if typ == "retirement" && (payer == "cfTreasury" || payer == "cfSocialSecurity") then "exempt"
  else if typ == "" then "default"
  else if typ == "retirement" && payer == "other" then "general"
  else "unsupported"

def pct (bp x : Int) : Int := divR .halfUp (x * bp) 10000

/-- art. 86. -/
def sched : Schedule := Schedule.ofList [(0, 0), (378000, 800), (1680000, 1500), (3360000, 2800), (5040000, 4000)]

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide
def fraisRate : Int := 3000   -- art. 38
def rcmRate : Int := 1500     -- art. 84

structure Person where
  frais : Int
  taxable : Int
  tax : Int
  deriving Repr

def person (w pension soc : Int) : Person :=
  let g := pos w + pos pension
  let frais := pct fraisRate g
  let taxable := toMultiple .down 1000 (pos (g - frais - soc))   -- art. 80
  { frais := frais, taxable := taxable, tax := sched.tax Rule.unitDown taxable }

/-- An individual business (CGI, édition officielle 2023). Art. 215: a turnover up to 30 000 000 F: impôt global
unique in place of the income tax; art. 225: 8 % of the turnover (rounded down to the thousand) up to 10 000 000 F,
10 % from 10 000 001 to 30 000 000 F. Above: art. 81, 30 % of the net profit, not below the art. 82 minimum of 1,85 %
of the turnover (rounded down to the thousand) nor below 1 850 000 F (agricultural rates 20 % / 0,3 % / 300 000 F
not read). Turnover: the adult's `businessRevenue`, else the profit itself. -/
def businessTax (profit rev : Int) : Int :=
  if profit ≤ 0 && rev ≤ 0 then 0 else
  let t := if rev > 0 then max rev profit else pos profit
  let tk := toMultiple .down 1000 t
  if t ≤ 30000000 then (if t ≤ 10000000 then tk * 8 / 100 else tk * 10 / 100)
  else max (pos profit * 30 / 100) (max (tk * 185 / 10000) 1850000)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard businessTax 12600000 40000000 = 3780000 ∧ businessTax 4620000 40000000 = 1850000 ∧ businessTax 7166250 0 = 573280
-- provenance: statute (CGI 2017 éd. 2023 art. 225: «Du taux de 10% au chiffre d’affaires compris entre 10 000 001 et 30 000 000 F CFA», 8 % up to 10 000 000; art. 82: 1,85 % of turnover, not below 1 850 000 F. Arithmetic: 9 876 543 -> 9 876 000 x 8 % = 790 080; 10 000 500 -> 10 000 000 x 10 % = 1 000 000; 123 456 789 -> 123 456 000 x 1,85 % = 2 283 936 > 1 850 000 and > 30 % x 1 234 567 = 370 370)
#guard businessTax 0 9876543 = 790080 ∧ businessTax 0 10000500 = 1000000 ∧ businessTax 1234567 123456789 = 2283936

def out (c : HouseholdLine) : Out :=
  let soc := (c.int? "cnssEmployee").getD 0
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
  let adultInputs := (TaxKernel.K.«adults».arr c.raw).toList
  let mode (i : Nat) := pensionMode (adultInputs.getD i Lean.Json.null)
  let ps := (c.adults.zip (List.range n)).map fun (a, i) =>
    person a.wages (if mode i == "general" then a.pension else 0) (share i)
  let pensionUnread := (c.adults.zip (List.range n)).any fun (a, i) =>
    a.pension != 0 && (mode i == "default" || mode i == "unsupported")
  let wageTax := sumInts (ps.map (·.tax))
  /- CGI 2023 art. 53: "les intérêts de compte d’épargne logement pour les sommes inscrites
     sur les comptes concernés" are exempt. The input identifies the account category; the 2025
     and 2026 finance laws continue earlier taxes subject to amendments, not all verified. -/
  let housingSavings := match c.raw.getObjVal? TaxKernel.K.«interestType».name with
    | .ok (.str s) => s == "housingSavings"
    | _ => false
  let rcm := pct rcmRate (pos c.dividends + (if housingSavings then 0 else pos c.interest))
  let unsup :=
    (if pensionUnread then ["pension exemptions or treatment for the stated pension type are not fully modelled (CGI art. 35)"] else []) ++
    (if (c.adults.map (·.selfEmployment)).any (· ≠ 0) then ["self-employment: impôt global unique (arts. 215, 225: 8 % / 10 % of a turnover up to 30 000 000 F) or, above, 30 % of the profit with the art. 82 minimum (1,85 % of turnover, at least 1 850 000 F); turnover = businessRevenue, else the profit; agricultural rates and art. 217 exclusions not read"] else []) ++
    (if c.rentalIncome ≠ 0 then ["rental income not modelled"] else []) ++
    (if c.capitalGains ≠ 0 then ["capital gains not modelled"] else []) ++
    (if soc = 0 then ["employee CNSS contributions not modelled (rates outside the CGI, not reached): give cnssEmployee to deduct them (art. 39)"] else [])
  let bus := sumInts ((c.adults.zip (List.range n)).map fun (a, i) =>
    businessTax a.selfEmployment (TaxKernel.K.«businessRevenue».int (adultInputs.getD i Lean.Json.null)))
  Out.make c "CF" "XAF" (wageTax + rcm + bus) (employeeSocial := soc)
    (detail := [Out.d "taxableIncome" (sumInts (ps.map (·.taxable))), Out.d "irppWages" wageTax, Out.d "ircm" rcm,
      Out.dStr "note" "IRPP on wages: gross less 30 % frais (art. 38) and CNSS (art. 39), rounded down to 1 000 (art. 80), art. 86 bands 0/8/15/28/40 %; RCM 15 % (art. 84); individual assessment"])
    (unsupported := unsup ++
      (if housingSavings && c.interest != 0 then [] else ["interest taxed like distributed income at 15 % (art. 84 names 'revenus distribués'; the interest rule was not read)"]) ++
      ["2024 finance law partly reviewed; other amending instruments remain unverified"])

def country : Country := { code := "CF", name := "Central African Republic (IRPP)", currency := "XAF", year := "2025", compute := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide

/- Hand-computed: gross 2 400 000: frais 720 000; taxable 1 680 000; 8 % x 1 302 000 = 104 160. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (person 2400000 0 0).tax = 104160
/- gross 10 000 000: taxable 7 000 000: 104 160 + 252 000 + 470 400 + 40 % x 1 960 000 = 1 610 560. -/
#guard (person 10000000 0 0).tax = 1610560

end CfTax
