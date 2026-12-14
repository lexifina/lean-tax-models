import FrGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
import FrGlobal.ChargeIds

/-!
# FR 2025: Impôt sur les sociétés (1200) and withholding on payments abroad

Source: CGI article copies of the 1.x French model (`fr/law/y2025/219.md` version 2026-02-21, `209.md` version 2023-12-31, `216.md` version 2023-12-31; Légifrance blocked); sha256 in `law/SHA256SUMS`.
* art. 219 I: "Le taux normal de l'impôt est fixé à 25 %"; b: 15 % up to "42 500 € de bénéfice imposable par période de douze mois" for companies with turnover under "10 000 000" €
* art. 209 I: losses deductible up to "1 000 000 € majoré de 50 % du montant correspondant au bénéfice imposable dudit exercice excédant ce premier montant"
* art. 216: the exempt dividends bear a share of costs of "5 % du produit total des participations" (holding ≥ 5 %, art. 145, not read)


## 1200 Retenue à la source (art. 182 B): royalty, services (pass 8, grade A)
Source: Code général des impôts art. 182 B, Légifrance, an archived copy 2024-12-01 (`fr/law/cgi_182B_wb.txt`).
* I: withholding on sums paid by a debtor operating in France to persons without a permanent establishment there: b. inventors' and copyright income and products of industrial or commercial property; c. "Les sommes payées en rémunération des prestations de toute nature fournies ou utilisées en France"
* II: "Le taux de la retenue est celui prévu au deuxième alinéa du I de l'article 219" (25 %); III: 75 % for non-cooperative states (not applied)


## 1200 Retenue / prélèvement (dividendes, intérêts): dividend, interest (pass 8, grade B)
Source: PwC Worldwide Tax Summaries, France, Corporate - Withholding taxes, accessed 2025-06-16 (an archived copy; `law/pwc_wht_wb2025.txt`); CGI art. 125 A, Légifrance an archived copy 2024-12-07 (`fr/law/cgi_125A_wb.txt`).
* dividends: 25 % to companies (0 % under the parent-subsidiary rules), 12,8 % to individuals (art. 187)
* interest: no withholding since 1 March 2010 except payments to non-cooperative states (art. 125 A III: prélèvement on payments to those states)


## 1200 withholding by the recipient's state (pass 10, kernel 2.4.0 StateWht: p8wht -> p10frSw)
Source: CGI art. 182 B (`fr/law/cgi_182B_wb.txt`).
* art. 182 B III: "Le taux de la retenue est porté à 75 % lorsque les sommes et produits, autres que les salaires, mentionnés au I sont payés à des personnes domiciliées ou établies dans un Etat ou territoire non coopératif au sens de l'article 238-0 A" (except those of its 2 bis 2°), save where the payer proves the operations are real
* the nonCooperative flag is read as a state or territory on the art. 238-0 A list (other than 2 bis 2°); the safe-harbour proof is not in the input
* an absent recipient fact books the general rate and lists the payment as unsupported (ifUnknown := .general); never a silent conditional rate


## 1200 withholding by the recipient's state (pass 10, kernel 2.4.0 StateWht: p8wht2 -> p10frSw2)
Source: CGI art. 125 A (`fr/law/cgi_125A_wb.txt`).
* art. 125 A III: the prélèvement applies at 75 % to interest paid outside France in a non-cooperative state or territory; other interest paid to non-residents bears none
* dividends to non-cooperative states (CGI art. 119 bis 2, 75 %) are not modelled: the article's 2025 text is not on disk
* an absent recipient fact books the general rate and lists the payment as unsupported (ifUnknown := .general); never a silent conditional rate
-/

namespace FrGlobal.Corporate
open TaxKernel TaxKernel.Global

/-- CGI1724, version2002-03-31 onward, DILA LEGIARTI000006312863:
"arrondie à l'euro le plus proche", "0,50 ... comptée pour1".
Both2025/2026 use this ordinary corporate family. Existing profit, rate selection
and relief conditions are unchanged; this rounds the final principal tax. -/
-- A5 law fix 11 Dec 2026: CGI art. 219 I b "chiffre d'affaires n'excédant pas 10 millions d'euros" includes 10 000 000 €
-- (the kernel test is turnover ≤ smallTurnover; it was 9 999 999).
def cit : CorpRegime :=
  { name := "Impôt sur les sociétés", chargeId := some FrGlobal.ChargeIds.ImpotSurLesSocietes,   sched := Schedule.flat 2500, round := Rule.unitHalfUp,   smallTurnover := 10000000,   smallSched := Schedule.ofList [(0, 1500), (42500, 2500)],   lossFull := 1000000,   lossExcessBp := 5000,   participationBp := 9500,   participationMinBp := 500 }

-- provenance: property (well-formedness of the parameter record)
theorem cit_valid : TaxKernel.Global.CorpRegime.wf cit = true := by decide

def citStatute : String := "CGI art. 219 I (25 %; b: 15 % jusqu'à 42 500 €, CA < 10 M€), art. 209 I (1 000 000 € + 50 %), art. 216 (quote-part 5 %); CGI1724 (2002-03-31 onward): final principal tax rounded to nearest EUR, 0.50 up"

/-- CGI art.235 ter ZC: "une contribution sociale"; "3,3 %" after the annual
763000EUR abatement. CGI1724: "arrondie à l'euro le plus proche", "0,50 ... pour1".
Both2025/2026 retain the existing annual period and declared-exemption scope. -/
def socialContribution (co : Company) : List Charge :=
  if co.turnover < 7630000 && co.flags.contains "socialContributionExempt" then [] else
  let base := pos (cit.citTax co - 763000)
  let due := Rule.unitHalfUp.ofTicks (330 * base)
  if due ≤ 0 then [] else
  [flatCharge .cit "Contribution sociale sur l’impôt sur les sociétés" due (base := base)
    (statute := "CGI art. 235 ter ZC: 3,3 % of CIT after EUR 763000 allowance; turnover < EUR 7630000 exemption requires fully paid capital and 75 % qualifying individual ownership; CGI1724 (2002-03-31 onward): annual contribution rounded to nearest EUR, 0.50 up; existing annual and declared-exemption scope")]

/-- CGI art. 182 B I b et c, II -/
def p8wht : Wht :=
  { name := "Retenue à la source (art. 182 B)", rules := [
    { kind := .royalty, toCompany := none, minStakeBp := 0, rateBp := 2500, statute := "CGI art. 182 B I b, II (taux de l'art. 219 I, 25 %)" },   { kind := .services, toCompany := none, minStakeBp := 0, rateBp := 2500, statute := "CGI art. 182 B I c, II: 25 % on services of any kind provided or used in France" }] }

-- provenance: property (well-formedness of the parameter record)
theorem p8wht_valid : TaxKernel.Global.Wht.wf p8wht = true := by decide

/-- CGI art. 119 bis 1-2, 125 A III, 187 -/
def p8wht2 : Wht :=
  { name := "Retenue / prélèvement (dividendes, intérêts)", rules := [
    { kind := .dividend, toCompany := some true, minStakeBp := 0, rateBp := 2500, statute := "CGI art. 119 bis 2, art. 219 I: 25 % on dividends to non-resident companies" },   { kind := .dividend, toCompany := some false, minStakeBp := 0, rateBp := 1280, statute := "CGI art. 187 1-2°: 12,8 % on dividends to non-resident individuals" },   { kind := .interest, toCompany := none, minStakeBp := 0, rateBp := 0, statute := "CGI art. 125 A III, art. 119 bis 1: interest paid abroad is exempt, except to non-cooperative states" }] }

-- provenance: property (well-formedness of the parameter record)
theorem p8wht2_valid : TaxKernel.Global.Wht.wf p8wht2 = true := by decide

/-- p8wht with the recipient-state rules (kernel 2.4.0 StateWht; an absent fact books the general rate) -/
def p10frSw : StateWht :=
  { name := p8wht.name, rules := [
     { rule := { kind := .royalty, toCompany := none, minStakeBp := 0, rateBp := 7500, statute := "CGI art. 182 B III: 75 % where paid to persons whose domicile or establishment is in a state or territory listed as non-cooperative (art. 238-0 A, other than those of its 2 bis 2°), unless the payer shows the payments are not artificial" }, tests := [.nonCooperative true], ifUnknown := .general },    { rule := { kind := .services, toCompany := none, minStakeBp := 0, rateBp := 7500, statute := "CGI art. 182 B III: 75 % where paid to persons whose domicile or establishment is in a state or territory listed as non-cooperative (art. 238-0 A, other than those of its 2 bis 2°), unless the payer shows the payments are not artificial" }, tests := [.nonCooperative true], ifUnknown := .general }] ++ p8wht.rules.map StateRule.plain, round := p8wht.round }


/-- Article48 of Law2025-127, as amended by Article12 of Law2026-103.
The period flags assert the first/second closing period from31December2025; standalone status excludes tax groups.
French turnover and prior income tax are explicit facts; calendar year alone does not determine the period.
Disputed smoothing combinations in the12August2026 BOFiP are left unassessed. -/
def exceptionalContribution (g : CanonGlobal) : List Charge :=
  let co := g.company
  let first := co.flags.contains "exceptionalContributionPeriodOne"
  let second := co.flags.contains "exceptionalContributionPeriodTwo"
  if first == second || !co.flags.contains "exceptionalContributionStandalone" then [] else
  let j := g.raw.getObjValD TaxKernel.K.«company».name
  match j.getObjValAs? Int "frenchTurnover", j.getObjValAs? Int "priorFrenchTurnover",
        j.getObjValAs? Int "priorPeriodIncomeTax" with
  | .ok ca, .ok priorCa, .ok priorTax =>
    if ca < 0 || priorCa < 0 || priorTax < 0 then [] else
    let hi := max ca priorCa
    let lo := min ca priorCa
    if (first && hi < 1000000000) || (second && ca < 1500000000) then [] else
    let disputed :=
      (first && hi < 1100000000 && lo < 1000000000) ||
      (second && ca < 1600000000 && priorCa > ca) ||
      (hi >= 3000000000 && hi < 3100000000 && lo < 3000000000 &&
       !(second && ca < 1600000000))
    if disputed then [] else
    let roundedRate := fun (n : Int) => (n + 50000000) / 100000000
    let rate :=
      if second && ca < 1600000000 then roundedRate (2060 * (ca - 1500000000))
      else if hi >= 3100000000 then 4120
      else if hi >= 3000000000 then 2060 + roundedRate (2060 * (hi - 3000000000))
      else if first && hi < 1100000000 then roundedRate (2060 * (hi - 1000000000))
      else 2060
    let base := (pos (cit.citTax co) + priorTax + 1) / 2
    let due := (base * rate + 5000) / BP
    if due <= 0 then [] else
    [charge .cit "Contribution exceptionnelle sur les bénéfices des grandes entreprises" base id
      (fun _ => due)
      (statute := "Law2025-127 Article48 I-VIII, amended Law2026-103 Article12; BOI-IS-AUT-60 paragraphs10,210-230,270,290 (12August2026); https://www.legifrance.gouv.fr/loda/article_lc/LEGIARTI000053542882/2026-02-21")]
  | _, _, _ => []

/-- G-gfmt-FR (30 Nov 2026). Code de la sécurité sociale art. L. 137-32 (version from Ordonnance 2018-470, in force
14 June 2018 and on 30 June 2026; LEGI via the Global law record, france/national/acts/codes/code-de-la-securite-sociale):
"La contribution sociale de solidarité est annuelle. Son fait générateur est constitué par l'existence de l'entreprise
débitrice au 1er janvier de l'année au titre de laquelle elle est due. Son taux est fixé à 0,16 %. Elle est assise sur le
chiffre d'affaires défini à l'article L. 137-33 réalisé l'année précédant celle au titre de laquelle elle est due, après
application d'un abattement égal à 19 millions d'euros." Art. L. 137-30 1°-3°: due by "sociétés anonymes et des sociétés
par actions simplifiées", "sociétés à responsabilité limitée", "sociétés en commandite" (and the other listed bodies).
Read here: the previous year's turnover is `company.priorYearRevenue`, else `company.priorFrenchTurnover`, a fact the
line must state (absent: no contribution, and a note when this year's turnover is above 19 m EUR); the company is taken
as a liable company (L. 137-30) and not exempt (L. 137-31); the intra-group and cooperative exclusions of L. 137-32 and
the margin caps by decree are not distinguished. Rounded to the nearest euro. Years 2019 to 2026. -/
def c3sPriorTurnover (g : CanonGlobal) : Int :=
  let j := g.raw.getObjValD TaxKernel.K.«company».name
  TaxKernel.K.«priorYearRevenue».int j (TaxKernel.K.«priorFrenchTurnover».int j (-1))

def c3sCharge (g : CanonGlobal) : List Charge :=
  if !(decide (2019 ≤ g.year) && decide (g.year ≤ 2026)) then [] else
  let base := pos (c3sPriorTurnover g - 19000000)
  let due := (base * 16 + 5000) / BP
  if due ≤ 0 then [] else
  [flatCharge .other "Contribution sociale de solidarité des sociétés (C3S)" due (base := base)
    (statute := "CSS art. L. 137-30, L. 137-32 (0,16 % of the previous year's turnover after a 19 000 000 EUR abatement)")]

/-- p8wht2 with the recipient-state rules (kernel 2.4.0 StateWht; an absent fact books the general rate) -/
def p10frSw2 : StateWht :=
  { name := p8wht2.name, rules := [
     { rule := { kind := .interest, toCompany := none, minStakeBp := 0, rateBp := 7500, statute := "CGI art. 125 A III: 75 % on interest paid outside France in a non-cooperative state or territory (art. 238-0 A)" }, tests := [.nonCooperative true], ifUnknown := .general },
     -- BL-FR-03: CGI art. 187 2 (france-law HEAD): "Le taux de la retenue à la source prévue au 2 de l'article 119 bis est fixé à 75 % pour les produits mentionnés aux articles 108 à 117 bis ou 119 bis A et payés hors de France, dans un Etat ou territoire non coopératif au sens de l'article 238-0 A autre que ceux mentionnés au 2° du 2 bis"
     { rule := { kind := .dividend, toCompany := none, minStakeBp := 0, rateBp := 7500, statute := "CGI art. 119 bis 2, art. 187 2: 75 % on dividends paid outside France in a non-cooperative state or territory (art. 238-0 A other than its 2 bis 2°); the debtor's proof of no fraud purpose is not in the input" }, tests := [.nonCooperative true], ifUnknown := .general }] ++ p8wht2.rules.map StateRule.plain, round := p8wht2.round }

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1200 Impôt sur les sociétés", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then [cit.citCharge g.company citStatute] ++ socialContribution g.company ++ exceptionalContribution g ++ c3sCharge g else []) },
   { name := "1200 Retenue à la source (art. 182 B) (pass 8)", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then p10frSw.charges g else []) },
   { name := "1200 Retenue / prélèvement (dividendes, intérêts) (pass 8)", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then p10frSw2.charges g else []) }]

def absent : List Absent :=
  []

def notes : List String := ["FR 1200: CGI copies (219 in its 2026-02-21 version; 209, 216 versions in force 2025)", "FR 1200 withholding pass 8 (royalty, services): Légifrance, an archived copy 2024-12-01 (`fr/law/cgi_182B_wb.txt`) (grade A)", "FR 1200 withholding pass 8 (dividend, interest): 2025-06-16 (grade B)", "FR 1200 withholding by recipient state pass 10 (p8wht -> p10frSw): Légifrance via the Internet Archive (`fr/law/cgi_182B_wb.txt`)", "FR 1200 withholding by recipient state pass 10 (p8wht2 -> p10frSw2): Légifrance via the Internet Archive (`fr/law/cgi_125A_wb.txt`)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.entity == .company && g.company.interestExpense > 0 then ["interest limitation (ATAD art. 4 transposition) not modelled"] else [])
  ++ (if g.entity == .company then ["group regimes, CFC, transfer pricing and treaties out of scope"] else [])
  ++ (if g.entity == .company && decide (c3sPriorTurnover g < 0) && decide (g.company.turnover > 19000000) then
        ["CSS art. L. 137-32 C3S (0,16 % of the previous year's turnover above 19 m EUR) is due if that turnover was above 19 m EUR: state company.priorYearRevenue; not applied"] else [])
  ++ (if g.entity == .company && (g.company.turnover >= 1000000000 ||
       g.company.flags.contains "exceptionalContributionPeriodOne" ||
       g.company.flags.contains "exceptionalContributionPeriodTwo") then
      ["FR exceptional contribution: separate closing-period and standalone flags, French turnover for both periods and priorPeriodIncomeTax before credits are required; the current ordinary CIT supplies the other half of the mean. Group and other current-tax regimes are outside this calculation. Conflicting BOFiP smoothing combinations are unassessed; BOFiP275's current-tax-only worked example conflicts with Article48III's two-period mean."] else [])
  ++ (if g.entity == .company && g.company.paymentsAbroad.any (·.kind == .services) then ["1200 withholding: services are taken as provided or used in France"] else [])
  ++ (if g.entity == .company && g.company.paymentsAbroad.any (·.kind == .royalty) then ["1200 withholding: the art. 182 B exemption for EU associated companies (art. 182 B II bis) not applied"] else [])
  ++ (if !(p10frSw.notes g).isEmpty then ["1200 withholding: the 75 % of CGI art. 182 B III (non-cooperative state or territory) was not tested because nonCooperative is not given: 25 % is booked"] else [])
  ++ (if !(p10frSw2.notes g).isEmpty then ["1200 withholding: the 75 % of CGI art. 125 A III on interest (non-cooperative state or territory) was not tested because nonCooperative is not given: none is booked"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cit.citTax { profit := 2, turnover := 100000000 } == 1
#guard cit.citTax { profit := 100000, turnover := 29999997 } == 25000
#guard cit.citTax { profit := 1000000, turnover := 29999997 } == 250000
#guard cit.citTax { profit := 100000, turnover := 9999999 } == 20750
-- A5 11 Dec 2026: CGI art. 219 I b "n'excédant pas 10 millions d'euros": 10 000 000 € still qualifies (was pinned at 25 000)
#guard cit.citTax { profit := 100000, turnover := 10000000 } == 20750
#guard cit.citTax { profit := 100000, turnover := 10000001 } == 25000
#guard cit.citTax { profit := 3000000, lossesForward := 5000000, turnover := 29999997 } == 250000
#guard cit.taxableProfit { profit := 1000000, dividendsReceived := 400000, participationBp := 500 } == 620000
#guard cit.taxableProfit { profit := 1000000, dividendsReceived := 400000, participationBp := 499 } == 1000000
#guard p8wht.amount { kind := .royalty, amount := 100000, toCompany := true, stakeBp := 0 } == 25000
#guard p8wht.amount { kind := .royalty, amount := 100000, toCompany := false, stakeBp := 0 } == 25000
#guard p8wht.amount { kind := .services, amount := 100000, toCompany := true, stakeBp := 0 } == 25000
#guard p8wht.amount { kind := .services, amount := 100000, toCompany := false, stakeBp := 0 } == 25000
#guard p8wht2.amount { kind := .dividend, amount := 100000, toCompany := true, stakeBp := 0 } == 25000
#guard p8wht2.amount { kind := .dividend, amount := 100000, toCompany := false, stakeBp := 0 } == 12800
#guard p8wht2.amount { kind := .interest, amount := 100000, toCompany := true, stakeBp := 0 } == 0
#guard p8wht2.amount { kind := .interest, amount := 100000, toCompany := false, stakeBp := 0 } == 0
#guard (p10frSw.chargeOf { kind := .royalty, amount := 100000, toCompany := true, stakeBp := 6000 } { nonCooperative := some true } 0).due == 75000
#guard (p10frSw.chargeOf { kind := .royalty, amount := 100000, toCompany := true, stakeBp := 6000 } {  } 0).due == 25000
#guard (p10frSw2.chargeOf { kind := .interest, amount := 100000, toCompany := true, stakeBp := 6000 } { nonCooperative := some true } 0).due == 75000
#guard (p10frSw2.chargeOf { kind := .interest, amount := 100000, toCompany := true, stakeBp := 6000 } {  } 0).due == 0

-- provenance: independent (secondary: PwC, Worldwide Tax Summaries: France, 2026)
#guard ((exceptionalContribution { (default : CanonGlobal) with company := { (default : Company) with flags := ["exceptionalContributionPeriodTwo","exceptionalContributionStandalone"] }, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("frenchTurnover", Lean.toJson (4000000000:Int)), ("priorFrenchTurnover", Lean.toJson (4000000000:Int)), ("priorPeriodIncomeTax", Lean.toJson (100000000:Int))])] }).map (·.due)) == [20600000]
-- provenance: independent (secondary: PwC, Worldwide Tax Summaries: France, 2026)
#guard ((exceptionalContribution { (default : CanonGlobal) with company := { (default : Company) with flags := ["exceptionalContributionPeriodTwo","exceptionalContributionStandalone"] }, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("frenchTurnover", Lean.toJson (2000000000:Int)), ("priorFrenchTurnover", Lean.toJson (2000000000:Int)), ("priorPeriodIncomeTax", Lean.toJson (100000000:Int))])] }).map (·.due)) == [10300000]

end FrGlobal.Corporate
