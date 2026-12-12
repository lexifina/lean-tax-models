import LuGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# LU 2025: Impôt sur le revenu des collectivités (1200) and withholding on payments abroad

Source: Loi modifiée du 4 décembre 1967 concernant l'impôt sur le revenu, consolidated text 1 January 2025 (legilux PDF kept by the 1.x model, `lu/law/LIR_2025-01-01.pdf`); sha256 in `law/SHA256SUMS`.
* art. 174 (1): "1° 14 pour cent lorsque le revenu imposable ne dépasse pas 175 000 euros ; 2° 24 500 euros plus 30 pour cent du revenu dépassant 175 000 euros lorsque le revenu imposable est compris entre 175 000 euros et 200 001 euros ; 3° 16 pour cent lorsque le revenu imposable dépasse 200 000 euros" (as a marginal schedule: 14 % to 175 000, 30 % to 200 000, 16 % above: at 200 000 both give 32 000)


## 1200 Retenue à la source (revenus de capitaux): dividend, interest, royalty, services (pass 8, grade A)
Source: Loi concernant l'impôt sur le revenu, texte coordonné 1.1.2025 (`lu/law/LIR_2025-01-01.txt`).
* art. 146 (1): subject to retenue: dividends and profit shares (1., 2.) and interest of bonds carrying a profit-dependent supplement (3.)
* art. 148 (1): "Le taux de la retenue est fixé à 15%"; art. 152: retenue on literary/artistic and professional sports income of non-residents and on directors' fees
-/

namespace LuGlobal.Corporate
open TaxKernel TaxKernel.Global

def cit : CorpRegime :=
  { name := "Impôt sur le revenu des collectivités",   sched := Schedule.ofList [(0, 1400), (175000, 3000), (200000, 1600)] }

-- provenance: property (well-formedness of the parameter record)
theorem cit_valid : TaxKernel.Global.CorpRegime.wf cit = true := by decide

def citStatute : String := "LIR art. 174 (1) (14 % / 24 500 € + 30 % / 16 %), as amended by L. 20.12.24"

/-- Fund law art7 with Loi21.12.2012 art5(2)c-d; current ACD commercial-tax formula. -/
def companyContributions (g : CanonGlobal) : List Charge :=
  let co := g.company
  let municipal := TaxKernel.K.«municipality».str (g.raw.getObjValD TaxKernel.K.«company».name) "Luxembourg"
  let city := municipal == "Luxembourg" || municipal == "Luxembourg City"
  let irc := cit.citTax co
  let base := pos (cit.taxableProfit co - 17500)
  [flatCharge .cit "Majoration IRC: fonds pour l’emploi" (divR .down (700 * irc) BP)
    (base := irc) (statute := "Loi du 30 juin 1976 art. 7; Loi du 21 décembre 2012 art. 5(2)c-d: IRC increased to 107 % from 2013")]
  ++ (if city then [flatCharge .cit "Impôt commercial communal: Luxembourg" (divR .down (675 * base) BP)
      (base := base) (level := .local)
      (statute := "GewStG §§ 11, 16; current ACD calculation: 3 % after EUR 17500 corporate allowance; Luxembourg municipal multiplier 225 % in official 2025/2026 table")]
      else [])

def companyContributionNotes (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  ["commercial tax uses IRC taxable profit before the EUR 17500 allowance; special commercial additions/deductions, assessment rounding and multi-municipality allocation are not distinguished; municipality defaults explicitly to Luxembourg City; an explicit other municipality has no commercial-tax rate read"]

/-- L.I.R. art. 146, 148, 152 -/
def p8wht : Wht :=
  { name := "Retenue à la source (revenus de capitaux)", rules := [
    { kind := .dividend, toCompany := none, minStakeBp := 0, rateBp := 1500, statute := "L.I.R. art. 146 (1) 1., art. 148 (1): retenue 15 % on dividends" },   { kind := .interest, toCompany := none, minStakeBp := 0, rateBp := 0, statute := "L.I.R. art. 146 (1) 3.: only profit-sharing bond interest is subject: none on ordinary interest" },   { kind := .royalty, toCompany := none, minStakeBp := 0, rateBp := 0, statute := "L.I.R. art. 146, 152: royalties are not among the income subject to retenue: none" },   { kind := .services, toCompany := none, minStakeBp := 0, rateBp := 0, statute := "L.I.R. art. 152: retenue only on literary, artistic and sports activities in Luxembourg and directors' fees: none on other service fees" }] }

-- provenance: property (well-formedness of the parameter record)
theorem p8wht_valid : TaxKernel.Global.Wht.wf p8wht = true := by decide

/-- Steueranpassungsgesetz § 6 (as replaced by the loi du 21 décembre 2018, Mémorial A 1164): "(1) La loi fiscale ne peut
pas être contournée par un abus de formes et d'institutions du droit. ... (2) Si un abus ... est donné, les impôts sont
à percevoir comme ils auraient dû l'être au cas où la voie juridique utilisée avait été authentique". One business
divided among associated companies to take the lower bands of the L.I.R. art. 174 scale more than once is taxed as
one authentic enterprise.
Company key `associatedCompanies`: a list of records {`profit`, `artificialSplit`}. The profit of the records with
`artificialSplit` true (the finding that one business was divided among associated companies to reduce tax) is added
to the company's own profit, the tax is computed on the total, and the company bears its share by profit; the excess
over its own tax is booked here. Without a flagged record nothing changes: association alone moves nothing. -/
def associatedSplit (g : CanonGlobal) : List Charge :=
  if g.entity != .company then [] else
  let co := match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Lean.Json.null
  let other := isum ((TaxKernel.K.«associatedCompanies».arr co).toList.map fun r =>
    if TaxKernel.K.«artificialSplit».bool r then max (TaxKernel.K.«profit».int r 0) 0 else 0)
  let own := max g.company.profit 0
  if other ≤ 0 || own ≤ 0 then [] else
  -- the whole company charge moves with the profit: the tax, its 7 % surcharge for the employment fund and the
  -- municipal business tax with its one allowance of EUR 17 500
  let municipal := TaxKernel.K.«municipality».str (g.raw.getObjValD TaxKernel.K.«company».name) "Luxembourg"
  let city := municipal == "Luxembourg" || municipal == "Luxembourg City"
  let t (p : Int) : Int :=
    let c : Company := { g.company with profit := p }
    let irc := cit.citTax c
    irc + divR .down (700 * irc) BP + (if city then divR .down (675 * pos (cit.taxableProfit c - 17500)) BP else 0)
  let d := t (own + other) * own / (own + other) - t own
  if d ≤ 0 then [] else
  [flatCharge .cit "Impôt sur le revenu des collectivités: une entreprise répartie entre sociétés liées (StAnpG § 6)" d (base := own + other)
    (statute := "Steueranpassungsgesetz § 6 (abus de droit): the art. 174 scale is applied once to the combined profit and borne by profit share")]

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1200 Impôt sur le revenu des collectivités", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then [cit.citCharge g.company citStatute] ++ associatedSplit g ++ companyContributions g else []) },
   { name := "1200 Retenue à la source (revenus de capitaux) (pass 8)", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then p8wht.charges g.company else []) }]

def absent : List Absent :=
  []

def notes : List String := ["LU 1200: legilux consolidation 2025-01-01 (L. 20.12.24 art. 12)", "LU 1200 withholding pass 8 (dividend, interest, royalty, services): loi modifiée du 4 décembre 1967, texte coordonné au 1.1.2025 (`lu/law/LIR_2025-01-01.txt`) (grade A)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.entity == .company && g.company.interestExpense > 0 then ["interest limitation (ATAD art. 4 transposition) not modelled"] else [])
  ++ (if g.entity == .company then ["group regimes, CFC, transfer pricing and treaties out of scope"] else [])
  ++ companyContributionNotes g
  ++ (if g.entity == .company && g.company.paymentsAbroad.any (·.kind == .dividend) then ["1200 withholding: the art. 147 exemption (parent companies, 10 % / EUR 1,2 m) not applied"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cit.citTax { profit := 100000, turnover := 10000000 } == 14000
#guard cit.citTax { profit := 1000000, turnover := 10000000 } == 160000
#guard p8wht.amount { kind := .dividend, amount := 100000, toCompany := true, stakeBp := 0 } == 15000
#guard p8wht.amount { kind := .dividend, amount := 100000, toCompany := false, stakeBp := 0 } == 15000
#guard p8wht.amount { kind := .interest, amount := 100000, toCompany := true, stakeBp := 0 } == 0
#guard p8wht.amount { kind := .interest, amount := 100000, toCompany := false, stakeBp := 0 } == 0
#guard p8wht.amount { kind := .royalty, amount := 100000, toCompany := true, stakeBp := 0 } == 0
#guard p8wht.amount { kind := .royalty, amount := 100000, toCompany := false, stakeBp := 0 } == 0
#guard p8wht.amount { kind := .services, amount := 100000, toCompany := true, stakeBp := 0 } == 0
#guard p8wht.amount { kind := .services, amount := 100000, toCompany := false, stakeBp := 0 } == 0

end LuGlobal.Corporate
