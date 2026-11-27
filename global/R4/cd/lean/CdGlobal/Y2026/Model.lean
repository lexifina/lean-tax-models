import CdGlobal.Model
import TaxKernel.Global2
import CdGlobal.Y2026.PitLine
import CdGlobal.Y2026.Capital

/-!
# DR Congo: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| PIT (1.x copy) | changed: the IRPP of Loi 23/053 (Y2026/PitLine.lean; cd pit) |
| impôt mobilier on dividends and interest | changed: in the IRPP global income, stacked on the 2026 PIT, 20 % withheld and credited (Y2026/Capital.lean) |
| TVA, accises, IBP, CNSS, ONEM, INPP | unknown (incomplete): 2026 not built (errata leads: IS 30 % and the non-resident levy 14 % replace IBP and the professional tax on non-resident services; TVA restated by LF 2026 art. 46) |
-/

namespace CdGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((CdGlobal.model.families.filter fun f => ["1100 Impôt mobilier on dividends (20 %)", "1100 Impôt mobilier on interest (20 %)"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Impôt professionnel sur les prestations des non-résidents", "Impôt professionnel sur les bénéfices", "CNSS employer contributions (family 6,5 %, pensions 5 %, occupational risks 1,5 %)", "Contribution patronale à l'ONEM (0,5 %)", "INPP contribution (employer, 3 % / 2 % / 1 % by headcount)", "Taxe sur la valeur ajoutée"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (incomplete)"

/-- Raw facts on one outward payment; date falls back to the entity date. -/
def passivePaymentRaw (g : CanonGlobal) (i : Nat) : Lean.Json :=
  match g.raw.getObjVal? "company" with
  | .ok co => ((arrField co "paymentsAbroad")[i]?).getD Lean.Json.null
  | _ => Lean.Json.null

/-- LFR26/032 art.51 commences on promulgation, 7 August 2026. An undated
payment does not establish that it occurred in the later period. -/
def passivePeriod (g : CanonGlobal) (i : Nat) : Bool :=
  let dt := strField (passivePaymentRaw g i) "date" (strField g.raw "date")
  dt.startsWith "2026-" &&
    match dayOfYear? 2026 dt with
    | some d => decide (218 ≤ d)
    | none => false

/-- The technical-payment flag asserts consideration for information or technical
knowledge, including know-how, technical assistance or specialized technical services,
without direct exercise of an industrial/commercial/artisanal/agricultural activity in
the DRC. Generic active services remain under Law23/053 arts142-144 at14%.
LFR26/032 arts14-18/CGI149sexies; ordinary outward royalties are passive rights income. -/
def passivePayment (g : CanonGlobal) (i : Nat) (p : Payment) : Bool :=
  passivePeriod g i &&
    !(boolField (passivePaymentRaw g i) "directBusinessDRC") &&
    (p.kind == .royalty ||
      (p.kind == .services && boolField (passivePaymentRaw g i) "passiveTechnicalPayment"))

/-- Law23/053 art150: round the fractional tax to the whole franc, then to the
nearest hundred francs, with each half rounded upwards. -/
def passiveTax (x : Int) : Int :=
  divR .halfUp (divR .halfUp (2000 * pos x) BP) 100 * 100

/-- A positive flag asserts that the whole entity or its entire supplied base is
outside IS or exempt under Law23/053 articles 3-7. Partial exemptions and
territorial allocation require the caller to supply the taxable amounts. -/
def isNotSubject26 (g : CanonGlobal) : Bool :=
  match g.raw.getObjVal? "company" with
  | .ok co => boolField co "cdISNotSubject"
  | _ => false

/-- Article 150 applies to IS and its minimum. Article 57: « un impôt minimum
fixé à 1% du chiffre d'affaires déclaré » when ordinary IS is lower. The ordinary
company case applies by default; company.cdISNotSubject asserts full exclusion.
Article 56: « Le taux de l'Impôt sur les Sociétés est fixé à 30 % du bénéfice net
imposable. » Effective 2026 by article 153. See owners/CD/CORPORATE_ROUNDING_SOURCE.md. -/
def roundCorporate26 (g : CanonGlobal) (ch : Charge) : Charge :=
  if ch.bearer != .entity then ch else
  charge ch.oecd ch.tax ch.base (fun _ => ch.relieved)
    (fun b =>
      let ordinary := 3000 * pos b
      let minimum := 100 * pos g.company.turnover
      let amount := if isNotSubject26 g then 0 else max ordinary minimum
      100 * divR .halfUp (divR .halfUp amount BP) 100)
    ch.credit (event := ch.event) (level := ch.level) (bearer := ch.bearer)
    (statute := ch.statute ++ "; Law23/053 arts56,57,150: IS30%, minimum1% of declared turnover, whole-franc half-up then nearest100CDF half-up" ++
      (if isNotSubject26 g then "; full IS exclusion supplied under arts3-7" else ""))

/-- Law23/053 art.42: « les intérêts payés à une entité liée » are deductible
only when the principal is repaid within five years and the rate does not exceed
the lender-country annual bank-rate average; « quinze pour cent (15%) du résultat
retraité ». The supplied related-party interest identifies the art.53 relationship.
`cdInterestAdjustedResult` is net ordinary result plus the four art.42 adjustments
(eligible interest, IS/minimum tax, deductible impairment provisions, depreciation).
The loan term and rate are supplied independently; unknown conditions are listed.
Art.153 commences this rule in 2026, so the 2025 key keeps its own law.
Official DGI Law23/053, 30.11.2023, JO29.12.2023, PDF pages21-22,44:
https://dgi.gouv.cd/wp-content/uploads/2025/09/loi-is-et-Irpp.pdf
SHA256 912180f40cb264b26a66a0b6f79aa710b1e838f4679f4c614f8ba890f5117402. -/
def interestDenied26 (g : CanonGlobal) : Int :=
  let co := g.raw.getObjValD "company"
  let interest := pos (intField co "relatedPartyInterest")
  let termInvalid := match co.getObjVal? "cdLoanRepaidWithinFiveYears" with
    | .ok (.bool false) => true
    | _ => false
  let rateInvalid := match co.getObjVal? "cdRelatedInterestRateWithinLimit" with
    | .ok (.bool false) => true
    | _ => false
  if termInvalid || rateInvalid then interest
  else match co.getObjVal? "cdInterestAdjustedResult" with
    | .ok _ => pos (interest - divR .down (1500 * pos (intField co "cdInterestAdjustedResult")) BP)
    | .error _ => 0

/-- The interest supplied in profit is already deducted; art.42 restores the
disallowed part once, before applying IS and its ordinary turnover minimum. -/
def interestCompany26 (g : CanonGlobal) : CanonGlobal :=
  let denied := interestDenied26 g
  if denied == 0 then g else
  let profit := g.company.profit + denied
  let co := (g.raw.getObjValD "company").setObjVal! "profit" (Lean.toJson profit)
  { g with company := { g.company with profit := profit },
           raw := g.raw.setObjVal! "company" co }

def corporate26Base : List Family :=
  (CdGlobal.model.families.filter (·.name == "1200 Impôt professionnel sur les bénéfices")).map fun f =>
    { f with run := fun a g p =>
        let g := interestCompany26 g
        ((f.run a g p).filter fun ch => !(ch.statute.startsWith "Code des impôts 2023, Livre I IIe partie art. 13 8°")).map fun ch =>
        { ch with statute := ch.statute ++ "; 2026: Loi 23/053 du 30.11.2023 (IS-IRPP; in force 1.1.2026 by its art.153) replaces the impôt professionnel sur les bénéfices by the impôt sur les sociétés (30 % kept) and the impôt professionnel on non-resident services by the prélèvement sur les prestations des non-résidents (PSPPNR, 14 % kept); non-resident dividends and interest 20 % (arts. 149 bis-quater; LF 2026 arts. 40-44 as reworded by LFR 26/032 arts. 14-18); Law23/053 art42: related-party interest deduction at most15% of supplied statutory adjusted result; art153 effective2026; disallowed interest added to profit" } |> roundCorporate26 g }

/-- Dated passive payments use the later20% levy instead of the active-service
levy, preserving all other charges. Sources: official Ministry of Budget enacted LF25/060
arts40-44 and88; LFR26/032 arts14-18 and51; DGI Law23/053 arts142-144,150,153.
https://www.budget.gouv.cd/wp-content/uploads/budget2026/lf_2026_recettes.pdf
https://www.budget.gouv.cd/wp-content/uploads/budget2026/lfr_2026/lfr_2026_recettes.pdf
https://dgi.gouv.cd/wp-content/uploads/2025/09/loi-is-et-Irpp.pdf -/
def passiveCharge (p : Payment) (i : Nat) : Charge :=
  (charge (if p.toCompany then .cit else .pit)
    "Prélèvement sur les revenus passifs des non-résidents" p.amount pos passiveTax
    (event := s!"payment {i + 1} ({p.kind.name})") (bearer := .withheld)
    (statute := "Law23/053 arts149bis-sexies as amended by LFR26/032 arts14-18; art150 rounding; LFR26/032 art51:20% gross passive payment, effective7Aug2026"))

def corporate26 : List Family :=
  corporate26Base.map fun f =>
    { f with run := fun a g prev =>
        let base := f.run a g prev
        if g.entity != .company then base else
        let ps := g.company.paymentsAbroad.zipIdx.filter fun (p, i) => passivePayment g i p
        (base.filter fun ch => !(ps.any fun (p, i) => ch.event == s!"payment {i + 1} ({p.kind.name})")) ++
          ps.map (fun (p, i) => passiveCharge p i) }

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1100 Impôt mobilier on dividends (20 %)" => .replace (([CdGlobal.Y2026.Capital.capF26]).map fun f => { f with run := fun a g p => (f.run a g p).filter fun ch => !(["Impôt professionnel sur les prestations des non-résidents", "Impôt professionnel sur les bénéfices", "CNSS employer contributions (family 6,5 %, pensions 5 %, occupational risks 1,5 %)", "Contribution patronale à l'ONEM (0,5 %)", "INPP contribution (employer, 3 % / 2 % / 1 % by headcount)", "Taxe sur la valeur ajoutée"].any fun t => ch.tax.startsWith t) })
  | "1100 Impôt mobilier on interest (20 %)" => .replace (([CdGlobal.Y2026.Capital.intF26]).map fun f => { f with run := fun a g p => (f.run a g p).filter fun ch => !(["Impôt professionnel sur les prestations des non-résidents", "Impôt professionnel sur les bénéfices", "CNSS employer contributions (family 6,5 %, pensions 5 %, occupational risks 1,5 %)", "Contribution patronale à l'ONEM (0,5 %)", "INPP contribution (employer, 3 % / 2 % / 1 % by headcount)", "Taxe sur la valeur ajoutée"].any fun t => ch.tax.startsWith t) })
  | "5111 Taxe sur la valeur ajoutée" => .same "'s reading of Loi 23/053 and LF 2026 (n° 25/060): LF 2026 art. 46 restates the TVA rates (16 %; reduced 1 % and 5 %, not in the 2025 model; 0 %); the standard rate 16 % (ordonnance-loi TVA art. 35) unchanged"
  | "1200 Impôt professionnel sur les bénéfices" => .replace corporate26
  | "2200 CNSS employer contributions (family 6,5 %, pensions 5 %, occupational risks 1,5 %)" =>
    .same "PwC DR Congo corporate other taxes (Last reviewed 21.4.2026) INSS (CNSS) employer share 13 % (= family 6.5 % + pensions 5 % + occupational risks 1.5 % of Decree 18/041, as modelled), employee 5 %; individual other taxes: 6.5 % exclusively borne by the employer for family benefits."
  | "3000 INPP contribution (employer, 3 % / 2 % / 1 % by headcount)" =>
    .same "PwC DR Congo corporate other taxes (Last reviewed 21.4.2026) INPP paid only by the employer: 3 % for State-owned companies and private companies with up to 50 employees, 2 % for 51 to 300 employees, 1 % over 300 (as in the 2025 entry)."
  | "5121 Droits d'accises" =>
    .replace ((CdGlobal.model.families.filter (·.name == "5121 Droits d'accises")).map fun f => { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ (if ch.tax == "Droits d'accises cigarettes" then "; carried forward, 2026 unverified" else "") } })
  | "3000 Contribution patronale à l'ONEM (0,5 %)" => .same "Order 028/2025 art. 1 sets 0.5% of monthly remuneration; later changes, exemptions and 2026 payment timing remain unverified"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => CdGlobal.Y2026.pitLine26 args c.raw) "Loi 23/053 (IS-IRPP, JO n. special 29.12.2023; in force for income 2026 by its art. 153, 24 months after 31.12.2023): the IRPP replaces the IPR; art. 118 barème 3/15/30/40 % at 1 944 000 / 21 600 000 / 43 200 000 FC, cap 30 %, on the global net income rounded down to the thousand FC; arts. 70-71 pension contributions deducted; arts. 72, 81 dividends and interest in the global income; art. 122 minimum for business income only (no 2 000 FC monthly minimum); art. 123 2 % per dependant (max 9), none on the tax above the third bracket; art. 150 rounds final IRPP to the nearest 100 FC, half upwards; LF 2026 (n. 25/060) and LFR 26/032 do not touch arts. 118-125 (cd pit); 1.x copy CdGlobal/Y2026/Pit",
    families := familyYear,
    absent := [{ oecd := .wealth, why := "not levied in both years: the 2026 finance laws (LF n 25/060 du 29.12.2025, tax chapter arts. 16-60, and LFR n 26/032 du 7.8.2026, arts. 11-13 and annexes" }],
    notes := ["DR Congo 2026: kernel 2.10.0 dated model; family statuses in CdGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => CdGlobal.Y2026.Capital.unsupported26 args g ++ CdGlobal.inppLevy.unknown g ++ droppedNotes args g ++
      (if (g.entity == .company || g.household.adults.any (·.wages > 0)) then ["ONEM: the model applies 0.5% to annual payroll under Order 028/2025 art. 1; later changes, exemptions and payment timing for 2026 are not independently determined (incomplete)."] else []) ++
      (if g.entity == .company && intField (g.raw.getObjValD "company") "interestExpense" > 0 then
        ["Law23/053 art42: related-party status and interest, statutory adjusted result, five-year principal repayment and lender-country annual bank-rate limit require supplied facts; absent facts are not inferred. Art40 controlling-shareholder capital and advance-rate conditions are not modelled."] else []) ++
      (if g.entity == .company then ["IS: company profit and turnover are treated as the taxable CD amounts; legal form, partial exemptions and territorial allocation are not independently determined. company.cdISNotSubject=true asserts that the entire supplied entity or base is excluded or exempt under Law23/053 arts3-7."] else []) ++
      (if g.entity == .company && g.company.paymentsAbroad.zipIdx.any (fun (p, i) => p.kind == .royalty && !(passivePayment g i p)) then ["Royalties paid abroad: Law23/053 art72 and LF25/060 arts40-44 cover capital income; LFR26/032 arts14-18 adds passive royalties20% from7Aug2026 by art51. The later levy requires a dated eligible payment; no later-period allocation is inferred for an undated annual amount."] else []) ++ (if g.consumption.any (·.good == .cigarettes) then ["5121 Droits d'accises cigarettes: 2026 not read (2402.20 is not listed in Annexe XVIII of the LFR 2026 n 26/032; incomplete): carried forward, 2026 unverified"] else []) }

def model : GlobalModel := CdGlobal.model.forYear plan

#guard (CdGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"
def cdT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { profit := 1000000, paymentsAbroad := [{ kind := .services, amount := 100000 }, { kind := .dividend, amount := 100000 }, { kind := .interest, amount := 100000 }, { kind := .royalty, amount := 100000 }] } }
-- IS 30 % of 1 000 000; PSPPNR 14 % of 100 000; dividends and interest 20 %; no royalty charge in 2026 (2025: 14 000)
#guard ((CdGlobal.model.families.filter (·.name == "1200 Impôt professionnel sur les bénéfices")).flatMap fun f => (f.run [] cdT []).map (·.due)) == [300000, 14000, 20000, 20000, 14000]
#guard corporate26.flatMap (fun f => (f.run [] cdT []).map (·.due)) == [300000, 14000, 20000, 20000]
#guard corporate26.all (fun f => f.name == "1200 Impôt professionnel sur les bénéfices")

end CdGlobal.Y2026

namespace CdGlobal
open TaxKernel TaxKernel.Global

/-- DR Congo with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end CdGlobal
