import MgGlobal.Model
import MgGlobal.Y2026.Model
import MgGlobal.Y2026.Income
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import MgGlobal.FamilyIds
import MgGlobal.ChargeIds

/-!
# MG: statutory corrections to the household and company lines (cover/MF), 2025 and the 2026 key

Madagascar: selected resident ordinary IR in the 2025 CDI and resident ordinary IR/IS in the 2026 CDI. Taxpayer classification, base and minimum facts are required for the statutory calculation.

* Household `dividends`: the dated domestic income family, also run on the separately supplied aggregate. The 2025 resident household exemption and the 2026 taxable dividend calculation differ.
* Household `rentalIncome` and adults' `selfEmployment`: impôt sur les revenus (IR) of individuals on non-salary income, 20 % of the taxable income (CGI art. 01.01.14).

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace MgGlobal.MF
open TaxKernel TaxKernel.Global Lean

def pct (bp x : Int) : Int := divR .down (bp * x) BP

/-- An adult's wages raised by `d` (the year's own PIT then taxes the amount at its scale). -/
def addWages (c : HouseholdLine) (i : Nat) (d : Int) : HouseholdLine :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with wages := a.wages + d } else a),
           raw := let as := TaxKernel.K.«adults».arr c.raw
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«wages».name (toJson (TaxKernel.K.«wages».int a + d)))) else c.raw }

/-- Income tax (the 1100 charges of the year's PIT line) with `prev ++ adds` added to the adults' wages, less with
`prev` alone: the amounts taxed at the scale on top of the income already there. -/
def stackedFrom (m : GlobalModel) (args : List String) (g : CanonGlobal) (prev adds : List (Nat × Int)) : Int :=
  if adds.all (·.2 == 0) then 0 else
  let c := m.route g
  let c0 := prev.foldl (fun c (i, d) => addWages c i d) c
  jsonIncomeTax (m.pit args (adds.foldl (fun c (i, d) => addWages c i d) c0)) - jsonIncomeTax (m.pit args c0)

/-- A household total split between the adults as the kernel splits investment income (half each for a couple). -/
def split (g : CanonGlobal) (x : Int) : List (Nat × Int) :=
  if 2 ≤ g.household.adults.length then [(0, half1 (pos x)), (1, half2 (pos x))] else [(0, pos x)]

/-- Who pays a household aggregate (`incomePayers.<k>.payer`: bank, company, government, fund, individual, other;
"" when not given). -/
def payerOf (g : CanonGlobal) (k : String) : String :=
  match g.raw.getObjVal? TaxKernel.K.«incomePayers».name with
  | .ok o => (match o.getObjVal? k with
      | .ok f => (match f.getObjVal? TaxKernel.K.«payer».name with | .ok (.str s) => s | _ => "")
      | _ => "")
  | _ => ""

/-- The year's own family of that name run on a household aggregate as one more `incomes` record of the kind: the
charges of that record (rates, bands and dates as the family applies them), booked under `event`. -/
def viaRecord (m : GlobalModel) (args : List String) (g : CanonGlobal) (name : String) (k : IncomeKind) (x : Int)
    (event : String) : List Charge :=
  if x ≤ 0 then [] else
  match m.families.find? (·.name == name) with
  | none => []
  | some f =>
    let n := g.incomes.length
    let g' : CanonGlobal := { g with incomes := g.incomes ++ [{ kind := k, amount := x }] }
    -- L057 (reviewer D10): the record's charges by the index the making rule tags (`Charge.record`), not by the event text
    ((f.run args g' []).filter (fun c => c.record == some n)).map fun c => { c with event := event, record := none }

set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let h := g.household
  (if (m.year == 2025) && (true) then viaRecord m args g "1100 Impôt sur les revenus des capitaux mobiliers (dividendes)" .dividend (h.dividends) "household dividends" else [])
  ++ (if (m.year == 2026) && (true) then viaRecord m args g "1100 Impôt sur les revenus des capitaux mobiliers (dividendes)" .dividend (h.dividends) "household dividends" else [])
  ++ (if m.year == 2025 then MgGlobal.Y2026.ordinaryCharges25 args g else [])
  ++ (if m.year == 2026 then MgGlobal.Y2026.ordinaryCharges26 args g else [])


set_option linter.unusedVariables false in
def coCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else []

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", covers := [],
     run := fun args g _ => charges m args g ++ coCharges m args g }

def personalDividendScope25 (args : List String) (g : CanonGlobal) : Bool :=
  !args.contains "--non-resident" &&
    !(g.household.adults.zipIdx.any fun (_, index) => (adultNationality g index).resident == some false)

def personalCapital25 (source : Family) : Family :=
  if source.isFamily MgGlobal.ircmDiv then
    { source with
      run := fun args g previous =>
        if !personalDividendScope25 args g then []
        else (source.run args g previous).map fun line =>
          charge line.oecd line.tax line.base (fun _ => 0) (fun _ => 0)
            (event := line.event) (record := line.record) (level := line.level) (bearer := line.bearer) (statute := line.statute) }
  else if source.isFamily MgGlobal.ircmInt then
    { source with
      run := fun args g previous =>
        (source.run args g previous).map fun line =>
          charge line.oecd line.tax line.base MgTax.ircmBase MgTax.ircmDue
            (event := line.event) (record := line.record) (level := line.level) (bearer := line.bearer)
            (statute := "DGI CDI-LFI2025 arts. 01.04.02–04 and 01.04.08: ordinary taxable interest at 20%, taxable amount rounded down to MGA 1,000. Reported receipt taken as one withholding amount; exemptions, treaty and receipt aggregation not assessed.") }
  else source

def personalCapitalNotes25 (args : List String) (g : CanonGlobal) : List String :=
  if g.entity == .company || personalDividendScope25 args g then [] else
  if g.household.dividends > 0 || g.incomes.any (fun income => income.kind == .dividend && !income.foreign) then
    ["CDI-LFI2025 personal dividend: resident household exemption not applied to nonresident or mixed-residence households; recipient attribution and payer withholding under art. 01.01.14 II B are not assessed here."]
  else []

def roundRegistrationCharge (line : Charge) (evidence : String) (minimumDue : Int := 0) : Charge :=
  charge line.oecd line.tax line.base (fun base => toMultiple .down 1000 (pos base))
    (fun rounded => max (if line.base > 0 then minimumDue else 0) (pct 500 rounded))
    (event := line.event) (record := line.record) (level := line.level) (bearer := line.bearer) (statute := evidence)

def registrationRounding (source : Family) : Family :=
  if source.isFamily MgGlobal.regImm then
    { source with
      run := fun args g previous => (source.run args g previous).map fun line =>
        roundRegistrationCharge line "DGI CDI LFI 2025 and LFI 2026 arts. 02.01.05, 02.02.02, 02.02.39(1) and 02.02.47: 5% on the higher of stated adjusted purchase price and supplied assessed value, rounded down to MGA 1,000; MGA 20,000 minimum on a positive purchase value. Unreported adjustments and administrative valuations are not inferred." 20000 }
  else if (source.id == some MgGlobal.FamilyIds.fam4300DroitsDeMutationATitreGratuit) then
    { source with
      run := fun args g previous => ((source.run args g previous).zipIdx).map fun (line, index) =>
        match g.transfers[index]? with
        | some transfer =>
          if transfer.kind == .gift && !([Relation.child, .grandchild].contains transfer.relation) &&
            line.event == s!"transfer {index + 1} (gift)" then
            roundRegistrationCharge line "DGI CDI LFI 2025 and LFI 2026 arts. 02.01.05 and 02.03.25 II: 5% on the supplied statutory value of an ordinary proportional gift, rounded down to MGA 1,000. Special asset valuation is not inferred."
          else line
        | none => line }
  else source

def insuranceLevies (year : String) : List RecordLevy :=
  MgGlobal.K4Records12.levies25.map fun levy =>
    { levy with statute := s!"DGI CDI-LFI{year}, arts. 02.06.01–04. {levy.statute}. Declared taxable category on the annual premium and accessories net of same-year refunds; applicability and remittance are not inferred." }

def insuranceFamily (year : String) (source : Family) : Family :=
  if (source.id == some MgGlobal.FamilyIds.fam4400TaxeSurLesContratsDAssuranceAgent) then
    recordLevyFamily source.name (insuranceLevies year)
  else source

def insuranceNotes (year : String) (g : CanonGlobal) (previous : List String) : List String :=
  match readRecs g.raw .documents with
  | .list records =>
    let policies := records.zipIdx.filter fun (record, _) => TaxKernel.K.«kind».str record == "insurancePolicy"
    if policies.isEmpty then previous else
      let legacy := if year == "2025" then MgGlobal.K4Records12.notes25 g else MgGlobal.K4Records12.notes26 g
      let levies := insuranceLevies year
      let classes := levies.flatMap fun levy => levy.conds.flatMap fun cond =>
        match cond with
        | .text k values _ => if k.name == TaxKernel.K.«class».name then values else []
        | _ => []
      let unknown := policies.filterMap fun (record, index) =>
        let declared := TaxKernel.K.«class».str record
        if declared.isEmpty || classes.contains declared then none else
          some s!"Taxe sur les contrats d'assurance: not computed: document {index + 1} has no supported declared taxable class '{declared}'"
      previous.filter (fun note => !legacy.contains note) ++ recordLevyNotes levies g ++ unknown
  | _ => previous

def companyFacts (g : CanonGlobal) : Json :=
  g.raw.getObjVal? TaxKernel.K.«company».name |>.toOption |>.getD Json.null

def declaresOrdinarySyntheticCompany (args : List String) (g : CanonGlobal) : Bool :=
  let facts := companyFacts g
  if g.entity != .company || args.contains "--non-resident" ||
      TaxKernel.K.«entityKind».str g.raw == "cooperative" || g.company.flags.contains "cooperative" then false
  else
    match (facts.getObjValAs? Bool "turnoverRegime").toOption, (facts.getObjValAs? Int "turnover").toOption with
    | some true, some turnover => decide (0 ≤ turnover ∧ turnover < 400000000)
    | _, _ => false

-- L057 (reviewer D13): the IR charge carries `ir`'s chargeId (every maker: R4 citCharge and the rewrite below pass it); its
-- makers leave the event at "year" and the record relabelling above runs on household lines, where the IR family makes
-- nothing: the id alone picks the annual line, as name + event did
def ordinaryCompanyAnnualLine (line : Charge) : Bool :=
  line.isId MgGlobal.ChargeIds.ImpotSurLesRevenusPersonnesMorales

def companyCalendarLosses? (year : Nat) (facts : Json) : Option Int := do
  let ledger ← ((facts.getObjVal? TaxKernel.K.«mgCalendarYearLosses».name).bind Json.getArr?).toOption
  let amounts ← ledger.toList.mapM fun record => do
    let vintage ← (record.getObjValAs? Nat "lossYear").toOption
    let unused ← (record.getObjValAs? Int "unusedLoss").toOption
    if vintage == 0 || unused < 0 then none
    else some (if vintage < year && year - vintage <= 5 then unused else 0)
  return amounts.sum

def companyDeferredDepreciation? (facts : Json) : Option Int := do
  let record ← (facts.getObjVal? TaxKernel.K.«mgDeferredDecliningDepreciation».name).toOption
  let unused ← (record.getObjValAs? Int "eligibleUnusedAmount").toOption
  let disclosed ← (record.getObjValAs? Bool "declaredInFinancialStatementsAnnex").toOption
  let firstProfit ← (record.getObjValAs? Bool "firstProfitableExercise").toOption
  let separate ← (record.getObjValAs? Bool "notDeductedInProfit").toOption
  if unused < 0 || !disclosed || !firstProfit || !separate then none else some unused

structure CompanyIrcmReceipt where
  paid : Int
  ordinaryTaxableIncomeIncluded : Int

def companyIrcmReceipt? (args : List String) (g : CanonGlobal) : Option CompanyIrcmReceipt := do
  if g.entity != .company || args.contains "--non-resident" ||
      TaxKernel.K.«entityKind».str g.raw == "cooperative" || g.company.flags.contains "cooperative" then none else
  let receipt ← ((companyFacts g).getObjVal? TaxKernel.K.«mgRemittedIrcm».name).toOption
  let paid ← (receipt.getObjValAs? Int "ircmPaid").toOption
  let included ← (receipt.getObjValAs? Int "ordinaryTaxableIncomeIncluded").toOption
  if paid <= 0 || included <= 0 then none else
  return { paid := paid, ordinaryTaxableIncomeIncluded := included }

def ordinaryCompany (year : String) (source : Family) : Family :=
  if source.isFamily MgGlobal.corporate then
    { source with
      run := fun args g previous =>
        let lines := source.run args g previous
        if declaresOrdinarySyntheticCompany args g then lines.filter (fun line => !ordinaryCompanyAnnualLine line) else
        let facts := companyFacts g
        let startup := TaxKernel.K.«mgJanuary1Status».str facts == "notYetInExistence"
        let losses := companyCalendarLosses? g.year facts
        let deferred := if startup then 0 else (companyDeferredDepreciation? facts).getD 0
        let receipt := companyIrcmReceipt? args g
        if !startup && losses.isNone && deferred == 0 && receipt.isNone then lines else
        let offset := losses.map (fun amount => if startup then 0 else amount)
        let finalIrcmIncome := if year == "2026" then
          (receipt.map CompanyIrcmReceipt.ordinaryTaxableIncomeIncluded).getD 0 else 0
        let company := { g.company with
          lossesForward := offset.getD g.company.lossesForward
          exemptIncome := g.company.exemptIncome + finalIrcmIncome }
        let rule : CorpRule := if startup then { regime := MgGlobal.ir, step := 1000 }
          else R4.corpRule MgGlobal.ir (MgGlobal.minimumOf company) 1000
        let evidence := if startup then
          s!"DGI CDI-LFI{year} art. 01.01.14 I A: regular IR at 20% on taxable profit rounded down to MGA 1,000; no minimum collection for a taxpayer declared not yet in existence on 1 January. Eligibility for ordinary IR is not determined here."
          else s!"DGI CDI-LFI{year} art. 01.01.14 I A: regular IR at 20% on taxable profit rounded down to MGA 1,000 and the applicable annual minimum."
        let lossEvidence := if losses.isSome then
          s!" DGI CDI-LFI{year} art. 01.01.10(11°): stated unused own ordinary losses from the preceding five calendar years, excluding a prior loss contradictory to declared first-year existence."
          else ""
        lines.map fun line =>
          if !ordinaryCompanyAnnualLine line then line else
          let annual :=
            if deferred == 0 then rule.citCharge { g with company := company } (evidence ++ lossEvidence)
            else
              let afterLosses := MgGlobal.ir.taxableProfit company
              let relieved := roundStep rule.step (afterLosses - min deferred afterLosses)
              let gross := max (MgGlobal.ir.sched.tax MgGlobal.ir.round relieved) (rule.minimum company)
              let depreciationEvidence := s!" DGI CDI-LFI{year} arts. 01.01.10(2° and 11°) and 01.01.19: documented deferred declining-balance depreciation, separate from the current annuity, up to positive profit remaining after eligible losses."
              charge .cit MgGlobal.ir.name (chargeId := MgGlobal.ir.chargeId) (MgGlobal.ir.beforeLosses company) (fun _ => relieved) (fun _ => gross) 0
                (statute := evidence ++ lossEvidence ++ depreciationEvidence)
          match receipt with
          | none => annual
          | some payment =>
            if year == "2025" then
              let used := min payment.paid (max 0 (annual.gross - rule.minimum company))
              { annual with
                credit := used
                due := annual.gross - used
                statute := annual.statute ++ " DGI CDI-LFI2025 art. 01.01.14 I A: documented IRCM paid on income included in taxable profit, credited without refund or reducing IR below the applicable minimum." }
            else
              { annual with statute := annual.statute ++ " DGI CDI-LFI2026 art. 01.04.04 and Loi 2025-021 (art. 01.01.14 I A amendment): documented final IRCM; the associated income still in ordinary taxable profit is excluded from that profit, without an IR credit." } }
  else source

def companyLossNotes (g : CanonGlobal) (previous : List String) : List String :=
  if g.entity != .company then previous else
  let facts := companyFacts g
  match facts.getObjVal? TaxKernel.K.«mgCalendarYearLosses».name with
  | .error _ => previous
  | .ok _ =>
    match companyCalendarLosses? g.year facts with
    | none => previous ++ ["Ordinary IR loss schedule not computed: mgCalendarYearLosses requires an array of integer lossYear and nonnegative unusedLoss amounts; the existing aggregate input, if any, is unchanged."]
    | some amount =>
      let notes := previous.filter (· != "CGI art. 01.01.10 11°: losses carry forward 5 years; their age is not an input")
      if amount > 0 && TaxKernel.K.«mgJanuary1Status».str facts == "notYetInExistence" then
        notes ++ ["Ordinary IR prior losses not deducted: the calendar-year loss schedule conflicts with the declared January 1 nonexistence of this taxpayer."]
      else notes

def companyDepreciationNotes (g : CanonGlobal) (previous : List String) : List String :=
  if g.entity != .company then previous else
  let facts := companyFacts g
  match facts.getObjVal? TaxKernel.K.«mgDeferredDecliningDepreciation».name with
  | .error _ => previous
  | .ok _ =>
    match companyDeferredDepreciation? facts with
    | none => previous ++ ["Ordinary IR deferred depreciation not deducted: a nonnegative eligible unused amount and confirmation of annex disclosure, first profitable exercise, and no deduction in the supplied profit are required."]
    | some amount =>
      if amount > 0 && TaxKernel.K.«mgJanuary1Status».str facts == "notYetInExistence" then
        previous ++ ["Ordinary IR deferred depreciation not deducted: a prior deficit of this taxpayer conflicts with its declared January 1 nonexistence."]
      else previous

def companyNotes (year : String) (args : List String) (g : CanonGlobal) (previous : List String) : List String :=
  if declaresOrdinarySyntheticCompany args g then
    previous.filter (fun note => !(MgGlobal.corporateNotes g).contains note) ++
      [s!"DGI CDI-LFI{year} arts. 01.02.02 I and 01.02.03–05: annual impôt synthétique not computed for the declared turnover regime; the statutory closed-exercise base and applicable regulatory minimum are not determined. Separate withholding is unchanged."]
  else
    let notes := companyDepreciationNotes g (companyLossNotes g previous)
    if g.entity == .company && ((companyFacts g).getObjVal? TaxKernel.K.«mgRemittedIrcm».name).isOk &&
        (companyIrcmReceipt? args g).isNone then
      notes ++ ["Ordinary IRCM adjustment not computed: mgRemittedIrcm requires positive documented IRCM paid and the linked income still included in ordinary taxable profit; declared nonresident and cooperative contexts are not supported."]
    else notes

def withMF (m : GlobalModel) : GlobalModel :=
  let dated := if m.year == 2025 then
    { m with
      families := m.families.map personalCapital25
      unsupported := fun args g => m.unsupported args g ++ personalCapitalNotes25 args g ++ MgGlobal.Y2026.ordinaryNotes25 g }
    else m
  { dated with
    families := dated.families.map (insuranceFamily (toString dated.year) ∘ ordinaryCompany (toString dated.year) ∘ registrationRounding) ++ [family dated]
    unsupported := fun args g =>
      companyNotes (toString dated.year) args g (insuranceNotes (toString dated.year) g (dated.unsupported args g)) }

def dated : DatedModel := { MgGlobal.dated with base := withMF MgGlobal.dated.base, years := MgGlobal.dated.years.map withMF }

/-! Exact-value pins (law: LFI 2026, Loi 2025-021 `law/mg_lfi2026_loi2025-021_mef_20261127.txt`, amending art. 01.02.02 I;
CDI art. 01.01.14 I A and 01.01.10 11° in `law/mg_cdi_lfi2025_dgi_20261127.txt`). -/
def mfCo (company : Json) (profit : Int := 12345678) : CanonGlobal :=
  { id := "c", year := 2026, entity := .company, household := { id := "c" },
    company := { profit := profit, turnover := 98765432 },
    raw := Json.mkObj [("company", company)] }
-- provenance: statute (Loi 2025-021 art. 01.02.02 I «chiffre d'affaires annuel … inférieur à Ar 400 000 000»: 399 999 999 is in the synthetic regime)
#guard declaresOrdinarySyntheticCompany [] (mfCo (Json.mkObj [("turnoverRegime", true), ("turnover", (399999999 : Int))]))
-- provenance: statute (Loi 2025-021 art. 01.02.02 I: at Ar 400 000 000 the synthetic regime no longer applies)
#guard !declaresOrdinarySyntheticCompany [] (mfCo (Json.mkObj [("turnoverRegime", true), ("turnover", (400000000 : Int))]))
-- provenance: statute (art. 01.01.14 I A «20p.100», base rounded down to Ar 1 000, no minimum for a taxpayer not yet in existence on 1 January: 12 345 678 -> 12 345 000 × 20 % = 2 469 000)
#guard ((ordinaryCompany "2026" MgGlobal.corporate).run [] (mfCo (Json.mkObj [("mgJanuary1Status", "notYetInExistence")])) []).map (·.due) == [2469000]
-- provenance: statute (art. 01.01.10 11° loss of 2024 within 5 years: 12 345 678 − 1 000 000 = 11 345 678 -> 11 345 000 × 20 % = 2 269 000 > minimum 1 000 000 + 1 % × 98 765 432 = 1 987 654)
#guard ((ordinaryCompany "2026" MgGlobal.corporate).run [] (mfCo (Json.mkObj [("mgCalendarYearLosses", Json.arr #[Json.mkObj [("lossYear", (2024 : Nat)), ("unusedLoss", (1000000 : Int))]])])) []).map (·.due) == [2269000]

end MgGlobal.MF
