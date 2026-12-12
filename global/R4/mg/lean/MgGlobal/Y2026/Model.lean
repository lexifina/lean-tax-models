import TaxKernel.Global2
import MgGlobal.Model
import MgGlobal.Y2026.Income
import TaxKernel.WellFormed

/-!
# MG: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/mg.json` (rows of build/bW1/gap_snapshot.json) by builder W1. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/mg_cfg.json`.

| 2025 family | 2026 |
|---|---|

-/

namespace MgGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((MgGlobal.model.families.filter fun f => [].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Impôt sur les plus-values immobilières", "Impôt sur les revenus des capitaux mobiliers (dividendes)", "Impôt sur les revenus des capitaux mobiliers (intérêts)", "Impôt foncier sur la propriété bâtie", "Droit de vente d'immeubles", "Taxe sur la valeur ajoutée", "Droit d'accises (bières)", "Droit d'accises (boissons sucrées)", "Droit d'accises (cigarettes)", "Droit d'accises (eaux-de-vie)", "Droit d'accises (vins)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

/-- Published MEF Loi 2025-021, LFI 2026, art. 01.03.16 A and 01.04.04. -/
def primary26 : String := "MEF published Loi 2025-021 LFI 2026, art. 01.03.16 A: monthly IRSA 0/5/10/15/20/25%, last threshold MGA4000000; art. 01.04.04: IRCM20%, dividend allowance50%, taxable base down to MGA1000. Signed Loi2026-004 LFR2026 promulgated16July read: no replacement of these rates in income amendments. DGI CDI-LFI2026 arts01.03.16/19 read: minimumMGA3000/month and reductionMGA2000 perqualified dependant aboveMGA350000. Full dependant eligibility/recipient facts, health-versus-retirement deductions and contribution/period allocation remain qualified; investment receipt aggregation and allowance-before-base-rounding interpretation require confirmation. Sources Y26/work/y26b/sources/MG_LFI132.pdf.txt and MG_LFR132.pdf.txt."

def sched26 : Schedule := Schedule.ofList
  [(0, 0), (350000, 500), (400000, 1000), (500000, 1500), (600000, 2000), (4000000, 2500)]

-- provenance: property (well-formedness of the parameter record)
theorem sched26_valid : TaxKernel.Schedule.wf sched26 = true := by decide

def person26 (w soc : Int) (deps : Nat) : Int :=
  if w ≤ 0 then 0 else
  let allowed := min (pos soc) (MgTax.pct 1000 w)
  perPeriod 12 (fun m =>
    let b := toMultiple .down 100 (pos m)
    let red := if b > MgTax.depThreshold then MgTax.perDependant * (deps : Int) else 0
    max MgTax.minimum (sched26.tax Rule.unitDown b - red)) (w - allowed)

/-- CNaPS published CPS37: SME floor/8SME ceiling, prorated for employment duration.
  Full-year even remuneration uses RG262680 Jan-Feb,300000 Mar-Sep,315000 Oct-Dec.
  March decree2026-1352 arts1/3 read; October comes from current public SME table. -/
def smeMonth26 (i : Nat) : Int := if i < 2 then 262680 else if i < 9 then 300000 else 315000

def cnapsBase26 (w : Int) : Int :=
  if w ≤ 0 then 0 else
  perPeriodIdx 12 (fun i m => max (smeMonth26 i) (min (pos m) (8 * smeMonth26 i))) w

def cnapsWorker26 (w : Int) : Int := divR .down (cnapsBase26 w * 100) 10000

def cnapsEvidence26 : String := "CNaPS public CPS37 read: remuneration floorSME/ceiling8SME, employment-duration proration. Current api/public/sme read2026-11-26: RG262680 Jan-Feb,300000 Mar-Sep,315000 Oct-Dec. Published Decret2026-1352 actual arts1/3 March-September300000, signed2June2026; broadcast effective-date occurrence not established. General employer13%/worker1% read in CNaPS Droit de la securite sociale2015 pp88-90, carried forward, 2026 unverified for subsequent rate amendments. Full-year even monthly wages/equal company employee wages assumed; short service/bonuses, agricultural regime and organization-dependent health/FMFP rules not computed."

def employerSsc26 (name : String) (rate : Int) (evidence : String) (wageBase : Int → Int) : Family :=
  let uncapped := R4.payrollCapFamily .sscEmployer name rate (-1) evidence
  { uncapped with
    run := fun args companyOrHousehold previous => (uncapped.run args companyOrHousehold previous).map fun line =>
      charge line.oecd line.tax line.base
        (fun wage => if companyOrHousehold.entity == .company then
          (if companyOrHousehold.company.employees > 0 then perPeriod companyOrHousehold.company.employees wageBase wage else wage)
          else wageBase wage)
        (fun base => divR .down (base * rate) 10000)
        (event := line.event) (level := line.level) (bearer := line.bearer) (statute := evidence) }

/-- Loi n° 2017-025 art. 2-3 (1 % of «la masse salariale brute soumise à cotisations sociales») and Décret
n° 2018-1509 art. 3: «Le plancher ainsi que le plafond des rémunérations prévues par l'article 37 du Code de
Prévoyance Sociale s'appliquent à la collecte de la cotisation»: the levy runs on the same floored and capped base
as the CNaPS contributions. -/
def fmfp26 : Family :=
  let name := "Fonds malgache de formation professionnelle (1 %)"
  let evidence := "Loi n° 2017-025 arts. 2-3; Décret n° 2018-1509 art. 3 (floor and ceiling of CPS art. 37); Arrêté n° 911/2019"
  let uncapped := R4.payrollCapFamily .payroll name 100 (-1) evidence
  { uncapped with
    run := fun args companyOrHousehold previous => (uncapped.run args companyOrHousehold previous).map fun line =>
      charge line.oecd line.tax line.base
        (fun wage => if companyOrHousehold.entity == .company then
          (if companyOrHousehold.company.employees > 0 then perPeriod companyOrHousehold.company.employees cnapsBase26 wage else wage)
          else cnapsBase26 wage)
        (fun base => divR .down (base * 100) 10000)
        (event := line.event) (level := line.level) (bearer := line.bearer) (statute := evidence) }

def cnapsEmployer26 : Family :=
  employerSsc26 "CNaPS employer contributions (pensions, work accidents, family benefits: 13 %)" 1300 cnapsEvidence26 cnapsBase26

def smieBase26 (annual : Int) : Int :=
  perPeriodIdx 12 (fun month wage => min (pos wage) (8 * smeMonth26 month)) annual

def smieEmployer26 : Family :=
  employerSsc26 "Inter-company medical service (OSTIE / SMIE), employer contribution (5 %)" 500
    "Décret 2003-1162 art. 25 and Code du travail arts. 179, 183, 391; OSTIE Infos utiles adhérents (Antananarivo): general scheme 5% employer and 8 × M1 SME ceiling. 2026 CNaPS general SME: 262680 Jan–Feb, 300000 Mar–Sep, 315000 Oct–Dec. Representative inter-company service at the minimum, occupations and pay periods allocated evenly; actual remuneration components, SME floor, short service and alternative service/rate not calculated."
    smieBase26

/-- Existing contribution allocation is retained; only the read IRSA/IRCM calculation changes. -/
def out26 (c : Canon) : Out :=
  let old := MgTax.out c
  let useStat26 := (c.bool? "w5Contrib").getD true && (c.int? "cnapsEmployee").getD 0 == 0
  let o := if useStat26 then { old with employeeSocial := sumInts (c.adults.map (fun a => cnapsWorker26 a.wages)) } else old
  let n := c.adults.length
  let useStat := (c.bool? "w5Contrib").getD true && (c.int? "cnapsEmployee").getD 0 == 0
  let ws := c.adults.map (fun a => pos a.wages)
  let totalW := sumInts ws
  let share (i : Nat) : Int :=
    if useStat then cnapsWorker26 (c.adults.getD i {}).wages
    else if n ≤ 1 then o.employeeSocial
    else if totalW = 0 then (if i = 0 then half1 o.employeeSocial else half2 o.employeeSocial)
    else if i = 0 then o.employeeSocial - divR .down (o.employeeSocial * ws.getD 1 0) totalW
    else divR .down (o.employeeSocial * ws.getD 1 0) totalW
  let taxWith (recipient : Option Nat) : Int := sumInts (c.adults.zipIdx.map fun (adult, index) =>
    person26 adult.wages (share index) (if some index == recipient then c.childrenUnder 21 else 0))
  let tax := MgTax.taxWithDependantRecipient c taxWith
  let ircm := MgTax.ircmDue (MgTax.ircmBase c.interest)
  { o with
    incomeTax := tax + ircm,
    detail := [Out.d "irsa" tax, Out.d "ircm" ircm, Out.dStr "note" primary26],
    unsupported := o.unsupported ++ [cnapsEvidence26, "DGI CDI-LFI2026 arts01.03.16/19 primary minimum3000 and reduction2000 read. Full qualifying dependants (including students/ascendants), legal family-allowance recipient, retirement-versus-health deduction caps and payment periods remain qualified; dividend/interest exemptions, treaties and receipt aggregation not fully computed."] }

/-- Preserve the original domestic receipt selection and event; apply the read taxable base. -/
def capital26 (f : Family) (dividend : Bool) : Family :=
  { f with
    run := fun args g previous => (f.run args g previous).map fun ch =>
      charge ch.oecd ch.tax ch.base
        (fun b => toMultiple .down 1000 (if dividend then divR .down (pos b) 2 else pos b))
        (fun b => divR .down (b * 2000) 10000)
        (event := ch.event) (level := ch.level) (bearer := ch.bearer) (statute := primary26) }

/-- DGI CDI-LFI2026 art.02.03.25: ordinary gifts and suspended ordinary inheritance collection. -/
def ordinaryTransfers26 : Family :=
  { MgGlobal.mutGratuit with
    run := fun _ g _ => g.transfers.zipIdx.map fun (t, i) =>
      let descendantGift := t.kind == .gift && ([Relation.child, .grandchild].contains t.relation)
      charge .estate "Droits de mutation à titre gratuit" t.statutoryValue id
        (fun v => if descendantGift then 40000 else
          if t.kind == .gift then divR .down (500 * pos v) BP else 0)
        (event := s!"transfer {i + 1} ({if t.kind == .gift then "gift" else "inheritance"})")
        (statute := "DGI CDI-LFI2026 art02.03.25I/II read: ordinary inheritance collection suspended; ordinary inter-vivos gifts5%, direct-descendant gifts fixedMGA40000 per donee. Same rule read in CDI2025. Signed LFR2026 registration amendments concern visa tariffs, no02.03.25 substitution read. Declared natural-person relationship and ordinary domestic transfer assumed; whole-enterprise succession, charitable exemptions, adoption/legal attribution and territorial scope require separate facts.") }

/-- Read2026 rate evidence does not supply missing valuation and exemption facts. -/
def propertyBasisNotes26 (g : CanonGlobal) : List String :=
  (if g.assets.any (fun a => a.kind == .home || a.kind == .realEstate) then
    ["DGI CDI-LFI2026 arts. 10.02.01–10: IFPB 5% with a 5,000 MGA minimum per ordinary taxable building on supplied statutory annual rental value. Valuation and principal-residence or qualifying industrial adjustment, 1 January tax status, exemptions and communal forfaits are not determined."]
   else []) ++
  (if g.purchases.any (fun a => a.kind == .home || a.kind == .realEstate || a.kind == .land) then
    ["DGI CDI-LFI2026 art02.02.39(1): ordinary immovable transfer5% on expressed price plus capital charges and transferor indemnities. Current max(price,assessed) base retained; missing capital charges, judicial acquisition, corporate-property-share transfers and exemptions require separate facts. No 2026 rate change from this source."]
   else [])

def ordinaryTransfersNotes26 (g : CanonGlobal) : List String :=
  if g.transfers.isEmpty then [] else
    ["DGI CDI-LFI2026 art02.03.25I/II: ordinary inheritance collection suspended, gifts5%, direct descendants fixed40000 per declared donee. No 2026 rate reduction from the same2025 rule. Whole-enterprise inheritance/continuation undertaking, charity, adoption/territorial and recipient-attribution facts remain qualified."]

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "2200 CNaPS employer contributions (pensions, work accidents, family benefits: 13 %)" => .replace [cnapsEmployer26]
  | "3000 Fonds malgache de formation professionnelle (1 %)" => .replace [fmfp26]
  | "2200 Inter-company medical service (OSTIE / SMIE), employer contribution (5 %)" => .replace [smieEmployer26]
  | "1100 Impôt sur les revenus des capitaux mobiliers (dividendes)" => .replace [capital26 MgGlobal.ircmDiv true]
  | "1100 Impôt sur les revenus des capitaux mobiliers (intérêts)" => .replace [capital26 MgGlobal.ircmInt false]
  | "4100 Impôt foncier sur la propriété bâtie" => .same "DGI CDI-LFI2026 arts. 10.02.06 and 10.02.10: 5% of declared statutory annual rental value, minimum 5,000 MGA per ordinary taxable building; no change from the 2025 amount. Property-specific valuation, ownership/timing, exemptions and commune forfaits not determined."
  | "4400 Droit de vente d'immeubles" => .same "DGI CDI-LFI2026 art02.02.39(1)read:ordinary immovable transfer5%; pricepluscapitalcharges/indemnities. Currentmax(price,assessed)and omitted basis/exemption facts qualified; no rate change read."
  | "4300 Droits de mutation à titre gratuit" => .replace [ordinaryTransfers26]
  | "4400 Taxe sur les contrats d'assurance (reviewer W1)" => .replace [MgGlobal.K4Records12.family26]
  | _ => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"

/-- LFI2026art01.04.02(6°) adds individuals' movable disposal gains; representative shares. -/
def shareGains26 : Family :=
  { name := "1100 IRCM plus-values mobilières", covers := [.pit],
    run := fun args g _ =>
      if g.entity == .company || args.contains "--non-resident" then [] else
      (g.disposals.zipIdx.filter fun (d, _) => d.kind.isShares).map fun (d, k) =>
        charge .pit "Impôt sur les revenus des capitaux mobiliers (plus-values mobilières)"
          (pos d.gain) (fun b => toMultiple .down 1000 b)
          (fun b => divR .down (b * 2000) 10000)
          (event := s!"share disposal {k + 1}") (level := .central)
          (statute := "MEF Loi2025-021 LFI2026 art01.04.02(6°): plus-values de cession mobilières par des particuliers; art01.04.04:20%, taxableincome down to MGA1000, dividend-only50%allowance does not apply to gains. Representative resident individual shares, stated actualgain; lossaggregation, indexation, exempt/nonresident/foreignsource cases and othermovableassets not computed.") }

def shareGainsNotes26 (g : CanonGlobal) : List String :=
  if g.disposals.any (fun d => d.kind.isShares) || g.household.capitalGains != 0 then
    ["IRCM2026 movable gains: representative individual share disposals at20%, down to MGA1000 perdisposal. Scalar capitalGains without asset facts, othermovableassets, lossnetting, timing/source and exempt/nonresident cases require separate facts. LFI2026art01.04.02(6°)/01.04.04 read; detailed original CGI base provisions carried forward, 2026 unverified."] else []

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun _ c => (out26 c).toJson) (primary26 ++ "; " ++ cnapsEvidence26),
    families := familyYear,
    extra := [shareGains26],
    absent := [],
    notes := ["MG 2026: kernel 2.10.0 dated model; family statuses in MgGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => propertyBasisNotes26 g ++ ordinaryTransfersNotes26 g ++ ordinaryComparisonNotes26 g ++ shareGainsNotes26 g ++ MgGlobal.K4Records12.notes26 g ++ [] ++ droppedNotes args g ++ ([]) }

def model : GlobalModel := MgGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (MgGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end MgGlobal.Y2026

namespace MgGlobal
open TaxKernel TaxKernel.Global

/-- MG with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem dated_base : dated.base = model := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard modelledYears dated.forYear == [2025, 2026]

end MgGlobal
