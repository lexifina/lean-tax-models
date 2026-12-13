import MzGlobal.Sub
import MzGlobal.Model
import MzGlobal.Y2026.Withholding
import TaxKernel.Keys
import TaxKernel.KeyRead
import MzGlobal.FamilyIds

/-!
# Mozambique: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/mz.json` (reviewer R3 row mz 5) by builder B3. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/mz_cfg.json`.

| 2025 family | 2026 |
|---|---|
| INSS employer 4 % | same (B): INSS TCO page read 23.11.2026 (reviewer R3 mz 5) |
| IVA, ICE, IRPC, ISV, Sisa, PIT | unknown (grade C): 2026 not read (IRPC: PwC only) |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).

L057 (reviewer D12 2026-12-12): in 1 reworked arm(s) the tax-prefix drop was vacuous and is gone: each dropped tax is made only in defs the arm's 2025 family does not reach (agentD12/vac3.py R1-R7), so the filter kept every charge.
-/

namespace MzGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((MzGlobal.model.families.filter fun f => ["2200 INSS employer contribution (4 %)"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Imposto sobre o Rendimento das Pessoas Colectivas (IRPC)", "Sisa on onerous transfers of urban buildings (2 %, paid by the acquirer)", "Imposto sobre o Valor Acrescentado", "ICE bebidas espirituosas", "ICE cervejas de malte", "ICE cigarros", "ICE vinhos"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

def fuelCharges26 (g : CanonGlobal) : List Charge :=
  (MzGlobal.ordinaryExciseLines g).flatMap fun (s,x) =>
    let factor := if s.good == .diesel && MzGlobal.MzSub.ofText x.sub == MzGlobal.MzSub.«mzArticle39VerifiedAgriculture» then 50 else 100
    let rs := MzGlobal.fuel25.map fun r => { r with
      perUnitNum := r.perUnitNum * factor
      perUnitDen := r.perUnitDen * 100
      statute := r.statute ++
        "; CICE arts. 38–39 and annex; Lei n.º 7/2025, BR n.º 248, 2.º Suplemento, art. 1: rates extended to 2027. Agricultural diesel reduction requires certified use; commencement wording and 1–14 January treatment not verified." }
    (rs.filter fun r => r.appliesTo g.year s x).map fun r => r.toCharge g.year s x

def verifiedArticle28Date (facts : SpendX) : Bool :=
  let day := dateKey facts.date.text
  decide (20260115 ≤ day ∧ day ≤ 20261231)

def pendingArticle28 (g : CanonGlobal) : List String :=
  if (MzGlobal.ordinaryExciseLines g).any (fun (spend, facts) =>
      MzGlobal.relief25 spend facts == 25 && !verifiedArticle28Date facts) then
    ["CICE art. 28 certified local production: 2026 annex amount outside the verified dated interval (15 January–31 December) not verified; no reduced amount computed for that line."]
  else []

def beverageTobaccoCharges26 (g : CanonGlobal) : List Charge :=
  (MzGlobal.ordinaryExciseLines g).flatMap fun (spend, facts) =>
    let factor := MzGlobal.relief25 spend facts
    let certifiedLocal := factor == 25 && verifiedArticle28Date facts
    let description :=
      if factor != 0 then ""
      else if spend.good == .cigarettes then "CICE art. 33(1)(e): tobacco destroyed by decision and under control of the competent authorities"
      else "CICE art. 26(2): alcoholic beverages destroyed under customs supervision"
    let rules := MzGlobal.accises.map fun rule =>
      if factor == 0 then { rule with perUnitNum := 0, advBp := 0, minNum := 0, statute := description }
      else if certifiedLocal then { rule with perUnitDen := rule.perUnitDen * 4, statute := rule.statute ++
        "; CICE art. 28 (Lei n.º 19/2022): 75% rate reduction for certified eligible local production with at least 50% local base raw materials; annex extended by Lei n.º 7/2025, art. 1." }
      else { rule with statute := rule.statute ++
        "; Lei n.º 7/2025, BR n.º 248, 2.º Suplemento, art. 1: rates extended to 2027. Commencement wording, 1–14 January treatment and other reliefs not verified." }
    R4.exciseCharges rules [spend] (strList g.raw "importedGoods")

def excise26 : Family :=
  { MzGlobal.excise with run := fun _ g _ => MzGlobal.classifiedAlcoholCharges g ++ MzGlobal.classifiedTobaccoCharges g ++
      MzGlobal.classifiedFuelCharges g ++ MzGlobal.nonIncidenceIceCharges g ++ beverageTobaccoCharges26 g ++ fuelCharges26 g }

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "2200 INSS employer contribution (4 %)" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ (if (["Retenção na fonte de IRPC sobre rendimentos de não residentes"].any fun t => ch.tax.startsWith t) then "; 2026: CIRPC art. 62(2), as published in Lei 4/2012 art. 1, BR 18 I suplemento, 23 January 2012 p. 5, read: 20% for non-residents without a permanent establishment. Lei 12/2025 art. 1, BR 248 I suplemento, 29 December 2025 p. 19, read: art. 62(2) unchanged. The new art. 62(5) digital goods/services and mobile-money commissions category at 10% is not classified by this input and is not modelled." else "; 2026: Reviewer R3: the INSS page \"Taxa contributiva TCO\" read 2026-11-23 still gives 3 % worker + 4 % employer = 7 %; the INSS legislation list (updated to Decreto 52/2026 of 3.9.2026) holds no 2025-26 instrument on the TCO rate (Decreto 20/2025: fines and interest; Decreto 52/2026: domestic-work regulation, not read). Grade B as 2025: the joint ministerial diploma fixing the rate is not held and the page carries no date. (reviewer R3 mz 5, B; builder B3)") } })
  | "5111 Imposto sobre o Valor Acrescentado" =>
    .same "CIVA art.17(1) as amended by Lei 22/2022 read: 16%; Lei 10/2025 art.1 read does not list art.17 among amendments, from 1.1.2026. Lei 3/2025 of 21 May, named in the amending-law history, remains unread: carried forward, 2026 unverified."
  | "4400 Sisa on onerous transfers of urban buildings (2 %, paid by the acquirer)" =>
    .same "Municipal SISA same regime. (Reviewer R17; builder B15, B)"
  | "1200 Imposto sobre o Rendimento das Pessoas Colectivas (IRPC)" =>
    .rework (fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(ch.isId MzGlobal.citSector10Id)).map fun ch => { ch with statute := ch.statute ++ (if (["Retenção na fonte de IRPC sobre rendimentos de não residentes"].any fun t => ch.tax.startsWith t) then "; 2026: CIRPC art. 62(2), as published in Lei 4/2012 art. 1, BR 18 I suplemento, 23 January 2012 p. 5, read: 20% for non-residents without a permanent establishment. Lei 12/2025 art. 1, BR 248 I suplemento, 29 December 2025 p. 19, read: art. 62(2) unchanged. The new art. 62(5) digital goods/services and mobile-money commissions category at 10% is not classified by this input and is not modelled." else "; 2026: CIRPC art. 61(1), Lei 4/2012 art. 1, BR 18 I suplemento, 23 January 2012 p. 5, read: general IRPC 32%. Lei 12/2025 art. 1, BR 248 I suplemento, 29 December 2025 p. 18, read: art. 61 is not among the amended articles. The Lei 20/2022 sector rate expiry remains in place; new autonomous capital gains art. 61-A is not modelled.") } })
  | "5121 Imposto sobre Consumos Específicos" =>
    .replace [excise26]
  | "4400 Imposto sobre a Sisa (property transfer tax) (reviewer X4)" => .same "unchanged in 2026: PwC WWTS Mozambique (reviewed 11.8.2026) names no 2026 change to the SISA rate or to the stamp duty table (reviewer RC2, B) (reviewer X4)"
  | _ => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun _ c => (Withholding.out26 c).toJson) "Lei 11/2025 art.1, CIRPS art.65-A table (BR 248 suplemento, 29.12.2025 p.17) read: top row with three dependants 28,275 MT, not the 2025 model's 27,275. Annual final-assessment treatment, art.54 and rent base provisions: carried forward, 2026 unverified; only the published monthly table updated.",
    families := familyYear,
    absent := [],
    notes := ["Mozambique 2026: kernel 2.10.0 dated model; family statuses in MzGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => pendingArticle28 g ++ (if g.consumption.any (fun z => z.good == .petrol || z.good == .diesel) then ["CICE arts. 38–39 and annex: standard petrol/diesel rates and certified agricultural diesel reduction only. Lei n.º 7/2025, BR n.º 248, 2.º Suplemento, arts. 1 and 4: annex extension and repeal of art. 27(4). Commencement wording, transition, other fuel classes and further reliefs not verified."] else []) ++ ["CIRPC arts. 61-A and 62(5), Lei 12/2025, read: autonomous capital gains (32%) and digital goods/services or mobile-money commissions withholding (10%) are not modelled"] ++ MzGlobal.X4Property4.notes26 g ++ [] ++ droppedNotes args g ++ (if ((MzGlobal.model.families.filter ((·.id == some MzGlobal.FamilyIds.fam1200ImpostoSobreORendimentoDasPessoas))).flatMap fun f => f.run args g []).any (fun ch => ch.statute.startsWith "CIRPC art. 61 as amended by Lei n.º 20/2022") then ["IRPC at 10 % for agriculture, aquaculture and urban transport (Lei n.º 20/2022, in force to 31.12.2025): the 2026 rate for these sectors not read: 2026 not modelled (grade C)"] else []) }

def model : GlobalModel :=
  let datedModel := MzGlobal.model.forYear plan
  { datedModel with unsupported := fun args g => MzGlobal.separateIceNotes g ++ datedModel.unsupported args g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (MzGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["2200 INSS employer contribution (4 %)", "1200 Imposto sobre o Rendimento das Pessoas Colectivas (IRPC)"].all fun n => (MzGlobal.model.families.filter (·.name == n)).length == 1
-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard MzGlobal.model.families.all fun f => (f.name == "1200 Imposto sobre o Rendimento das Pessoas Colectivas (IRPC)") == (f.id == some MzGlobal.FamilyIds.fam1200ImpostoSobreORendimentoDasPessoas)
#guard model.families.all fun f => (f.name == "1200 Imposto sobre o Rendimento das Pessoas Colectivas (IRPC)") == (f.id == some MzGlobal.FamilyIds.fam1200ImpostoSobreORendimentoDasPessoas)
end MzGlobal.Y2026

namespace MzGlobal
open TaxKernel TaxKernel.Global

/-- Mozambique with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

/-- Fixer 3, 2 Dec 2026 (X-629766e7): domestic `incomes[]` dividend and interest records of the household are the
aggregates the income-tax line taxes (CIRPS art. 57: 20 % on dividends, 10 % on term-deposit interest and, n.º 3 b),
on « os rendimentos dos títulos cotados na Bolsa de Valores de Moçambique, excepto os de títulos de dívida »): a line
given as records was taxed 0. When every dividend record says `listed` = true and no aggregate is given, the 10 % rate
applies as with `dividendsListed`. -/
def foldRecords (g : CanonGlobal) (c : HouseholdLine) : HouseholdLine :=
  if g.entity == .company then c else
  let raws := (TaxKernel.K.«incomes».arr g.raw).toList
  let divs := g.incomes.zipIdx.filter fun (r, _) => r.kind == .dividend && !r.foreign && r.amount > 0
  let d := sumInts (divs.map fun (r, _) => r.amount)
  let i := sumInts ((g.incomes.filter fun r => r.kind == .interest && !r.foreign && r.amount > 0).map (·.amount))
  if d == 0 && i == 0 then c else
  let allListed := d > 0 && c.dividends == 0 && divs.all fun (_, k) => TaxKernel.K.«listed».bool (raws.getD k Lean.Json.null)
  let raw1 := (c.raw.setObjVal! TaxKernel.K.«interest».name (Lean.toJson (c.interest + i))).setObjVal! TaxKernel.K.«dividends».name (Lean.toJson (c.dividends + d))
  { c with interest := c.interest + i, dividends := c.dividends + d,
           raw := if allListed then raw1.setObjVal! TaxKernel.K.«dividendsListed».name (Lean.Json.bool true) else raw1 }

def withRecords (m : GlobalModel) : GlobalModel := { m with route := fun g => foldRecords g (m.route g) }

def datedMF : DatedModel := { dated with base := withRecords dated.base, years := dated.years.map withRecords }

end MzGlobal
