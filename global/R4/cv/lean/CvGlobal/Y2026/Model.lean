import CvGlobal.Model
import CvGlobal.Y2026.Corp
import TaxKernel.Global2.Benefits
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# CV: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/cv.json` (unchanged rows) by the bulk builder. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/cv_cfg.json`; social-family correction generated from `owners/CV/work/social/generator_input.json` by `owners/CV/work/fix_social.py`.

| 2025 family | 2026 |
|---|---|
| 5123 customs import duties | same (B): WTO IDB applied tariff notified for 2026 (HS 2022, member C132) read with research_m/idb5.py --year 2026 (cache customs/ |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).

L057 (reviewer D12 2026-12-12): in 1 reworked arm(s) the tax-prefix drop was vacuous and is gone: each dropped tax is made only in defs the arm's 2025 family does not reach (agentD12/vac3.py R1-R7), so the filter kept every charge.
-/

namespace CvGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((CvGlobal.model.families.filter fun f => ["5123 customs import duties"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Retenção na fonte sobre não residentes sem estabelecimento estável", "Imposto sobre o Rendimento das Pessoas Coletivas (IRPC)", "INPS employer contribution (16 %)", "Imposto sobre o Valor Acrescentado (IVA)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5123 customs import duties" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ (if (["Imposto Único sobre o Património (IUP) on onerous transfers of immovable property (3 %, on the acquirer)"].any fun t => ch.tax.startsWith t) then "; 2026: carried forward, 2026 unverified (Y26, 2026-11-26)" else "; 2026: WTO IDB applied tariff notified for 2026 (HS 2022, member C132) read with research_m/idb5.py --year 2026 (cache customs/cache/idb/C132_2026, 73 requests) for the 22 HS6 of customs/packs/cv.json and compared row by row with the 2025 notification the model uses (research_r/cmp_all_r6.py C132): 50 ... (Reviewer R6; builder B7, B)") } })
  | "5111 Imposto sobre o Valor Acrescentado (IVA)" =>
    .same "PwC Cabo Verde (Last reviewed 29.5.2026) corporate other taxes: VAT standard rate 15 %; electricity and water to private consumers 8 %. (Reviewer R13; builder B13, B)"
  | "2200 INPS employer contribution (16 %)" =>
    .same "Portaria Conjunta 28/2024 arts. 2(1)(b), 5: employer 16.0% of gross contributory remuneration; effective 17 July 2024 without annual expiry. Ordinary regime; article 2(2) exceptions not computed. Official held PDF and conditions: owners/CV/FIXES.md. OE2026 read: no amendment to this contribution."
  | "1200 Imposto sobre o Rendimento das Pessoas Coletivas (IRPC)" =>
    .replace CvGlobal.Y2026.Corp.corpFamilies
  | "4400 Imposto Único sobre o Património (IUP) on onerous transfers of immovable property (3 %, on the acquirer)" =>
    .replace CvGlobal.Y2026.Corp.transferFamilies
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "PwC Cabo Verde (Last reviewed 29.5.2026) individual taxes on personal income: 16.5 % to CVE 960,000, 23.1 % to 1,800,000, 27.5 % above, exemption CVE 220,000 (= sched, minimoExistencia of the 2025 model); employee INPS 8.5 % (corporate other taxes); SB 2026 tax measures listed by PwC touch CIT, cigarettes and property only (property reform: IUP on gains of individuals repealed, outside this PIT). (research B; builder B13)",
    families := familyYear,
    absent := [],
    notes := ["CV 2026: kernel 2.10.0 dated model; family statuses in CvGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => [] ++ droppedNotes args g ++ (CvGlobal.Y2026.Corp.unsupported26 g) }

/-- Código do IRPS (Lei n.º 78/VIII/2014 as republished by Lei n.º 116/IX/2021) art. 17.º (1) (c): gains on the
sale of shares and other securities are category E; art. 41.º: category E «é tributado pelo seu valor bruto, sem
qualquer dedução, mediante taxa liberatória»; art. 42.º (1) (d): the gains are taxable «em função do valor de
alienação ... o valor da respectiva contraprestação»; art. 51.º a): 1 % withheld, final (art. 73.º). A `disposals[]`
record of shares or bonds bears 1 % of its proceeds; a bare household `capitalGains` figure states no sale price and
is not charged. -/
def shareSales26 : Family :=
  { name := "1100 IRPS categoria E: alienação de partes sociais (1 %)", covers := [.pit],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      g.disposals.zipIdx.filterMap fun (d, i) =>
        if !(d.kind.isShares || d.kind == .bonds) || d.proceeds ≤ 0 then none else
        some (charge .pit "IRPS categoria E: alienação de partes sociais (1 % do valor de alienação)" d.proceeds id
          (fun v => divR .down v 100) (event := s!"disposal {i + 1}") (onDisposal := true) (level := .central)
          (statute := "Código do IRPS arts. 17.º (1) (c), 41.º, 42.º (1) (d), 51.º a), 73.º")) }

/-- INPS Obrigações (https://inps.cv/obrigacoes/): "Trabalhador por Conta de Própria – Contribuição mensal, fixada em 19,5%"
(1950 bp of the declared monthly base); in force 2026. -/
def seInpsRateBp : Int := 1950

/-- Decreto-Lei n.º 48/2009 (B.O. I Série n.º 44, 23 Nov 2009) arts. 4.º, 17.º, 27.º(1), 30.º;
INPS Obrigações (19.5 %) and February 2026 contribution table (minimum declared monthly base CVE 17,000,
CVE 3,315/month, CVE 39,780/year). Booked under OECD heading 2300 (self-employed social security).
Higher declared monthly base via `adults[].cvInpsMonthlyBase`; `cvRempe: true` excludes the ordinary regime. -/
def seInps26 : Family :=
  { name := "2300 INPS trabalhador por conta própria (19.5 %)", covers := [.sscSelf],
    run := fun _ g _ =>
      if g.entity == .company || (g.household.bool? "cvRempe").getD false then [] else
      let raws := (TaxKernel.K.«adults».arr g.household.raw).toList
      g.household.adults.zipIdx.filterMap fun (a, i) =>
        if a.selfEmployment ≤ 0 then none else
        let m := max 17000 (TaxKernel.K.«cvInpsMonthlyBase».int (raws.getD i Lean.Json.null))
        let due := 12 * divR .halfUp (seInpsRateBp * m) BP
        some (flatCharge .sscSelf "INPS trabalhador por conta própria (19.5 %)" due
          (event := s!"adult {i + 1}") (level := .social) (base := 12 * m)
          (statute := "Decreto-Lei n.º 48/2009 arts. 4.º, 17.º, 27.º(1), 30.º; INPS Obrigações (19.5 %) e tabela fevereiro 2026 (base mínima CVE 17.000/mês)")) }

/-- Active INPS employee or invalidity/old-age pensioner under Decreto-Lei n.º 5/2004 (B.O. I Série n.º 5,
16 Feb 2004), art. 24.º(1): «Têm direito ao abono de família e prestações complementares, os segurados activos
e os pensionistas de invalidez e velhice que tenham a seu cargo descendentes ou equiparados, próprios ou do
cônjuge...». Self-employed workers under Decreto-Lei n.º 48/2009 (B.O. I Série n.º 44, 23 Nov 2009), art. 34.º
are excluded from family benefits (material scope covers sickness, maternity/paternity/adoption, invalidity,
old-age and death only). Symmetric across all adults in the household (DL 5/2004 arts. 28.º(2), 29.º(1)). -/
def isInpsFamilyInsured (g : CanonGlobal) : Bool :=
  if g.companyOnly then false else
  let w5 := (g.household.bool? "w5Contrib").getD true
  g.household.adults.any fun a => (w5 && 0 < a.wages) || 0 < a.pension

/-- INPS Abono de Família (2026):
- Decreto-Lei n.º 5/2004 (B.O. I Série n.º 5, 16 Feb 2004, as amended by Decreto-Lei n.º 51/2005, B.O. I Série
  n.º 30, 25 Jul 2005):
  - art. 24.º(1): active insured workers and invalidity/old-age pensioners with dependent descendants;
  - art. 28.º(2), art. 29.º(1): paid once per eligible descendant per household (no double claiming);
  - art. 30.º(1)(a): descendants with «idade não superior a 15 anos» (age ≤ 15) without paid employment;
    extensions for students aged 16–25 (art. 30.º(1)(b)) and disabled descendants (art. 30.º(1)(c)) require
    annual school/medical proof (art. 33.º) and are not modelled unconditionally;
  - art. 32.º(3)–(4): «O abono de família é pago, no máximo, por quatro descendentes por segurado... Se ambos
    os progenitores forem segurados, o limite aplica-se ao conjunto dos descendentes de um e de outro e de ambos
    em comum» (household cap of 4 eligible descendants).
- Portaria Conjunta n.º 15/2022 (B.O. I Série n.º 43, 3 May 2022, p. 1066), art. 2.º: «Os montantes mensais do
  Abono de Família, a que se refere o artigo 32º do Decreto-lei nº 5/2004... são fixados em 700$00 (setecentos
  escudos), por cada beneficiário com direito reconhecido, até o limite fixado em lei» (700 × 12 = 8,400 CVE/yr;
  unchanged in force for 2026). -/
def abonoFamilia26 : BenefitRule :=
  { name := "Abono de Família (INPS)",
    statute := "Decreto-Lei n.º 5/2004 (alt. DL n.º 51/2005) arts. 24.º(1), 28.º(2), 29.º(1), 30.º(1)(a), 32.º(3)–(4); Portaria Conjunta n.º 15/2022 art. 2.º (700 CVE/mês × 12 = 8.400 CVE/ano, máx. 4 descendentes até 15 anos)",
    amount := fun g =>
      if !isInpsFamilyInsured g then none else
      let eligible := (g.household.children.filter fun ch => ch.age ≤ 15).length
      let capped := min 4 eligible
      if capped == 0 then none else some (Int.ofNat capped * 8400) }

/-- Annual Subsídio de Regresso às Aulas amount for one descendant aged 4–15 under Portaria Conjunta n.º 49/2024
(B.O. I Série n.º 116, 26 Nov 2024, p. 2361), art. 2.º(1)–(2): 2,500 CVE (ages 4–5), 3,000 CVE (ages 6–10),
3,500 CVE (ages 11–15). Ages 16–18 (4,000 CVE) require active Abono de Família and annual school proof under
Decreto-Lei n.º 51/2024 art. 36.º-B(2) and are not modelled without a student flag. -/
def regressoAulasForAge (age : Nat) : Int :=
  if 4 ≤ age && age ≤ 5 then 2500
  else if 6 ≤ age && age ≤ 10 then 3000
  else if 11 ≤ age && age ≤ 15 then 3500
  else 0

/-- INPS Subsídio de Regresso às Aulas (2026):
- Decreto-Lei n.º 51/2024 (B.O. I Série n.º 98, 18 Oct 2024):
  - art. 23.º(4): annual lump-sum benefit paid in September for school supplies;
  - art. 36.º-A(1): insured workers and pensioners with dependent descendants;
  - art. 36.º-B(1): «O subsídio de regresso às aulas não depende de requerimento e é atribuído, sem qualquer
    condicionalismo, a todos os descendentes e equiparados inscritos no sistema de proteção social obrigatória,
    com idade compreendida entre quatro e quinze anos» (no cap on number of beneficiaries per holder);
  - art. 36.º-B(2): ages 16–18 require active Abono de Família and school declaration (not modelled without flag).
- Portaria Conjunta n.º 49/2024 (B.O. I Série n.º 116, 26 Nov 2024, p. 2361), art. 2.º(1)–(2): 2,500 / 3,000 /
  3,500 CVE for ages 4–5 / 6–10 / 11–15 (in force for 2026). -/
def regressoAulas26 : BenefitRule :=
  { name := "Subsídio de Regresso às Aulas (INPS)",
    statute := "Decreto-Lei n.º 51/2024 arts. 23.º(4), 36.º-A(1), 36.º-B(1); Portaria Conjunta n.º 49/2024 art. 2.º(1) (2.500/3.000/3.500 CVE/ano para 4–5/6–10/11–15 anos, sem limite de beneficiários)",
    amount := fun g =>
      if !isInpsFamilyInsured g then none else
      let total := isum (g.household.children.map fun ch => regressoAulasForAge ch.age)
      if total ≤ 0 then none else some total }

def familyBenefits26 : List BenefitRule := [abonoFamilia26, regressoAulas26]

def model : GlobalModel :=
  ({ CvGlobal.model.forYear plan with
     families := (CvGlobal.model.forYear plan).families ++ [shareSales26, seInps26] } : GlobalModel).withBenefits
    familyBenefits26

private def mkTestGlobal (adults : List Adult) (ages : List Nat) (married : Bool := false)
    (w5 : Bool := true) (ent : EntityKind := .household) : CanonGlobal :=
  let raw := Lean.Json.mkObj [
    ("id", Lean.Json.str "test"),
    ("year", Lean.toJson (2026 : Int)),
    ("married", Lean.toJson married),
    ("w5Contrib", Lean.toJson w5)]
  { id := "test", year := 2026, entity := ent,
    household := { id := "test", year := 2026, married, adults,
                   children := ages.map fun a => { age := a }, raw } }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (model.computeGlobal [] (mkTestGlobal [{ wages := 1800000 }] [])).benefits == 0
#guard (model.computeGlobal [] (mkTestGlobal [{ wages := 1800000 }] [5, 8, 12])).benefits == 34200
#guard (model.computeGlobal [] (mkTestGlobal [{ wages := 1800000 }] [4, 6, 8, 11, 14])).benefits == 49100
#guard (model.computeGlobal [] (mkTestGlobal [{ wages := 1800000 }] [2])).benefits == 8400
#guard (model.computeGlobal [] (mkTestGlobal [{ wages := 1800000 }] [16])).benefits == 0
#guard (model.computeGlobal [] (mkTestGlobal [{ wages := 1800000 }, { wages := 0 }] [5, 8, 12] true)).benefits == 34200
#guard (model.computeGlobal [] (mkTestGlobal [{ wages := 0 }, { wages := 1800000 }] [5, 8, 12] true)).benefits == 34200
#guard (model.computeGlobal [] (mkTestGlobal [{ wages := 1800000 }, { wages := 0 }] [5, 8, 12] true)).net 1800000 ==
       (model.computeGlobal [] (mkTestGlobal [{ wages := 0 }, { wages := 1800000 }] [5, 8, 12] true)).net 1800000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (model.computeGlobal [] (mkTestGlobal [{ selfEmployment := 1800000 }] [5, 8, 12])).benefits == 0
#guard (model.computeGlobal [] (mkTestGlobal [{ pension := 600000 }] [5, 12])).benefits == 22800
#guard (model.computeGlobal [] (mkTestGlobal [{ wages := 1800000 }] [5, 8, 12] false false)).benefits == 0
#guard (model.computeGlobal [] (mkTestGlobal [{ wages := 0 }] [5, 8, 12])).benefits == 0
#guard (model.computeGlobal [] (mkTestGlobal [{ wages := 1800000 }] [5, 8, 12] false true .company)).benefits == 0

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (CvGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["5123 customs import duties"].all fun n => (CvGlobal.model.families.filter (·.name == n)).length == 1
/- O9 pins (2026 path). shareSales26: listed shares sold for 12,345,678 → CIRPS art. 51.º a) 1 %: ⌊123,456.78⌋ = 123,456.
seInps26: self-employed, no declared base → minimum 17,000/month: 1950 × 17,000 / 10000 = 3,315 → × 12 = 39,780, base 204,000.
Declared monthly base 123,457: 1950 × 123,457 / 10000 = 24,074.115 → 24,074 (half up) → × 12 = 288,888; base 12 × 123,457 = 1,481,484. -/
-- provenance: statute (CIRPS art. 51.º a) "1% (um porcento) no caso dos rendimentos a que se referem as alíneas a) a d) do nº 1, do artigo 17º"; INPS Obrigações "Contribuição mensal, fixada em 19,5%"; INPS tabela fevereiro 2026 "Remuneração Mínima Declarada: 17 000 CVE"; in force 2026)
#guard (shareSales26.run [] { id := "t", year := 2026, entity := .household, household := { id := "t", year := 2026 }, disposals := [{ kind := .listedShares, proceeds := 12345678, cost := 1 }] } []).map (·.due) == [123456]
#guard (seInps26.run [] (mkTestGlobal [{ selfEmployment := 232031 }] []) []).map (fun c => (c.due, c.base)) == [(39780, 204000)]
#guard (seInps26.run [] { id := "t", year := 2026, entity := .household, household := { id := "t", year := 2026, adults := [{ selfEmployment := 232031 }], raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("cvInpsMonthlyBase", Lean.toJson (123457 : Int))]])] } } []).map (fun c => (c.due, c.base)) == [(288888, 1481484)]
end CvGlobal.Y2026

namespace CvGlobal
open TaxKernel TaxKernel.Global

/-- CV with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem dated_base : dated.base = model := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) : yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard modelledYears dated.forYear == [2025, 2026]

end CvGlobal
