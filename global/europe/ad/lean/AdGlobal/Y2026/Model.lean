import AdGlobal.Place
import AdGlobal.Model
import AdGlobal.Y2026.Consumption
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import AdGlobal.Social
import AdGlobal.FamilyIds

/-!
# AD: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: y2026/research/ad.json. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/ad_cfg.json`.
Employer contribution evidence refreshed from `owners/AD/ad_cfg.json` by `owners/AD/update_cass.py`.

| 2025 family | 2026 |
|---|---|
| IGI, IRNR, IS, CASS employer | unchanged (A) | same |
| PIT | unchanged (A) | |
| others | unknown | |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).

L057 (reviewer D12 2026-12-12): 3 arm(s) whose every tax-prefix drop was vacuous are `.same` again: each dropped tax is made at one site, in a def the arm's 2025 family does not reach (agentD12/vac3.py R1-R6), so the filter kept every charge and `Family.reuse` cites the evidence exactly as the arm did.
-/

namespace AdGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((AdGlobal.model.families.filter fun f => ["5111 Impost general indirecte (pass 9)", "1200 Impost sobre la renda dels no-residents fiscals (retenció) (pass 9)", "1200 Impost sobre societats (pass 9)", "2200 employer contributions (gap pass)"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Impost sobre els carburants (gasoil de calefacció)", "Impost sobre els carburants (gasoil)", "Impost sobre els carburants (gasolina 95-98)", "Impost sobre l'alcohol", "Impost sobre l'alcohol (cervesa)", "Impost sobre l'alcohol (vi)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 Impost general indirecte (pass 9)" => .replace AdGlobal.Y2026.Consumption.families
  | "1200 Impost sobre la renda dels no-residents fiscals (retenció) (pass 9)" => .same "IRNR withholding rates (Llei 94/2010 art. 15) unchanged for 2026: research ad.json, BOPA enactment list 2025-26 read (A)"
  | "1200 Impost sobre societats (pass 9)" => .same "IS 10 % and 30 % minimum (Llei 95/2010 art. 41.1, 43.2) unchanged for 2026: Llei 1/2026 amends only art. 8 (exemptions) (research ad.json, A)"
  | "2200 employer contributions (gap pass)" => .same "CASS2026 employer: ordinary7% general+8.5% retirement; eligible working retirement beneficiaries7% general only. Llei17/2008 arts100,103,205(3); no2025/2026 rate amendment; owners/AD/RETIREE_REVIEW.md"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "IRPF2025/2026: owner source corrections in AdTax/Basic.lean; CASS ordinary employee6.5%, eligible working retirement beneficiary3% (Llei17/2008 arts100,103,205); owners/AD/FIXES.md",
    families := familyYear,
    absent := [] ++ [{ oecd := .estate, why := "4300: no inheritance or gift tax in 2026: Deloitte Andorra Highlights 2026 (updated February 2026), the same wording; no Llei 1-22 of 2026 (BOPA to 28.10.2026) creates one (agents R22, R19, B) (reviewer F1)" }] ++ [{ oecd := .wealth, why := "4200: not levied in 2025 and 2026: NEEDS25 (reviewer R22): Not levied in 2025 and 2026: Deloitte Andorra Highlights 2025 (updated April 2025) and 2026 (updated February 2026), Other taxes, identical wording in both; consistent with R19 andorra-law laws.csv screen (no Llei of 2025 or 2026 creates such a tax). (reviewer F1)" }] ++ [{ oecd := .other, why := "6000: not levied in 2025 and 2026: reviewer RW1 2026-11-23: Not levied as a separate residual tax in 2025 and 2026: the Deloitte Andorra Highlights 2025 (April 2025) and 2026 (February 2026) list of other taxes names only social contributions (employer 14.5 %), the local real property tax (4100) and the real-estate transfer tax (4400), with no capital, stamp, wealth or inheritance tax; no Llei of 2025-26 creates a tax (laws.csv screen of every Llei 2025: 1-30 and 2026: 1-22). The registry row names no statute. (reviewer Y1)" }],
    notes := ["AD 2026: kernel 2.10.0 dated model; family statuses in AdGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => AdGlobal.Y2026.Consumption.unsupported g }

/-- Impost sobre la propietat immobiliària, the communal yearly tax on built property (2 Dec 2026). Comú d'Andorra
la Vella, Ordinació tributària comunal per a l'any 2026 (andorralavella.ad, read 2 Dec 2026), article 49: the tax
«grava la propietat d'un bé immoble situat al territori de la parròquia»; base «la superfície total construïda
ponderada per un índex de localització» (index 2 in six named streets, 1 in «la resta de carrers de la parròquia»);
rates «a) De 0 a 250 m²: 0,629 euros/m². b) De 251 m² a 500 m²: 1,011 euros/m². c) De 501 m² a 1.500 m²: 1,269
euros/m². d) Més de 1.501 m²: 1,514 euros/m²»; where «la unitat immobiliària coincideixi amb la residència habitual i
permanent de l'obligat tributari i sigui l'única propietat»: «a) De 0 a 100 m²: 0,381 euros/m². b) De 101 m² a
250 m²: 0,505 euros/m²», then the same; «La quota tributària no pot ser inferior a 3,40 euros per unitat
immobiliària». The quota is the rate of the band of the built area times the square metres times the index. A `home`
asset is the habitual residence; it is the only property when the household holds no other real estate asset. The
area is the asset's `areaM2` (without it nothing is booked and the line is listed); `adLocationIndex` 2 states a
street of index 2. The capital parish's ordinance is used when the asset names no parish; an asset whose `region`
names another parish is not computed (its ordinance is not held). The 40 % weighting of terraces, parking spaces
and storerooms is not applied. -/
def adAssetJson (g : CanonGlobal) (i : Nat) : Lean.Json := (TaxKernel.K.«assets».arr g.raw).toList.getD i Lean.Json.null

def adCapital (a : Asset) : Bool := [AdGlobal.AdPlace.unstated, AdGlobal.AdPlace.alv, AdGlobal.AdPlace.alvLower].contains (AdGlobal.AdPlace.ofText a.region)

/-- Rate in thousandths of a euro per square metre. -/
def adPropertyRate (area : Int) (mainSole : Bool) : Int :=
  if area > 1500 then 1514 else if area > 500 then 1269 else if area > 250 then 1011
  else if !mainSole then 629 else if area > 100 then 505 else 381

def propietatImmobiliaria26 : Family :=
  { name := "4100 Impost sobre la propietat immobiliària (Andorra la Vella)", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      let nReal := (g.assets.filter (·.kind.isRealEstate)).length
      g.assets.zipIdx.filterMap fun (a, i) =>
        if !(a.kind == .home || a.kind == .realEstate) || !adCapital a then none else
        let j := adAssetJson g i
        let area := TaxKernel.K.«areaM2».int j
        if area ≤ 0 then none else
        let idx : Int := if TaxKernel.K.«adLocationIndex».int j == 2 then 2 else 1
        let mainSole := g.entity != .company && a.kind == .home && nReal == 1
        let due := max 4 (divR .halfUp (adPropertyRate area mainSole * area * idx) 1000)
        some (flatCharge .propertyRecurrent (if mainSole then "Impost sobre la propietat immobiliària (residència habitual, única propietat)" else "Impost sobre la propietat immobiliària") due
          (event := s!"asset {i + 1}") (level := .local) (base := area)
          (statute := "Comú d'Andorra la Vella, Ordinació tributària comunal 2026 art. 49: euros per built square metre by band (0,629 / 1,011 / 1,269 / 1,514; habitual residence and only property 0,381 to 100 m², 0,505 to 250 m²) times the location index")) }

def propietatNotes26 (g : CanonGlobal) : List String :=
  let js := (TaxKernel.K.«assets».arr g.raw).toList
  (if (g.assets.zipIdx.any fun (a, i) => (a.kind == .home || a.kind == .realEstate) && adCapital a && TaxKernel.K.«areaM2».int (js.getD i Lean.Json.null) ≤ 0) then
    ["4100 Impost sobre la propietat immobiliària: an asset without areaM2 (built area) is not computed"] else []) ++
  (if g.assets.any (fun a => (a.kind == .home || a.kind == .realEstate) && !adCapital a) then
    ["4100 Impost sobre la propietat immobiliària: a property outside the parish of Andorra la Vella is not computed (the ordinance of its parish is not held)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((propietatImmobiliaria26.run [] { id := "h", household := { id := "h" }, raw := (Lean.Json.parse "{\"assets\":[{\"areaM2\":100}]}").toOption.getD Lean.Json.null, assets := [{ kind := .home, value := 300000 }] } []).map (·.due)) == [38]

-- provenance: statute (Ordinació tributària comunal 2026 d'Andorra la Vella art. 49, bands quoted above: 0,381 to 100 m² and 0,505 from 101 to 250 m² for the habitual sole residence; else 0,629 to 250 m², 1,011 from 251 to 500, 1,269 from 501 to 1.500, 1,514 above; band boundaries both sides)
#guard [(100, true), (101, true), (250, true), (251, true), (250, false), (500, false), (501, false), (1500, false), (1501, false)].map (fun (a, m) => adPropertyRate a m) == [381, 505, 505, 1011, 629, 1011, 1269, 1269, 1514]
-- provenance: statute (art. 49: quota = rate * m² * index: 1234 m², not habitual, index 2: 1,269 * 1234 * 2 = 3131,892 -> 3132 EUR; 2345 m², index 1: 1,514 * 2345 = 3550,33 -> 3550 EUR; one home of 97 m²: 0,381 * 97 = 36,957 -> 37 EUR)
#guard ((propietatImmobiliaria26.run [] { id := "h", household := { id := "h" }, raw := (Lean.Json.parse "{\"assets\":[{\"areaM2\":1234,\"adLocationIndex\":2},{\"areaM2\":2345}]}").toOption.getD Lean.Json.null, assets := [{ kind := .realEstate, value := 300000 }, { kind := .realEstate, value := 300000 }] } []).map (·.due)) == [3132, 3550]
#guard ((propietatImmobiliaria26.run [] { id := "h", household := { id := "h" }, raw := (Lean.Json.parse "{\"assets\":[{\"areaM2\":97}]}").toOption.getD Lean.Json.null, assets := [{ kind := .home, value := 300000 }] } []).map (·.due)) == [37]

/-- Decret 28/2026: «2.672,52 €» monthly, times 12, in cents. -/
def cassBase26Cents : Int := 3207024
-- provenance: statute (Decret 28/2026: 2.672,52 EUR * 12 = 32.070,24 EUR = 3 207 024 cents)
theorem cassBase26Cents_eq : cassBase26Cents = 267252 * 12 := by decide
/-- A contribution in whole euros: base in cents times a rate in percent, rounded half up (cents * pct / 100 / 100). -/
def cassDue (cents pct : Int) : Int := divR .halfUp (cents * pct) 10000
-- provenance: independent (arithmetic: 1 234 567 cents at 10 % = 1 234,567 EUR -> 1235; at 12 % = 1 481,4804 EUR -> 1481; 3 207 024 cents at 10 % = 3 207,024 -> 3207)
#guard [cassDue 1234567 10, cassDue 1234567 12, cassDue 3207024 10] == [1235, 1481, 3207]

/-- CASS self-employed contributions (2026): Llei 17/2008 arts. 101(2)(g), 101(6), 101(7), 101(8), 104(1)-(2),
and 205(3); Decret 28/2026 (BOPA núm. 8, 28 Jan 2026): "El salari global mensual mitjà cotitzat pel conjunt de
persones assalariades a la Caixa Andorrana de Seguretat Social per a l’any 2025 es fixa en 2.672,52 €."
- Annual 100 % statutory default base (art. 101(2)(g), art. 101(6) "A manca de declaració es liquida sobre la
  base del 100% del salari mensual global mitjà"): 12 * 2,672.52 = 32,070.24 EUR (3,207,024 cents).
- General branch (art. 101(8) "El percentatge de cotització a la branca general és del 10%"): 3,207 EUR.
- Retirement branch (art. 104(2) "El percentatge de cotització és del 12%"): 3,848 EUR (exempt under art. 205(3)
  for a working CASS retirement-pension beneficiary: `adCassRetirementBeneficiary` / `cassRetirement` pension
  class, unless `adCassRetirementSuspended`).
- Conditions: active self-employed adult (`selfEmployment > 0`, full year) modelled; retirement-beneficiary
  exemption via input flag; reduced/elevated prior-year income/turnover bands (25 %-137.5 %, art. 101(2)(a)-(f),
  requiring formal CASS application/declaration under art. 101(7)) and partial-year pro-rating not modelled. -/
def cassSelfEmployed26 : Family :=
  { name := "2300 CASS self-employed contributions (2026 default 100% base)", covers := [.sscSelf],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      let annualBaseCents : Int := cassBase26Cents
      let annualBaseEur : Int := 32070
      let generalDue : Int := cassDue annualBaseCents 10
      let retirementDue : Int := cassDue annualBaseCents 12
      g.household.adults.zipIdx.flatMap fun (a, i) =>
        if a.selfEmployment ≤ 0 then [] else
        let generalCharge :=
          charge .sscSelf "Cotització CASS compte propi, branca general (10 %)" annualBaseEur id
            (fun _ => generalDue) (event := s!"adult {i + 1}") (level := .social)
            (statute := "Llei 17/2008 art. 101(2)(g), 101(6), 101(8) i Decret 28/2026 (BOPA 8, 28-1-2026): base per defecte 100 % del salari global mensual mitjà (2.672,52 €/mes = 32.070,24 €/any), tipus branca general 10 %; 2026")
        if AdTax.isCassRetirementBeneficiary g.household i then [generalCharge] else
        let retirementCharge :=
          charge .sscSelf "Cotització CASS compte propi, branca jubilació (12 %)" annualBaseEur id
            (fun _ => retirementDue) (event := s!"adult {i + 1}") (level := .social)
            (statute := "Llei 17/2008 art. 104(1)-(2), 205(3) i Decret 28/2026 (BOPA 8, 28-1-2026): base per defecte 100 % del salari global mensual mitjà (2.672,52 €/mes = 32.070,24 €/any), tipus branca jubilació 12 % (exempt per a persones beneficiàries de pensió de jubilació); 2026")
        [generalCharge, retirementCharge] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((cassSelfEmployed26.run [] { id := "se", household := { id := "se", year := 2026, adults := [{ age := 40, selfEmployment := 30000 }] } } []).map (·.due)) == [3207, 3848]
#guard ((cassSelfEmployed26.run [] { id := "se_ret", household := { id := "se_ret", year := 2026, adults := [{ age := 67, selfEmployment := 30000 }], raw := (Lean.Json.parse "{\"adults\":[{\"age\":67,\"selfEmployment\":30000,\"adCassRetirementBeneficiary\":true}]}").toOption.getD Lean.Json.null } } []).map (·.due)) == [3207]
#guard ((cassSelfEmployed26.run [] { id := "w", household := { id := "w", year := 2026, adults := [{ age := 45, wages := 40000 }] } } []).map (·.due)) == []

-- provenance: statute (Decret 28/2026: 2.672,52 EUR/month * 12 = 32.070,24 EUR = 3 207 024 cents; art. 101(8) 10 % -> 3.207,024 -> 3207 EUR; art. 104(2) 12 % -> 3.848,4288 -> 3848 EUR; base reported as 32 070 EUR)
#guard ((cassSelfEmployed26.run [] { id := "se", household := { id := "se", year := 2026, adults := [{ age := 40, selfEmployment := 54321 }] } } []).map (fun c => (c.due, c.base))) == [(3207, 32070), (3848, 32070)]

def model : GlobalModel :=
  { AdGlobal.model.forYear plan with
    families := (AdGlobal.model.forYear plan).families ++ [propietatImmobiliaria26, cassSelfEmployed26],
    unsupported := fun args g => (AdGlobal.model.forYear plan).unsupported args g ++ propietatNotes26 g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (AdGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (L057 reviewer D13: on every contribution def and static contribution list of the model, picking a contribution by its typed id (`isContrib`) selects exactly the contributions its name did)
#guard [AdGlobal.Social.gxc0, AdGlobal.Social.gxc1].all fun c => (c.name == AdGlobal.Social.gxc1.name) == c.isContrib AdGlobal.Social.gxc1
#guard (AdGlobal.Social.gxContribs.map (·.1)).all fun c => (c.name == AdGlobal.Social.gxc1.name) == c.isContrib AdGlobal.Social.gxc1
#guard AdGlobal.Social.gxc1.id.isSome
-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard AdGlobal.model.families.all fun f => (f.name == "5111 Impost general indirecte (pass 9)") == (f.id == some AdGlobal.FamilyIds.fam5111ImpostGeneralIndirectePass9)
#guard model.families.all fun f => (f.name == "5111 Impost general indirecte (pass 9)") == (f.id == some AdGlobal.FamilyIds.fam5111ImpostGeneralIndirectePass9)
end AdGlobal.Y2026

namespace AdGlobal
open TaxKernel TaxKernel.Global

/-- AD with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end AdGlobal
