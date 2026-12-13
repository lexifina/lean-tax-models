import HtGlobal.Model
import TaxKernel.Global2
import HtGlobal.Y2026.Pit
import HtGlobal.Y2027.Model
import TaxKernel.Keys

/-!
# Haiti: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026 + 2027)

Research: y2026/research/ht.json (key 2026 = fiscal year 2025-26). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/ht_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT | unchanged (A): FY 2025-26 under the décret du 29.9.2005 art. 149 A barème (MEF CPF report July 2026), Y2026/Pit.lean `country26` | |
| others | unknown | |
-/

namespace HtGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((HtGlobal.model.families.filter fun f => [].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Impôt sur les sociétés", "Retenues à la source (dividendes, intérêts)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 TCA" => .same "Code fiscal, décret du 19 décembre 2022, arts. 186 (dix pour cent, 10%) et 653 (1er octobre 2024): même taux national pour la clé fiscale 2025-26; consommation ordinaire au taux normal"
  | "1200 Impôt sur les sociétés" => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"
  | "1100 capital income and gains stacked on the 1.x model" => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => (country26.computeWith args c).toJson) pitEvidence,
    families := familyYear,
    absent := [{ oecd := .wealth, why := "Not levied: FY 2025-26 as in the 2025 model (no law read levies a tax on net wealth); the Code fiscal 2026 (Le Moniteur Special 48-A, 30.9.2026; Livre I, the complete code of State and communal taxes; art. 543 repeals all contrary texts) has none (research ht 13, reviewer R16, A) (builder B15)" }],
    notes := ["Haiti 2026: kernel 2.10.0 dated model; family statuses in HtGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => ["2026property/transfer/inheritance comparison beforeCodeFiscal1October2026: earlierpricedstatuteabsentfrom2025model; zeroiscoveragegap, notverifiedexemption. No2025ruleavailabletocarry. Late2026eventsroutefiscal2027; currentCodearts227/228/229/231/236ratesread, highermarket/referencevalueassumedatdeclaredprice; inheritance/vehiclesnotcomputed."] ++ droppedNotes args g }

def modelPreHome : GlobalModel := HtGlobal.model.forYear plan

/-- The standard home as property facts (2 Dec 2026). The property levies of this model read the line's "property"
object. A household line without that object that holds a home (`assets[]` kind home) or buys one (`purchases[]`
kind home) is read as the same facts: the home's assessed value where given, else its market value, as the
property's market, assessed and cadastral value; use residential, owner-occupied; its region as the zone; a purchase
as a transfer of an existing dwelling with the household as buyer (`firstHome` carried). The yearly levies are
computed on the home owned, the transfer levies on the home bought. A line with a "property" object is left as it
is. -/
def homeFacts (value assessed : Int) (zone : String) (transfer : Option Purchase) : Lean.Json :=
  let v := if assessed < 0 then value else assessed
  Lean.Json.mkObj ([("marketValue", Lean.toJson value), ("assessedValue", Lean.toJson v), ("cadastralValue", Lean.toJson v),
      ("use", Lean.Json.str "residential"), ("ownerOccupied", Lean.Json.bool true)]
    ++ (if zone == "" then [] else [("zone", Lean.Json.str zone)])
    ++ (match transfer with
        | some p => [("transfers", Lean.Json.arr #[Lean.Json.mkObj [("price", Lean.toJson p.price), ("firstHome", Lean.Json.bool p.firstHome),
            ("newBuild", Lean.Json.bool false), ("role", Lean.Json.str "buyer"), ("buyerType", Lean.Json.str (if p.nonResident then "nonResident" else "individual"))]])]
        | none => []))

def withProperty (g : CanonGlobal) (o : Lean.Json) : CanonGlobal :=
  { g with raw := match g.raw with
      | .obj _ => g.raw.setObjVal! TaxKernel.K.«property».name o
      | _ => Lean.Json.mkObj [("property", o)] }

/-- (the line as the home owned, the line as the home bought); `none` when the line is not bridged. -/
def homeLines (g : CanonGlobal) : Option (Option CanonGlobal × Option CanonGlobal) :=
  if g.entity == .company || (propObj? g.raw).isSome then none else
  let own := (g.assets.find? (·.kind == .home)).map fun a => withProperty g (homeFacts a.value a.assessed a.region none)
  let buy := (g.purchases.find? (·.kind == .home)).map fun p => withProperty g (homeFacts p.price p.assessed p.region (some p))
  if own.isNone && buy.isNone then none else some (own, buy)

def homeFamilies : List String := ["4100/4400 CFPB and transfer duties (Code fiscal 2026)"]

def modelBase26 : GlobalModel :=
  { modelPreHome with
    families := modelPreHome.families.map fun f =>
      if homeFamilies.contains f.name then
        { f with run := fun a g p =>
            match homeLines g with
            | none => f.run a g p
            | some (own, buy) =>
              (match own with | some x => (f.run a x p).filter (fun ch => ch.transfer.isNone) | none => [])
              ++ (match buy with | some x => (f.run a x p).filter (fun ch => ch.transfer.isSome) | none => []) }
      else f,
    unsupported := fun args g =>
      match homeLines g with
      | none => modelPreHome.unsupported args g
      | some (own, buy) => modelPreHome.unsupported args ((buy.orElse fun _ => own).getD g) }

/-- Contribution Foncière des Propriétés Bâties for the year before the Code fiscal (2 Dec 2026). Direction Générale
des Impôts (dgi.gouv.ht, «Contribution Foncière des Propriétés Bâties», read 2 Dec 2026): «un impôt réel, local basé
sur la valeur locative de tout immeuble»; article 2 of the décret du 5 avril 1979 as amended (décret du 28 septembre
2015) «se lit comme suit: Jusqu'à 50,000.00 gdes 6%; De 50,001.00 à 100,000.00 gdes 7%; De 100,001.00 à 150,000.00
gdes 8%; De 150,001.00 à 200,000.00 gdes 9%; Plus de 200,000.00 gdes 10%». The key 2026 is the fiscal year 2025-2026,
which ends before the Code fiscal of 30 September 2026 takes effect (1 October 2026; its 6,6 % to 11 % scale is on
the 2027 key). The valeur locative is the asset's `annualValue`; the rate of its band applies to the whole of it
(the reading the 2027 key uses for the Code's scale); without it nothing is booked and the line is listed. The
registration duty on a purchase before 1 October 2026 was not read and is not booked. -/
def cfpb26 : Family :=
  { name := "4100 Contribution Foncière des Propriétés Bâties (exercice 2025-2026)", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      g.assets.zipIdx.filterMap fun (a, i) =>
        if !(a.kind == .home || a.kind == .realEstate) || a.annualValue ≤ 0 then none else
        let v := a.annualValue
        let pct : Int := if v ≤ 50000 then 6 else if v ≤ 100000 then 7 else if v ≤ 150000 then 8 else if v ≤ 200000 then 9 else 10
        some (flatCharge .propertyRecurrent "Contribution Foncière des Propriétés Bâties" (divR .down (pct * v) 100)
          (event := s!"asset {i + 1}") (level := .local) (base := v)
          (statute := "Décret du 5 avril 1979 art. 2 as amended (décret du 28 septembre 2015): 6 / 7 / 8 / 9 / 10 % of the valeur locative by band (50,000 / 100,000 / 150,000 / 200,000 gourdes)")) }

def cfpbNotes26 (g : CanonGlobal) : List String :=
  if g.assets.any (fun a => (a.kind == .home || a.kind == .realEstate) && a.annualValue ≤ 0) then
    ["4100 Contribution Foncière des Propriétés Bâties: a building without annualValue (valeur locative) is not computed"] else []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((cfpb26.run [] { id := "h", household := { id := "h" }, assets := [{ kind := .home, value := 2000000, annualValue := 60000 }] } []).map (·.due)) == [4200]

/-- ONA old-age insurance, employer share (key 2026 = fiscal year 2025-26). Office National d'Assurance-Vieillesse
(https://newweb.ona.ht/assurances, read 4 Dec 2026, © 2026 ONA; legal framework https://newweb.ona.ht/ona/mission-cadre-legal:
Décret du 8 novembre 1965 et Loi du 28 août 1967): « Sont assurés de façon obligatoire tous les employés du secteur privé
versant, par le biais de leur entreprise, leurs cotisations à l’ONA. » « L’employé contribue à hauteur de 6 % de son
salaire et l’employeur verse également 6 %. » « Total versé au compte de l’employé : 12 % du salaire. »
No floor or ceiling is stated; the employer share matches the 6 % employee share in `HtTax.Basic` (`divR .down (600 * w) 10000`).
Private- vs public-sector status is not an input flag (all positive wages are included, matching the employee share);
voluntary self-insured contributions (12 %) and OFATMA health/work-injury contributions (no official rate reached) are not modelled. -/
def onaEmployer26 : Family :=
  let st := "Décret du 8 novembre 1965 et Loi du 28 août 1967; ONA (newweb.ona.ht/assurances, 2026): 6 % employer old-age insurance contribution on gross wages"
  { name := "2200 ONA old-age insurance (employer)", covers := [.sscEmployer],
    run := fun _ g _ =>
      if g.entity == .company then
        if g.company.payroll ≤ 0 then []
        else
          [flatCharge .sscEmployer "ONA old-age insurance (employer)"
            (AmerCommon.payrollAmount (fun w => divR .down (600 * pos w) 10000) g.company)
            (event := "payroll") (level := .social) (bearer := .entity) (base := g.company.payroll) (statute := st)]
      else
        g.household.adults.zipIdx.filterMap fun (a, i) =>
          if a.wages ≤ 0 then none else
          let w := pos a.wages
          some (flatCharge .sscEmployer "ONA old-age insurance (employer)" (divR .down (600 * w) 10000)
            (event := s!"adult {i + 1}") (level := .social) (bearer := .employer) (base := w) (statute := st)) }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((onaEmployer26.run [] { id := "h", household := { id := "h", adults := [{ age := 35, wages := 1089000 }] } } []).map (·.due)) == [65340]
#guard ((onaEmployer26.run [] { id := "h", household := { id := "h", adults := [{ age := 35, wages := 0 }] } } []).map (·.due)) == []
#guard ((onaEmployer26.run [] { id := "h", household := { id := "h", adults := [{ age := 35, wages := 1089000 }, { age := 35, wages := 544500 }] } } []).map (·.due)) == [65340, 32670]
#guard ((onaEmployer26.run [] { id := "c", entity := .company, household := { id := "c" }, company := { profit := 1000000, payroll := 1000000, employees := 2 } } []).map (·.due)) == [60000]
#guard ((onaEmployer26.run [] { id := "c", entity := .company, household := { id := "c" }, company := { profit := 1000000, payroll := 0 } } []).map (·.due)) == []

def model : GlobalModel :=
  { modelBase26 with
    families := modelBase26.families ++ [cfpb26, onaEmployer26],
    unsupported := fun args g => modelBase26.unsupported args g ++ cfpbNotes26 g }

/-- The 2027 key with the same standard-home reading as the 2026 key (2 Dec 2026): the Code fiscal families of
2027 (CFPB, transfer duties) read the line's "property" object, so a line that holds or buys a home through
`assets[]` / `purchases[]` is read as the same property facts (`homeLines`). -/
def model27 : GlobalModel :=
  let m := HtGlobal.Y2027.model
  { m with
    families := m.families.map fun f =>
      if homeFamilies.contains f.name then
        { f with run := fun a g p =>
            match homeLines g with
            | none => f.run a g p
            | some (own, buy) =>
              (match own with | some x => (f.run a x p).filter (fun ch => ch.transfer.isNone) | none => [])
              ++ (match buy with | some x => (f.run a x p).filter (fun ch => ch.transfer.isSome) | none => []) }
      else f,
    unsupported := fun args g =>
      match homeLines g with
      | none => m.unsupported args g
      | some (own, buy) => m.unsupported args ((buy.orElse fun _ => own).getD g) }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard model27.year == 2027

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (HtGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

/- Pins of the décret 1979 art. 2 bands (as amended 2015): whole valeur locative at the band rate, rounded down.
50,000 x 6 % = 3,000; 50,001 x 7 % = 3,500.07 -> 3,500; 100,000 x 7 % = 7,000; 100,001 x 8 % = 8,000.08 -> 8,000;
150,000 x 8 % = 12,000; 150,001 x 9 % = 13,500.09 -> 13,500; 200,000 x 9 % = 18,000; 200,001 x 10 % = 20,000.1 -> 20,000. -/
-- provenance: statute (DGI page «Contribution Foncière des Propriétés Bâties», décret du 5 avril 1979 art. 2 as amended by the décret du 28 septembre 2015: «Jusqu'à 50,000.00 gdes 6%; ... Plus de 200,000.00 gdes 10%»)
#guard ((cfpb26.run [] { id := "h", household := { id := "h" }, assets :=
    [50000, 50001, 100000, 100001, 150000, 150001, 200000, 200001].map (fun v => { kind := .realEstate, value := 3000000, annualValue := v }) } []).map (·.due))
  == [3000, 3500, 7000, 8000, 12000, 13500, 18000, 20000]

end HtGlobal.Y2026

namespace HtGlobal
open TaxKernel TaxKernel.Global

/-- Haiti with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model, Y2026.model27] }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem dated_base : dated.base = model := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard modelledYears dated.forYear == [2025, 2026, 2027]

end HtGlobal
