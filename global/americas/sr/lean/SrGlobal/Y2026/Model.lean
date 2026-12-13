import TaxKernel.Global2
import TaxKernel.Global2.Benefits
import SrGlobal.Model
import SrGlobal.Y2026.Social
import TaxKernel.Keys
import SrGlobal.FamilyIds

/-!
# SR: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/sr.json` (rows of build/bB15/gap_snapshot.json) by builder B15. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/sr_cfg.json`.

| 2025 family | 2026 |
|---|---|
| Belasting over de Toegevoegde Waarde (BTW) | same (B): BTW 10 % / 5 % (bijlage 4) / 25 % (bijlage 3), exempt bijlage 2, threshold SRD 1,000,000 as modelled: the 2026 budget to |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).
-/

namespace SrGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((SrGlobal.model.families.filter fun f => ["Belasting over de Toegevoegde Waarde (BTW)"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Inkomstenbelasting van lichamen", "Withholding tax (non-residents)", "Algemeen Pensioen premie (werkgeversaandeel)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "Belasting over de Toegevoegde Waarde (BTW)" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ "; 2026: BTW 10 % / 5 % (bijlage 4) / 25 % (bijlage 3), exempt bijlage 2, threshold SRD 1,000,000 as modelled: the 2026 budget toelichting describes the BTW line (SRD 10.54 bn) by compliance and refunds only; no BTW act or bijlage change in the SRIS 2025-26 uploads; no BTW bill at DNA. (builder B15, B)" } })
  | "2200 Algemeen Pensioen (werkgever)" =>
    .replace SrGlobal.Y2026.Social.families
  | "1100 household capital receipts" =>
    .replace [SrGlobal.Capital.capF]
  | "4100 Huurwaardebelasting (reviewer F1)" => .same "the same law in 2026: the 2026 budget keeps the base (revaluation of districts continues); no amending act (B) (reviewer F1)"
  | "1200 Inkomstenbelasting van lichamen" =>
    .replace [SrGlobal.Corporate.sourced true]
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "IB 1922 art. 34 (nil to SRD 108,000; 8/18/28/38 %), the art. 18 lid 3 costs deduction (4 %, max SRD 4,800) and the Wet AOV premium 4 % unchanged for 2026: the 2026 budget revenue chapter states no rate measure, the IB 1922 amendment bill is still pending at DNA (Nov 2026), the decree of 3.6.2026 cites the Wet Loonbelasting as last amended by S.B. 2025 no. 129. S.B. 2026 no. 47 (from 10.6.2026: employer-paid child allowance exempt to SRD 250 a child a month, max 1,000; was 125 / 500) is not modelled: no child-allowance input (research sr pit, reviewer R16, B; builder B15)",
    families := familyYear,
    absent := [{ oecd := .salesTax, why := "Not levied: the omzetbelasting ended with the BTW from 1.1.2023; the 2026 budget books only residual assessments. (builder B15)" }] ++ [{ oecd := .estate, why := "4300: not levied in 2025 and 2026: reviewer RF 2026-11-23: OECD Global Revenue Statistics (dataflow DSD_REV_COMP_GLOBAL@DF_RSGLOBAL, SUR, general government S13, heading 4300, % of GDP): 2022 0.000, 2023 0.000, 2024 0.000; nil (under 0.001 % of GDP) in every year published, so no tax is booked under this heading around the 2025-26 model years.  Grade B (dataset, no tax guide reviewed in 2026 contradicts). (reviewer X3)" }],
    notes := ["SR 2026: kernel 2.10.0 dated model; family statuses in SrGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => SrGlobal.Consumption.craftNotes g ++ SrGlobal.F1Property9.notes26 g ++ [] ++ SrGlobal.Corporate.casinoNotes g ++ droppedNotes args g ++ (SrGlobal.Y2026.Social.notes26 g ++ (if g.household.adults.any (·.wages > 0) then ["1100 S.B. 2026 no. 47: employer-paid child allowance exempt to SRD 250 a child a month (max 1,000) from 10.6.2026: no child-allowance input, wages taken net of it"] else [])) }

def modelPreHome : GlobalModel := SrGlobal.model.forYear plan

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
      ("use", Lean.Json.str "residential"), ("ownerOccupied", Lean.toJson true)]
    ++ (if zone == "" then [] else [("zone", Lean.Json.str zone)])
    ++ (match transfer with
        | some p => [("transfers", Lean.Json.arr #[Lean.Json.mkObj [("price", Lean.toJson p.price), ("firstHome", Lean.toJson p.firstHome),
            ("newBuild", Lean.toJson false), ("role", Lean.Json.str "buyer"), ("buyerType", Lean.Json.str (if p.nonResident then "nonResident" else "individual"))]])]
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

def homeFamilies : List String := ["4100 Huurwaardebelasting (reviewer F1)"]

def modelPreBenefits : GlobalModel :=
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

/-- **2026 Algemene Kinderbijslag (AKB)**: national cash child benefit (Republic of Suriname; no sub-national variation).

Official statutory and government sources:
1. **Algemene Kinderbijslagregeling 1973** (Resolutie van 27 juni 1973 No. 6245, G.B. 1973 No. 107, as amended by
   S.B. 1982 No. 99; official DNA PDF `https://www.dna.sr/media/upmaqito/algemene_kinderbijslag.pdf`,
   SHA-256 `50c583e460dd7cca2362c3162bfeb1f3d2fed2f0d1b74f2f08c85589abca2a40`):
   - Art. 1(b): *"belanghebbende: de Surinamer, tevens ingezetene zijnde, die de ouderlijke macht of voogdij
     uitoefent over zijn kinderen, als in artikel 2 lid 1 bedoeld;"*
   - Art. 2 lid 1: *"Kinderbijslag wordt aan de belanghebbende verleend voor zijn kinderen, die: a. de leeftijd van
     18 jaar nog niet hebben bereikt; b. geen bezoldigde betrekking bekleden; c. niet gehuwd zijn of gehuwd zijn geweest;"*
   - Art. 9 lid 1: *"Voor éénzelfde kind zal tegelijkertijd niet aan meer dan één persoon kinderbijslag worden uitbetaald."*
   - Art. 10 lid 3 (Gew. bij S.B. 1982 no. 99): *"De kinderbijslag bedraagt ... per maand voor ieder kind, tot een
     maximum van 4 (VIER) kinderen."*
   - Art. 15 lid 1–2: exclusion for civil servants (*landsdienaren*) and persons receiving employer child allowance.
2. **Government of Suriname announcement of 12 March 2026**
   (`https://gov.sr/regering-bespoedigt-financiele-ondersteuning-aan-samenleving/`):
   - *"Kinderbijslag wordt per eind maart verhoogd naar SRD 250, zowel voor algemene kinderbijslag als voor de
     kinderbijslag voor ambtenaren."*
   - *"De hogere inkomensgroepen, waaronder leden van de regering en hoge colleges van staat, directeuren en onder
     directeuren zijn uitgesloten van deze maatregelen."*
3. **Government of Suriname 1-year report of 16 July 2026**
   (`https://gov.sr/regering-simons-rusland-presenteert-reeks-verworvenheden-in-eerste-regeringsjaar/`):
   - *"werd de Algemene Kinderbijslag (AKB) verhoogd naar een vast bedrag van SRD 250 per maand per kind."*
4. **S.B. 2026 no. 47** (Staatsbesluit van 3 juni 2026, in force 10 juni 2026; held copy
   `y2026/research/src/sr/r16/sb_12441.pdf`, SHA-256 `0bf6b3e978cdb226607236b9947123b218707465e901b36aa6aa229e19981d51`):
   corroborates the 4-child statutory maximum in 2026 (SRD 250/child/month, max SRD 1,000/month).

Year in force: 2026 only (released 2025 model untouched). Models the 2026 in-force monthly rate annualized to a
full year: SRD 250/month × 12 = SRD 3,000/year per eligible child, capped at 4 children (SRD 12,000/year).
(Prior AKB rate from 1 July 2023 through Q1 2026 was SRD 200/month per gov.sr 14 July 2023.)

Conditions:
1. Surinamese nationality (Art. 1(b)): input flag (`national: false` or `nationality` != `"SR"` excludes; defaults
   to eligible when unstated).
2. Resident in Suriname (Art. 1(b), Art. 11): input flag (`nonResident: true`, `resident: false`, `taxResident: false`,
   `residenceCountry` != `"SR"`, or `residentMonths == 0` excludes; defaults to resident when unstated).
   For multi-adult households, eligible if the household is not excluded and at least one adult is not excluded.
3. Child under age 18 (Art. 2 lid 1(a)): modelled (`g.household.childrenUnder 18`).
4. Maximum 4 children per household (Art. 10 lid 3; S.B. 2026 no. 47): modelled (`Nat.min 4`).
5. Single benefit per child (Art. 9 lid 1): modelled (household-level benefit).
6. Child unmarried and not in salaried employment / no own income (Art. 2 lid 1(b)–(c), Art. 11 lid 1): not modelled
   (no child employment, marital-status, or income fields in `HouseholdLine`).
7. Civil-servant / employer-allowance exclusion (Art. 15 lid 1–2): not modelled (no civil-servant or employer
   child-allowance input field in `HouseholdLine`; civil servants receive the same SRD 250/child/month rate in 2026).
8. Exclusion of high-ranking state officials (12 March 2026 announcement): not modelled (no office-title field).
9. Company-only entity: excluded (`g.companyOnly`).
10. PIT/AOV treatment: booked in `benefits`, does not alter IB 1922 PIT or Wet AOV contributions. -/
def akbAnnualPerChild26 : Int := 3000

def akbMaxChildren26 : Nat := 4

private def isNonResidentObj (obj : Lean.Json) : Bool :=
  let nonRes := (obj.getObjVal? TaxKernel.K.«nonResident».name).toOption.any (fun v => v.getBool?.toOption == some true)
  let resFalse := (obj.getObjVal? TaxKernel.K.«resident».name).toOption.any (fun v => v.getBool?.toOption == some false)
  let taxResFalse := (obj.getObjVal? TaxKernel.K.«taxResident».name).toOption.any (fun v => v.getBool?.toOption == some false)
  let foreignCountry := (obj.getObjVal? TaxKernel.K.«residenceCountry».name).toOption.any fun v =>
    match v.getStr?.toOption with
    | some s => let t := s.trimAscii.toString.toUpper; t != "" && t != "SR"
    | none => false
  let zeroMonths := (obj.getObjVal? TaxKernel.K.«residentMonths».name).toOption.any (fun v => v.getInt?.toOption == some 0)
  nonRes || resFalse || taxResFalse || foreignCountry || zeroMonths

private def isNonNationalObj (obj : Lean.Json) : Bool :=
  let natFalse := (obj.getObjVal? TaxKernel.K.«national».name).toOption.any (fun v => v.getBool?.toOption == some false)
  let foreignNat := (obj.getObjVal? TaxKernel.K.«nationality».name).toOption.any fun v =>
    match v.getStr?.toOption with
    | some s => let t := s.trimAscii.toString.toUpper; t != "" && t != "SR"
    | none => false
  natFalse || foreignNat

private def isExcludedObj (obj : Lean.Json) : Bool :=
  isNonResidentObj obj || isNonNationalObj obj

def isEligibleAkbSr (g : CanonGlobal) : Bool :=
  if isExcludedObj g.raw || isExcludedObj g.household.raw then false
  else
    let adultsArr : Array Lean.Json :=
      match g.raw.getObjVal? TaxKernel.K.«adults».name with
      | .ok (.arr a) => a
      | _ =>
        match g.household.raw.getObjVal? TaxKernel.K.«adults».name with
        | .ok (.arr a) => a
        | _ => #[]
    if adultsArr.isEmpty then true
    else !(adultsArr.all isExcludedObj)

def akbAmount26 (g : CanonGlobal) : Option Int :=
  if g.companyOnly || !isEligibleAkbSr g then none
  else
    let n : Nat := Nat.min akbMaxChildren26 (g.household.childrenUnder 18)
    if n == 0 then none else some (Int.ofNat n * akbAnnualPerChild26)

def akbRule26 : BenefitRule :=
  { name := "Algemene Kinderbijslag (AKB)",
    statute := "Algemene Kinderbijslagregeling 1973 (G.B. 1973 No. 107, S.B. 1982 No. 99) arts. 1-2, 10(3); Govt of Suriname 12 March & 16 July 2026: SRD 250/month (SRD 3,000/year) per eligible resident child under age 18, max 4 children (SRD 12,000/year)",
    amount := akbAmount26 }

def model : GlobalModel := modelPreBenefits.withBenefits [akbRule26]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (SrGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((SrGlobal.model.families.filter (·.name == "1100 household capital receipts")).map (·.name)) == [SrGlobal.Capital.capF.name]

-- 2026 AKB checks: 0 vs 3 children (lead), 4/5 cap, age 18 boundary, residence, nationality, spouse swap, company, 2025 unchanged
private def mkAkbTest (ages : List Nat) (raw : Lean.Json := Lean.Json.mkObj []) (entity : EntityKind := .household) : CanonGlobal :=
  let h : HouseholdLine := { id := "akb", year := 2026, adults := [{ wages := 180000 }], children := ages.map (fun a => { age := a }), raw := raw }
  { id := "akb", entity := entity, household := h, raw := raw }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (model.computeGlobal [] (mkAkbTest [])).benefits == 0
#guard (model.computeGlobal [] (mkAkbTest [])).toJson.compress == (modelPreBenefits.computeGlobal [] (mkAkbTest [])).toJson.compress
#guard (model.computeGlobal [] (mkAkbTest [5])).benefits == 3000
#guard (model.computeGlobal [] (mkAkbTest [5, 10, 15])).benefits == 9000
#guard (model.computeGlobal [] (mkAkbTest [5, 10, 15])).total == (modelPreBenefits.computeGlobal [] (mkAkbTest [5, 10, 15])).total
#guard (model.computeGlobal [] (mkAkbTest [2, 6, 11, 17])).benefits == 12000
#guard (model.computeGlobal [] (mkAkbTest [1, 4, 8, 12, 16])).benefits == 12000
#guard (model.computeGlobal [] (mkAkbTest [18])).benefits == 0
#guard (model.computeGlobal [] (mkAkbTest [10, 18])).benefits == 3000
#guard (model.computeGlobal [] (mkAkbTest [5] (Lean.Json.mkObj [("nonResident", Lean.toJson true)]))).benefits == 0
#guard (model.computeGlobal [] (mkAkbTest [5] (Lean.Json.mkObj [("resident", Lean.toJson false)]))).benefits == 0
#guard (model.computeGlobal [] (mkAkbTest [5] (Lean.Json.mkObj [("taxResident", Lean.toJson false)]))).benefits == 0
#guard (model.computeGlobal [] (mkAkbTest [5] (Lean.Json.mkObj [("residenceCountry", Lean.toJson "NL")]))).benefits == 0
#guard (model.computeGlobal [] (mkAkbTest [5] (Lean.Json.mkObj [("residentMonths", Lean.toJson (0 : Int))]))).benefits == 0
#guard (model.computeGlobal [] (mkAkbTest [5] (Lean.Json.mkObj [("national", Lean.toJson false)]))).benefits == 0
#guard (model.computeGlobal [] (mkAkbTest [5] (Lean.Json.mkObj [("nationality", Lean.toJson "NL")]))).benefits == 0
#guard (model.computeGlobal [] (mkAkbTest [5] (Lean.Json.mkObj [("nationality", Lean.toJson "sr")]))).benefits == 3000
#guard (model.computeGlobal [] (mkAkbTest [5] (Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("resident", Lean.toJson false)], Lean.Json.mkObj []])]))).benefits == 3000
#guard (model.computeGlobal [] (mkAkbTest [5] (Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [], Lean.Json.mkObj [("resident", Lean.toJson false)]])]))).benefits == 3000
#guard (model.computeGlobal [] (mkAkbTest [5] (Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("resident", Lean.toJson false)], Lean.Json.mkObj [("nationality", Lean.toJson "NL")]])]))).benefits == 0
#guard (model.computeGlobal [] (mkAkbTest [5] (Lean.Json.mkObj []) .company)).benefits == 0
#guard (SrGlobal.model.computeGlobal [] (mkAkbTest [5, 10, 15])).benefits == 0

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["Belasting over de Toegevoegde Waarde (BTW)"].all fun n => (SrGlobal.model.families.filter (·.name == n)).length == 1
-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard SrGlobal.model.families.all fun f => (f.name == "4100 Huurwaardebelasting (reviewer F1)") == (f.id == some SrGlobal.FamilyIds.fam4100HuurwaardebelastingAgentF1)
#guard model.families.all fun f => (f.name == "4100 Huurwaardebelasting (reviewer F1)") == (f.id == some SrGlobal.FamilyIds.fam4100HuurwaardebelastingAgentF1)
end SrGlobal.Y2026

/-! ## L057 (reviewer D17 2026-12-12): the BTW family's charges all carry the BTW name
The arm "Belasting over de Toegevoegde Waarde (BTW)" used to drop charges whose tax began with a CIT, non-resident
withholding or employer pension text. `dropVacuousD17` proves that drop kept every charge for all inputs, so it is
removed; the `#guard`s check that the one base family of that name is `SrGlobal.Consumption.craftFamily`. -/
namespace SrGlobal.Consumption
open TaxKernel TaxKernel.Global

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem vatF_tax (a : List String) (g : CanonGlobal) (p : List Charge) : ∀ c ∈ vatF.run a g p, c.tax = vat.name := by
  intro c hc
  simp only [vatF, AmerCommon.vatFamily, List.mem_append] at hc
  rcases hc with h | h <;> (split at h <;> simp at h) <;> (subst h; rfl)

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem importReturnCharges_tax (a : List String) (g : CanonGlobal) (p : List Charge) : ∀ c ∈ importReturnCharges a g p, c.tax = vat.name := by
  intro c hc
  unfold importReturnCharges at hc
  dsimp only at hc
  split at hc
  · simp only [List.mem_append, List.mem_singleton] at hc
    rcases hc with h | h
    · exact vatF_tax a g p c h
    · subst h; rfl
  · exact vatF_tax a g p c hc

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem craftBasket_tax (i : CanonGlobal) (x c : Charge) (h : craftBasket i x = some c) : c.tax = x.tax := by
  unfold craftBasket at h
  dsimp only at h
  repeat' (split at h)
  all_goals (first | (cases h; done) | (cases h; rfl))

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem craftSupplies_tax (i : CanonGlobal) (x c : Charge) (h : craftSupplies i x = some c) : c.tax = x.tax := by
  unfold craftSupplies at h
  dsimp only at h
  repeat' (split at h)
  all_goals (first | (cases h; done) | (cases h; rfl))

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem ratedFamily_tax (a : List String) (g : CanonGlobal) (p : List Charge) : ∀ c ∈ ratedFamily.run a g p, c.tax = vat.name := by
  intro c hc
  simp only [ratedFamily, List.mem_filterMap] at hc
  obtain ⟨x, hx, h⟩ := hc
  have hxt := importReturnCharges_tax a g p x hx
  split at h
  · rw [craftBasket_tax g x c h, hxt]
  · split at h
    · rw [craftSupplies_tax g x c h, hxt]
    · cases h; exact hxt

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem riceRun_tax (a : List String) (g : CanonGlobal) (p : List Charge) : ∀ c ∈ riceRun a g p, c.tax = vat.name := by
  intro c hc
  unfold riceRun at hc
  dsimp only at hc
  split at hc
  · exact ratedFamily_tax a g p c hc
  · simp only [List.mem_filterMap] at hc
    obtain ⟨x, hx, h⟩ := hc
    have hxt := ratedFamily_tax _ _ p x hx
    repeat' (split at h)
    all_goals (first | (cases h; done) | (cases h; exact hxt))

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem purchaserRun_tax (a : List String) (g : CanonGlobal) (p : List Charge) : ∀ c ∈ purchaserRun a g p, c.tax = vat.name := by
  intro c hc
  unfold purchaserRun at hc
  dsimp only at hc
  repeat' (split at hc)
  all_goals (first | exact riceRun_tax a g p c hc | (simp only [List.mem_append, List.mem_singleton] at hc; rcases hc with h | h; exact riceRun_tax a g p c h; subst h; rfl))

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem invoiceRun_tax (a : List String) (g : CanonGlobal) (p : List Charge) : ∀ c ∈ invoiceRun a g p, c.tax = vat.name := by
  intro c hc
  have hp := purchaserRun_tax a g p
  unfold invoiceRun at hc
  dsimp only at hc
  repeat' (split at hc)
  all_goals first
    | exact hp c hc
    | exact hp c (List.mem_filter.mp hc).1
    | (simp only [List.mem_append, List.mem_singleton] at hc; rcases hc with h | h; exact hp c h; subst h; rfl)
    | (simp only [List.mem_map] at hc
       obtain ⟨x, hx, h⟩ := hc
       have hxt : x.tax = vat.name := by
         first
           | exact hp x hx
           | (simp only [List.mem_append, List.mem_singleton] at hx; rcases hx with h' | h'
              · exact hp x h'
              · subst h'; rfl)
       subst h
       split <;> exact hxt)

end SrGlobal.Consumption

namespace SrGlobal.Y2026
section L057D17
open TaxKernel TaxKernel.Global

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- L057 (reviewer D17): the prefix drop the BTW arm made is vacuous for all inputs. -/
theorem dropVacuousD17 : ∀ f ∈ SrGlobal.Consumption.families,
    ∀ a g p, ((f.run a g p).filter fun ch => !(["Inkomstenbelasting van lichamen", "Withholding tax (non-residents)", "Algemeen Pensioen premie (werkgeversaandeel)"].any fun t => ch.tax.startsWith t)) = f.run a g p := by
  simp only [SrGlobal.Consumption.families, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  intro a g p
  apply List.filter_taxPrefix_vacuous
  intro c hc
  rw [SrGlobal.Consumption.invoiceRun_tax a g p c hc]
  simp [SrGlobal.Consumption.vat]

-- provenance: property (L057 reviewer D17: the family the BTW arm rewrites is the one of SrGlobal.Consumption.families, so dropVacuousD17 covers it)
#guard SrGlobal.Consumption.families.map (·.name) == ["Belasting over de Toegevoegde Waarde (BTW)"] && (SrGlobal.model.families.filter (·.name == "Belasting over de Toegevoegde Waarde (BTW)")).length == 1 && SrGlobal.model.families.head?.map (·.name) == some "Belasting over de Toegevoegde Waarde (BTW)"

end L057D17
end SrGlobal.Y2026

namespace SrGlobal
open TaxKernel TaxKernel.Global

/-- SR with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end SrGlobal
