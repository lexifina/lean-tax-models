import BtGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Bhutan: annual land and building tax, 2025 and 2026
Official DRC Property Tax Act 2022 (effective 1.1.2023) and Rules on that Act
(effective 1.1.2025). URLs, hashes, original quotations and all conditions:
owners/BT/PROPERTY_2025_2026.md. National tax; central revenue (Act s.5).
* ss.8,11: "0.1% on the taxable land value" / "0.1% on the taxable building value".
* s.18: "No tax shall be payable ... registered as Crown Property land ... or situated on such land".
* s.19: "A concession of 90% ... registered as Chhuzhing land".
* s.20: "A concession of 50% ... registered as Kamzhing land and under cultivation".
  Rules30,32 require local verification and approval; r.31 excludes any structures;
  r.33 excludes naturally grown trees and private forestry as cultivation.
Rates apply to both keys. Ordinary property needs no additional flag. Exceptional
land/building facts apply only to their assessed components. Combined assessments
require btBuildingAssessed to separate building and residual land. Act22-23 and
Rules35-39 allow50%traditional/70%protected building concessions with the statutory
class, whole-owner-occupation/urban conditions (owners/BT/PROPERTY_BUILDINGS.md).
Act21/Rule34 remit 90% of ordinary land tax for the owner's principal residence
in an Annexure II community; composite land concessions remain uncomputed.
Source/places/conditions: owners/BT/PROPERTY_HIGHLAND.md.
Rules14-15 exclude specified temporary animal/project shelters from building tax
unless business-licensed; physical/permit conditions: owners/BT/PROPERTY_TEMPORARY.md.
Crown status covers the whole property.
The assessed field supplies the statutory value/owner's share. No market-value
substitution. Other relief, vacant-land conditions, new-building timing, and
valuation derivation remain explicitly incomplete on both years.
-/

namespace BtGlobal.Property
open TaxKernel TaxKernel.Global Lean

def factBool (j : Json) (key : String) : Option Bool :=
  match j.getObjVal? key with
  | .ok (.bool b) => some b
  | _ => none

def crownFact (j : Json) : Option Bool :=
  match j.getObjVal? TaxKernel.K.«btCrownProperty».name with
  | .error _ => some false
  | .ok .null => some false
  | .ok (.bool b) => some b
  | _ => none

def landClass (j : Json) : Option String :=
  match j.getObjVal? TaxKernel.K.«btLandClass».name with
  | .error _ => some "ordinary"
  | .ok .null => some "ordinary"
  | .ok (.str "") => some "ordinary"
  | .ok (.str s) => some s
  | _ => none

/-- Fraction of the ordinary liability remaining, in basis points. None means
facts do not establish an assessment; it is not an exemption. -/
def payableBp (a : Asset) (j : Json) : Option Int :=
  match crownFact j with
  | none => none
  | some true => some 0
  | some false =>
    match landClass j with
    | none => none
    | some k =>
      if k == "ordinary" then some BP
      else if a.kind != .land then none
      else if k == "chhuzhing" then some 1000
      else if k == "kamzhing" then
        match factBool j "btCultivationApproved", factBool j "btHasStructures" with
        | _, some true => some BP
        | some false, _ => some BP
        | some true, some false => some 5000
        | _, _ => none
      else none

/-- Rules Annexure II: exact district/gewog/chiwog identity of the owner's
principal residence. Labels follow the official English table; cosmetic spaces
beside underscores/hyphens are normalized in the input contract. -/
def highlandAreas : List (String × String × String) :=
  [("Bumthang", "Chhoekhor", "Nangsiphel_Zangling_Zhabjethang"),
   ("Bumthang", "Chhoekhor", "Dhur_Lusibee"),
   ("Gasa", "Lunana", "Thangza_Toenchoe"),
   ("Gasa", "Lunana", "Tshozhong"),
   ("Gasa", "Lunana", "Lhedi"),
   ("Gasa", "Lunana", "Shang_Threlga_Wachey"),
   ("Gasa", "Laya", "Loong-Go"),
   ("Gasa", "Laya", "Neyloog"),
   ("Gasa", "Laya", "Toedkor"),
   ("Gasa", "Laya", "Pazhi"),
   ("Gasa", "Laya", "Chongra_Loobchag"),
   ("Haa", "Bje", "Taloong"),
   ("Haa", "Bje", "Yangthang"),
   ("Haa", "Bje", "Chempa"),
   ("Haa", "Sangbay", "Nakha_Tashigang"),
   ("Haa", "Sangbay", "Shema_Yaba"),
   ("Lhuentse", "Khoma", "Rolmateng_Tsang-Ngo"),
   ("Paro", "Tsento", "Soe_Yagsa"),
   ("Thimphu", "Lingzhi", "Chhuzarkha"),
   ("Thimphu", "Lingzhi", "Khangkid yuel"),
   ("Thimphu", "Soe", "Damgochong"),
   ("Thimphu", "Soe", "Jangothang"),
   ("Thimphu", "Soe", "Dotaapaithang"),
   ("Thimphu", "Soe", "Dozotoen"),
   ("Thimphu", "Soe", "Jomphu"),
   ("Trongsa", "Nubi", "Dharbab_Sinphoog"),
   ("Trashigang", "Merag", "Khiliphoo"),
   ("Trashigang", "Sagteng", "Tenmang"),
   ("Trashigang", "Sagteng", "Sagteng"),
   ("Trashigang", "Sagteng", "Borangmang"),
   ("Trashi Yangtse", "Boomdeling", "Pangkhar_Taphel"),
   ("Wangdue Phodrang", "Saephoog", "Boosa_Zeri"),
   ("Wangdue Phodrang", "Saephoog", "Longtoed")]

def highlandResidence (j : Json) : Option Bool :=
  match j.getObjVal? TaxKernel.K.«btHighlandPrincipalResidence».name with
  | .error _ | .ok .null => some false
  | .ok (.obj fields) =>
    let residence := Json.obj fields
    let area := (TaxKernel.K.«dzongkhag».str residence, TaxKernel.K.«gewog».str residence, TaxKernel.K.«chiwog».str residence)
    if highlandAreas.contains area then some true else none
  | _ => none

/-- Act21: 90% remission leaves10% of ordinary land tax. An eligible second
land concession is not combined until an official calculation method is read.
Only the household-owner principal-residence scope is represented here. -/
def landPayableBp (g : CanonGlobal) (a : Asset) (j : Json) : Option Int :=
  let ordinary := payableBp a j
  match highlandResidence j with
  | some false => ordinary
  | some true =>
    if g.entity != .household then none
    else if ordinary == some BP then some 1000
    else none
  | none => none

def buildingClass (j : Json) : Option String :=
  match j.getObjVal? TaxKernel.K.«btBuildingClass».name with
  | .error _ => some "ordinary"
  | .ok .null => some "ordinary"
  | .ok (.str "") => some "ordinary"
  | .ok (.str s) => some s
  | _ => none

def hasBuildingValue (j : Json) : Bool :=
  match j.getObjVal? TaxKernel.K.«btBuildingAssessed».name with
  | .error _ => false
  | .ok .null => false
  | _ => true

/-- Act22-23 and Rules35-39: remaining building liability50%/30%, only on
its assessed component. Definitions and input facts: owners/BT/PROPERTY_BUILDINGS.md. -/
def buildingBp (j : Json) : Option Int :=
  match buildingClass j with
  | some "ordinary" => some BP
  | some "traditional" =>
    match factBool j "btWholeOwnerOccupied" with
    | some true => some 5000 -- Rule35: "50% ... shall be exempted".
    | some false => some BP
    | none => none
  | some "protectedTraditional" =>
    match factBool j "btUrbanCentre" with
    | some true => some 3000 -- Rule38: "70% ... shall be exempted"; 30% remains.
    | some false => some BP
    | none => none
  | some "temporaryAnimalShelter" | some "temporaryProjectShelter" =>
    -- Act59(1), Rules14-15: "Temporary structures are non-taxable";
    -- these two specified classes exclude those "operating under a business license".
    match factBool j "btBusinessLicensed" with
    | some false => some 0
    | some true => some BP
    | none => none
  | _ => none

/-- Total statutory value, payable tax, and whether a concession was applied.
A component fraction never reduces the other component of a combined assessment. -/
def assessment (g : CanonGlobal) (a : Asset) (k : Nat) : Option (Int × Int × Bool) :=
  let j := (TaxKernel.K.«assets».arr g.raw).getD k .null
  match crownFact j with
  | none => none
  | some true => some (0, 0, true)
  | some false =>
    if a.assessed < 0 then none else
    if a.kind == .land then
      if buildingClass j != some "ordinary" then none
      else if hasBuildingValue j && (j.getObjValAs? Int "btBuildingAssessed").toOption != some 0 then none
      else match landPayableBp g a j with
        | none => none
        | some bp => some (a.assessed, divR .down (10 * a.assessed * bp) (BP * BP), bp < BP)
    else if landPayableBp g { a with kind := .land } j == some BP && buildingBp j == some BP && !hasBuildingValue j then
      some (a.assessed, divR .down (10 * a.assessed) BP, false)
    else
      match (j.getObjValAs? Int "btBuildingAssessed").toOption, buildingBp j with
      | some building, some bbp =>
        if building < 0 || building > a.assessed then none else
        -- Rule31: a positive component or an identified building class establishes a structure,
        -- including a temporary structure whose assessed value is zero.
        let landFacts := if building > 0 || buildingClass j != some "ordinary" then
          j.setObjVal! TaxKernel.K.«btHasStructures».name (toJson true) else j
        match landPayableBp g { a with kind := .land } landFacts with
        | some lbp =>
          let due := divR .down (10 * ((a.assessed - building) * lbp + building * bbp)) (BP * BP)
          some (a.assessed, due, lbp < BP || bbp < BP)
        | none => none
      | _, _ => none

def propF : Family :=
  { name := "4100 land tax and building tax (Property Tax Act 2022)", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      g.assets.zipIdx.filterMap fun (a, k) =>
        if !a.kind.isRealEstate then none else
        match assessment g a k with
        | none => none
        | some (base, due, reduced) =>
          some (charge .propertyRecurrent
            (if !reduced then "Land tax and building tax (0.1 % each)"
             else if crownFact ((TaxKernel.K.«assets».arr g.raw).getD k .null) == some true then "Land and building tax (Crown Property exempt)"
             else "Land tax and building tax (statutory concessions)")
            base id (fun _ => due)
            (event := s!"asset {k + 1}") (level := .central)
            (statute := if !reduced then "Property Tax Act of Bhutan 2022 ss. 8, 11, 59 (10)-(11), Schedule 1"
              else if highlandResidence ((TaxKernel.K.«assets».arr g.raw).getD k .null) == some true then
                "Property Tax Act of Bhutan 2022 ss. 8, 11, 18-23, 59; Rules on the Property Tax Act 2022 rr. 14-15, 30-40; 2025 and 2026"
              else if (["temporaryAnimalShelter", "temporaryProjectShelter"] : List String).contains
                  ((buildingClass ((TaxKernel.K.«assets».arr g.raw).getD k .null)).getD "") then
                "Property Tax Act of Bhutan 2022 ss. 8, 11, 18-20, 59(1); Rules on the Property Tax Act 2022 rr. 14-15, 30-33; 2025 and 2026"
              else "Property Tax Act of Bhutan 2022 ss. 8, 11, 18-23, 59; Rules on the Property Tax Act 2022 rr. 30-40; 2025 and 2026")) }

def families : List Family := [propF]
def absent : List Absent := []
def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (g.assets.zipIdx.filterMap fun (a, k) =>
    if a.kind.isRealEstate && (assessment g a k).isNone then
      some s!"4100 asset {k + 1}: statutory assessed value, component values and supported property class/condition facts required; Kamzhing needs cultivation approval/structure facts, traditional houses whole owner occupation, protected houses urban location, specified temporary shelters business-licence facts, highland remission the household owner's listed principal residence and no overlapping land concession; not computed"
    else none)
  ++ (if g.assets.any (fun a => a.kind.isRealEstate) then
    ["4100 property scope: vacant land tax (Act ss.15-17), overlapping highland/land concessions, other temporary-structure classes, new/improved-building timing and valuation derivation not modelled; assessed input must represent the owner's taxable share"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (propF.run [] { id := "t", household := { id := "t" }, assets := [{ kind := .land, value := 5000000, assessed := 2000000 }] } []).map (·.due) == [2000]
#guard (propF.run [] { id := "t", household := { id := "t" }, assets := [{ kind := .home, value := 9000000, assessed := 8000000 }] } []).map (·.due) == [8000]
#guard (propF.run [] { id := "t", household := { id := "t" }, assets := [{ kind := .home, value := 9000000, assessed := -1 }] } []).map (·.due) == []

end BtGlobal.Property
