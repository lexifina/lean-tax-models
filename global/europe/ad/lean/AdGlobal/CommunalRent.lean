import AdGlobal.Place
import AdGlobal.Itp
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! Andorra la Vella ordinances17December2024/18December2025,annual2025/2026,
art50: "suma de les rendes efectivament acreditades"; "fins a40.000euros ...3%",
"a partir de40.001euros ...4%". Whole annual base per recipient, not per property.
Tourist dwelling/manager/management contracts excluded by art50(1). Gross receipts
are distinct from national IRPF net property income. Sources, hashes, exact quotes
and conditions: owners/AD/COMMUNAL_RENT_REVIEW.md. Integer-euro interface only. -/
namespace AdGlobal.CommunalRent
open Lean TaxKernel TaxKernel.Global

def rentalClass (j : Json) : String := TaxKernel.K.«adCommunalRentClass».str j "ordinary"
def excluded (j : Json) : Bool :=
  ["touristDwelling", "touristManager", "touristManagementContract", "publicInstitution", "internationalNonprofitBody"].contains (rentalClass j)
def classKnown (j : Json) : Bool := ["ordinary", "sublease", "management"].contains (rentalClass j)
def alv (a : Asset) : Bool := [AdGlobal.AdPlace.alv].contains (AdGlobal.AdPlace.ofText a.region)

def whole (j : Json) (key : String) : Option Int :=
  match j.getObjVal? key with
  | .ok (.num n) =>
    let d : Int := (10 : Int) ^ n.exponent
    if n.mantissa >= 0 && n.mantissa % d == 0 then some (n.mantissa / d) else none
  | _ => none

def has (j : Json) (key : String) : Bool :=
  match j.getObjVal? key with
  | .ok _ => true
  | .error _ => false

def lease (a : Asset) (j : Json) : Bool :=
  a.kind.isRealEstate && (TaxKernel.K.«let».bool j || TaxKernel.K.«rent».hasEntry j)

def rent (j : Json) : Option Int :=
  if TaxKernel.K.«adCommunalRentUnresolved».bool j then none else
  if TaxKernel.K.«rent».hasEntry j then whole j "rent"
  else if TaxKernel.K.«let».bool j then whole j "annualValue" else none

def person (g : CanonGlobal) (a : Asset) : Nat := if g.entity == .company then 0 else a.person

def personKnown (g : CanonGlobal) (a : Asset) (j : Json) : Bool :=
  if g.entity == .company then true else
  a.person < g.household.adults.length &&
    (if TaxKernel.K.«person».hasEntry j then (whole j "person").isSome else true)

def known (g : CanonGlobal) (a : Asset) (j : Json) : Bool :=
  alv a && classKnown j && (rent j).isSome && personKnown g a j

def blocked (g : CanonGlobal) (who : Nat) : Bool :=
  g.assets.zipIdx.any fun (a,i) =>
    let j := assetJson g i
    lease a j && !excluded j && person g a == who && !known g a j

def baseFor (g : CanonGlobal) (who : Nat) : Int :=
  (g.assets.zipIdx.foldl (fun acc (a,i) =>
    let j := assetJson g i
    if lease a j && !excluded j && person g a == who && known g a j
    then acc + (rent j).getD 0 else acc) 0)

def people (g : CanonGlobal) : List Nat := List.range (if g.entity == .company then 1 else g.household.adults.length)

def charges (g : CanonGlobal) : List Charge :=
  if !(g.year == 2025 || g.year == 2026) then [] else
  (people g).filterMap fun who =>
    let base := baseFor g who
    if blocked g who || base == 0 then none else
    some (charge (if g.entity == .company then .cit else .pit)
      "Impost sobre els rendiments arrendataris (Andorra la Vella)" base id
      (fun v => divR .halfUp (v * (if v <= 40000 then 300 else 400)) 10000)
      (event := s!"rental recipient {who+1}") (level := .local)
      (statute := s!"Andorra la Vella ordinacio tributaria{g.year},art50(1)-(6); total accrued annual rent;3%through40000,4%from40001"))

def unsupported (g : CanonGlobal) : List String :=
  (g.assets.zipIdx.flatMap fun (a,i) =>
    let j := assetJson g i
    if !a.kind.isRealEstate || excluded j then [] else
    if !lease a j then
      (if a.annualValue >= 0 then [s!"ALV rental asset {i+1}: annual valuation alone does not establish actual accrued rent; levy not computed"] else [])
    else if !alv a then [s!"ALV rental asset {i+1}: communal rent levy for missing/unhandled parish not computed; recipient base unresolved"]
    else if !classKnown j then [s!"ALV rental asset {i+1}: stated rental class not computed"]
    else if !personKnown g a j then [s!"ALV rental asset {i+1}: recipient index missing from household or malformed; not computed"]
    else if (rent j).isNone then [s!"ALV rental asset {i+1}: current annual accrued rent missing, negative, fractional or unresolved; not computed"]
    else []) ++
  ((people g).filterMap fun who =>
    if blocked g who && baseFor g who > 0 then
      some s!"ALV rental recipient {who+1}: complete parish annual base unresolved; known components left uncomputed"
    else none) ++
  (if g.entity == .household && g.assets.zipIdx.any (fun (a,i) => lease a (assetJson g i) && !excluded (assetJson g i)) then
    ["ALV communal gross rents do not establish the separate national IRPF net property-income base; net-income and actual paid-credit facts remain separate"] else [])

def family : Family :=
  { name := "Andorra la Vella communal accrued-rental income", covers := [.pit,.cit], run := fun _ g _ => charges g }
def model (m : GlobalModel) : GlobalModel :=
  let extended := { m with families := m.families ++ [family] }
  { extended with unsupported := fun args g => m.unsupported args g ++ unsupported g }
def dated (d : DatedModel) : DatedModel := { base := model d.base, years := d.years.map model }
/-! O6C probe pins (13 Dec 2026), 2026 key. Text: Andorra la Vella ordinacio tributaria 2026 art. 50(5),
owners/AD/sources/alv_tax2026.pdf (sha256 81dcae11..., COMMUNAL_RENT_REVIEW.md). Expected values: rent x rate, half-up to euros. -/
def o6cDue (rentEur : Nat) : List Int :=
  match (Json.parse ("{\"schema\":\"global/2.0\",\"year\":2026,\"id\":\"p\",\"household\":{\"adults\":[{\"wages\":40000}]},\"assets\":[{\"kind\":\"home\",\"value\":200000,\"region\":\"Andorra la Vella\",\"rent\":" ++ toString rentEur ++ "}]}")).bind parseGlobal with
  | .ok g => (charges g).map (·.due) | .error _ => [-1]
-- provenance: statute (art. 50(5) «fins a 40.000 euros és del 3 %»: 40000 x 3 % = 1200; 25000 x 3 % = 750; 37501 x 3 % = 1125.03 -> 1125)
#guard o6cDue 40000 == [1200]
#guard o6cDue 25000 == [750]
#guard o6cDue 37501 == [1125]
-- provenance: statute (art. 50(5) «a partir de 40.001 euros ... 4%»: 40001 x 4 % = 1600.04 -> 1600; 57813 x 4 % = 2312.52 -> 2313)
#guard o6cDue 40001 == [1600]
#guard o6cDue 57813 == [2313]
-- provenance: property (a rent written 40000.0 is the whole amount 40000 -> 3 % = 1200)
#guard (match (Json.parse "{\"schema\":\"global/2.0\",\"year\":2026,\"id\":\"p\",\"household\":{\"adults\":[{\"wages\":40000}]},\"assets\":[{\"kind\":\"home\",\"value\":200000,\"region\":\"Andorra la Vella\",\"rent\":40000.0}]}").bind parseGlobal with
  | .ok g => (charges g).map (·.due) | .error _ => [-1]) == [1200]
end AdGlobal.CommunalRent
