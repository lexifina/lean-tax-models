import BoGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Bolivia central TGB, Ley 843 Title VI

2026 source: official SIN compilation updated 31 October 2026, Ley 843 arts. 99-105
and DS 21789 arts. 1-8. URL, source hash, operative Spanish and complete input
conditions are recorded in owners/BO/TGB_FIX_LAW.md. The 2025 computation is
retained; its historical source verification and conditional exemption remain open.
Supplied value/assessed denotes the statutory assessment; valuation generation is
not modelled. New company-only and nonprofit scope validates the registered asset
class and statutory exemptions before computing a charge.
-/

namespace BoGlobal.Tgb
open TaxKernel TaxKernel.Global

def name : String := "Impuesto a la Transmisión Gratuita de Bienes (Ley 843 Título VI)"
def statute : String := "Ley 843 (Texto Ordenado SIN al 31.10.2026) arts. 99-103: 1 % ascendientes, descendientes y cónyuge; 10 % hermanos y sus descendientes; 20 % otros colaterales, legatarios y donatarios gratuitos; base: avalúo (art. 101), taken as the transfer's statutory value"

/-- art. 102: rate in basis points by relation; `none`: exempt (art. 103 b), non-profit institutions). -/
def rateBp : Relation → Option Int
  | .spouse | .child | .grandchild | .parent => some 100
  | .sibling | .nieceNephew => some 1000
  | .otherRelative | .unrelated => some 2000
  | .charity => none

/-- art. 99: in the object (`some true`), outside it (`some false`), not known (`none`). -/
def inObject : Option AssetKind → Option Bool
  | some .home | some .realEstate | some .land | some .vehicle | some .listedShares | some .unlistedShares
  | some .business => some true
  | some .deposits | some .bonds | some .pensionFund => some false
  | _ => none

def due (r v : Int) : Int := divR .down (r * pos v) BP


/- Owner 2026 exemption conditions, generated from owners/BO/TGB_INPUTS.json.
Official SIN compilation 31 October 2026, PDF SHA256
0214cc99697f77fa8b51d4531e3c6bc36dc061518da16ff745adedbf1e813c92.
Ley843 art103(b): "autorizadas legalmente", exclusive statutory purposes,
"en ningun caso se distribuyan directa o indirectamente", similar-purpose liquidation.
DS21789 art8(b): "a condicion que acrediten previamente" items1-3.
A known failed condition leaves ordinary art102(c) "20%" ON; missing facts are
not computed. Exception facts are per transfer; ordinary non-charity rules unchanged.
Only 2026 conditions freshly read; 2025 computation retained with year-source gap
recorded in TGB_FIX_LAW.md. No claim that an unread 2025 history was checked. -/
def nonprofitFacts (j : Lean.Json) : Option Bool :=
  let keys := ["tgbLegalAuthorization", "tgbExclusiveStatutoryPurpose",
    "tgbNoDistribution", "tgbSimilarPurposeOnLiquidation", "tgbPriorAccreditation"]
  let vals := keys.map fun k => match j.getObjVal? k with
    | .ok (.bool b) => some b
    | _ => none
  if vals.any (fun v => v == some false) then some false
  else if vals.all (fun v => v == some true) then some true
  else none

/-- Ordinary BO registration contract; an explicitly foreign registration is outside DS21789art3. -/
def registeredAbroad (j : Lean.Json) : Option Bool :=
  match j.getObjVal? TaxKernel.K.«tgbRegisteredAbroad».name with
  | .error _ => some false
  | .ok (.bool b) => some b
  | _ => none

/-- Other statutory exemptions for a legal-person beneficiary; absent flags mean ordinary private transfer. -/
def otherExemption (j : Lean.Json) : Option Bool :=
  let vals := ["tgbPublicBeneficiary", "tgbLifeInsuranceCompensation"].map fun k =>
    match j.getObjVal? k with
    | .error _ | .ok .null => some false
    | .ok (.bool b) => some b
    | _ => none
  if vals.any (fun v => v == some true) then some true
  else if vals.all (fun v => v == some false) then some false
  else none

/-- The shared company-only parser omits transfers; recover only BO2026 TGB records locally. -/
def transferInput (g : CanonGlobal) : CanonGlobal :=
  if g.year == 2026 && g.companyOnly && g.transfers.isEmpty then
    { g with transfers := (TaxKernel.K.«transfers».arr g.raw).toList.map parseTransfer }
  else g

/-- New company records must state readable kind, relation and nonnegative value/assessment. -/
def companyRecordReadable (j : Lean.Json) : Bool :=
  let kindOk := match j.getObjVal? TaxKernel.K.«kind».name with
    | .ok (.str k) => ["gift", "inheritance"].contains k
    | _ => false
  let relationOk := match j.getObjVal? TaxKernel.K.«relation».name with
    | .error _ => true -- ordinary legal-person beneficiary defaults unrelated
    | .ok (.str k) => ["spouse", "child", "grandchild", "parent", "sibling", "nieceNephew", "otherRelative", "unrelated", "charity"].contains k
    | _ => false
  let valueOk := match TaxKernel.K.«value».readNum j with | .num _ => true | _ => false
  let assessedOk := match j.getObjVal? TaxKernel.K.«assessed».name with
    | .error _ => true
    | .ok .null => true
    | _ => match TaxKernel.K.«assessed».readNum j with | .num _ => true | _ => false
  kindOk && relationOk && valueOk && assessedOk

def recipientRate (g : CanonGlobal) (t : Transfer) (i : Nat) : Option Int :=
  let raw := (TaxKernel.K.«transfers».arr g.raw).getD i Lean.Json.null
  if g.year == 2026 && g.companyOnly &&
      (!companyRecordReadable raw || !(t.relation == .unrelated || t.relation == .charity)) then none
  else if g.year == 2026 && (t.relation == .charity || g.companyOnly) then
    match registeredAbroad raw with
    | some false =>
      if otherExemption raw == some true || (t.relation == .charity && nonprofitFacts raw == some true) then none
      else if (otherExemption raw).isNone then none
      else if t.relation == .charity then
        match nonprofitFacts raw with | some false => some 2000 | _ => none
      else rateBp t.relation
    | _ => none
  else rateBp t.relation

/-- Generic business, debt and pension labels do not establish a registered-right class in the new scope. -/
def objectFor (g : CanonGlobal) (t : Transfer) (x : TransferX) : Option Bool :=
  if g.year == 2026 && (g.companyOnly || t.relation == .charity) &&
      (x.assetKind == some .business || x.assetKind == some .bonds || x.assetKind == some .pensionFund) then none
  else inObject x.assetKind

def charges (g : CanonGlobal) : List Charge :=
  let g := transferInput g
  (transfersX g).zipIdx.filterMap fun ((t, x), i) =>
    match recipientRate g t i, objectFor g t x with
    | some r, some true =>
      some (charge .estate name t.statutoryValue (fun b => pos b) (fun b => due r b)
        (event := s!"{if t.kind == .gift then "gift" else "inheritance"} {i + 1}")
        (statute := if g.year == 2026 && t.relation == .charity then
          statute ++ "; DS21789 art8(b): stated failed nonprofit condition, no art103(b) exemption (TGB_FIX_LAW.md)" else statute))
    | _, _ => none

def family : Family := { name := "4300 " ++ name, covers := [.estate], run := fun _ g _ => charges g }

def notes (g : CanonGlobal) : List String :=
  let g := transferInput g
  let unknown := (transfersX g).zipIdx.filterMap fun ((t, x), i) =>
    if ((rateBp t.relation).isSome || (g.year == 2026 && t.relation == .charity)) && (objectFor g t x).isNone then
      some (if g.year == 2026 && (g.companyOnly || t.relation == .charity) then
        s!"4300 {name}: transfer {i + 1} assetKind or registered-right class not established: not computed"
        else s!"4300 {name}: transfer {i + 1} does not say what it transfers (give \"assetKind\"): not computed")
    else none
  let charity := if g.year == 2026 then
    (transfersX g).zipIdx.filterMap fun ((t, x), i) =>
      let raw := (TaxKernel.K.«transfers».arr g.raw).getD i Lean.Json.null
      if t.relation == .charity && objectFor g t x != some false &&
          registeredAbroad raw != some true && nonprofitFacts raw != some true &&
          otherExemption raw != some true &&
          ((registeredAbroad raw).isNone || (nonprofitFacts raw).isNone || (otherExemption raw).isNone) then
        some s!"4300 {name}: transfer {i + 1}: nonprofit exemption or registration facts not established (Ley843 art103(b), DS21789 arts3/8(b)): legal authorization, exclusive statutory purposes, no distribution, similar-purpose liquidation, prior accreditation and other statutory exemptions; not computed"
      else none
    else if g.transfers.any (fun t => t.relation == .charity) then
      ["4300 " ++ name ++ ": a transfer to a non-profit institution taken as exempt (art. 103 b): its statutes must meet the condition)"] else []
  let companyNotes := if g.year == 2026 && g.companyOnly then
    let listNote := match g.raw.getObjVal? TaxKernel.K.«transfers».name with
      | .error _ | .ok .null | .ok (.arr _) => []
      | _ => ["4300 " ++ name ++ ": company transfer list unreadable (expected an array): not computed"]
    let recordNotes := (transfersX g).zipIdx.filterMap fun ((t, x), i) =>
      let raw := (TaxKernel.K.«transfers».arr g.raw).getD i Lean.Json.null
      if !companyRecordReadable raw then
        some s!"4300 {name}: company transfer {i + 1} kind, relation, value or assessment unreadable: not computed"
      else if !(t.relation == .unrelated || t.relation == .charity) then
        some s!"4300 {name}: company transfer {i + 1} uses a natural-person kinship class for a legal-person beneficiary: not computed"
      else if t.relation != .charity && objectFor g t x != some false && (registeredAbroad raw).isNone && otherExemption raw != some true then
        some s!"4300 {name}: company transfer {i + 1} registration facts unreadable (DS21789art3): not computed"
      else if t.relation != .charity && objectFor g t x != some false && registeredAbroad raw != some true && (otherExemption raw).isNone then
        some s!"4300 {name}: company transfer {i + 1} public-beneficiary or life-insurance exemption facts unreadable (Ley843art103): not computed"
      else none
    listNote ++ recordNotes
  else []
  unknown ++ charity ++ companyNotes

def t (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def hh (y : Nat) (tr : String) : CanonGlobal :=
  t ("{\"id\":\"h\",\"year\":" ++ toString y ++ ",\"household\":{\"id\":\"h\",\"adults\":[{\"age\":40}]},\"transfers\":[" ++ tr ++ "]}")
def dues (g : CanonGlobal) : List Int := (family.run [] g []).map (·.due)

-- art. 102 a) 1 %: a home of 1 000 000 inherited by a child; a gift of shares to a spouse
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues (hh 2025 "{\"kind\":\"inheritance\",\"value\":1000000,\"relation\":\"child\",\"assetKind\":\"home\"}") == [10000]
#guard dues (hh 2026 "{\"kind\":\"gift\",\"value\":300000,\"relation\":\"spouse\",\"assetKind\":\"listedShares\"}") == [3000]
-- b) 10 %: a sibling's vehicle; the avalúo (assessed) is the base when given
#guard dues (hh 2025 "{\"kind\":\"gift\",\"value\":250000,\"assessed\":200000,\"relation\":\"sibling\",\"assetKind\":\"vehicle\"}") == [20000]
-- c) 20 %: land to an unrelated legatee
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues (hh 2025 "{\"kind\":\"inheritance\",\"value\":500000,\"relation\":\"unrelated\",\"assetKind\":\"land\"}") == [100000]
-- outside the object (deposits), exempt (charity), not known (no assetKind: listed)
#guard dues (hh 2025 "{\"kind\":\"gift\",\"value\":500000,\"relation\":\"child\",\"assetKind\":\"deposits\"}") == []
#guard dues (hh 2025 "{\"kind\":\"gift\",\"value\":500000,\"relation\":\"charity\",\"assetKind\":\"home\"}") == []
#guard (notes (hh 2025 "{\"kind\":\"gift\",\"value\":500000,\"relation\":\"charity\",\"assetKind\":\"home\"}")).length == 1
#guard dues (hh 2025 "{\"kind\":\"gift\",\"value\":500000,\"relation\":\"child\"}") == []
#guard (notes (hh 2025 "{\"kind\":\"gift\",\"value\":500000,\"relation\":\"child\"}")).length == 1
#guard (notes (hh 2025 "{\"kind\":\"gift\",\"value\":500000,\"relation\":\"child\",\"assetKind\":\"home\"}")).length == 0
#guard dues (hh 2025 "") == []
-- two transfers: one charge each, rounded down (1 % of 1 234 567 = 12 345)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues (hh 2025 "{\"kind\":\"inheritance\",\"value\":1234567,\"relation\":\"parent\",\"assetKind\":\"realEstate\"},{\"kind\":\"inheritance\",\"value\":100000,\"relation\":\"nieceNephew\",\"assetKind\":\"unlistedShares\"}") == [12345, 10000]

end BoGlobal.Tgb
