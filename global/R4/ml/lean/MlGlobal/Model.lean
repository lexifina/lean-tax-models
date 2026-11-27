import MlTax.Legacy
import MlGlobal.Consumption
import MlGlobal.Corporate
import MlGlobal.MineProfit
import MlGlobal.Other
import MlGlobal.Transfers
import MlGlobal.Capital
import MlGlobal.Social
import MlGlobal.Property
import MlGlobal.Absent
import MlGlobal.Customs
import MlGlobal.Solidarity
import MlGlobal.Iscp
import MlGlobal.Flows
import MlGlobal.Z1Records4

/-! # ML: kernel-2.0 model (generated; families one file each, DESIGN.md §6) -/

namespace MlGlobal
open TaxKernel TaxKernel.Global

private def mergeShareFact (outer inner : Lean.Json) (key : String) : Lean.Json :=
  let put := fun (value : Lean.Json) => match inner with
    | .obj _ => inner.setObjVal! key value
    | _ => Lean.Json.mkObj [(key, value)]
  match outer.getObjVal? key, inner.getObjVal? key with
  | .ok value, .error _ => put value
  | .ok value, .ok localValue => if value.compress == localValue.compress then inner else put .null
  | _, _ => inner

private theorem mergeShareFact_self (raw : Lean.Json) (key : String) : mergeShareFact raw raw key = raw := by
  unfold mergeShareFact
  cases raw.getObjVal? key <;> simp

/-- CGI arts. 121–123: accept private-disposal facts on either the global household line or the nested
household. Inconsistent facts do not establish eligibility. A company's own facts do not classify its owner's gain. -/
private def shareHousehold (g : CanonGlobal) : Canon :=
  if g.household.capitalGains == 0 || g.entity == .company then g.household else
    let facts := mergeShareFact g.raw g.household.raw "capitalGainsKind"
    let facts := mergeShareFact g.raw facts "capitalGainsProfessional"
    { g.household with raw := mergeShareFact g.raw facts "resident" }

private theorem shareHousehold_ofCanon (c : Canon) : shareHousehold (CanonGlobal.ofCanon c) = c := by
  simp [shareHousehold, CanonGlobal.ofCanon, mergeShareFact_self]

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  consumptionNotes g ++ corporateNotes g ++ MineProfit.notes g ++ otherNotes g ++ transfersNotes g ++ capitalNotes g ++ socialNotes g ++ propertyNotes g ++ cssNotes g ++ alcNotes g ++ iscpNotes g ++ Flows.notes g ++ PublicNetwork.notes g

def model : GlobalModel :=
  ({ (GlobalModel.ofCountry MlTax.country) with
    route := shareHousehold,
    families := [vat, MineProfit.family, patente, tva, irvmDiv, irvmInt, irf, tpvShares, cfe, tfp, tej, inps, tf, mutImm, giftFamily, css, alcohol, iscp, Flows.family, PublicNetwork.family] ++ [MlGlobal.Z1Records4.family25], unsupported := fun a g => unsupported a g ++ MlGlobal.Z1Records4.notes25 g, absent := absentList,
    notes := ["Mali 2025 (R4): Code général des impôts, DGI consolidation 'CGI_VF_MaJ_20170802' (published at www.dgi.gouv.ml/CGI/, updated to the LF 2017 / LFR 2017); no later finance law held — flagged"] } : GlobalModel).withCustoms [tariff]

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (MlTax.country.computeWith args c).toJson :=
  conservative_pit model MlTax.country (fun _ _ => rfl) shareHousehold_ofCanon args c

end MlGlobal
