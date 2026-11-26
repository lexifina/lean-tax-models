import TaxKernel.Global2
import XkGlobal.Pit

/-!
# XK 0: Gains of individuals on shares and property (disposals) (1100), generated (2026-11-23)

Kind `brackets_on_base`, input `stack`.
2025: kosovo-law laws.csv screened (every law published 2025-01..2026-11-10: budget 2026 10/L-001, banks, payment services, health insurance 10/L-028, temporary price measures 10/L-030, ratifications; no act amends the PIT law 05/L-028, VAT law 05/L-037, CIT law 06/L-105, excise laws 03/L-112, 04/L-021, 08/L-115, the Customs and Excise Code 08/L-247, property tax law 06/L-005, pension law 04/L-101 or vehicle tax law 04/L-117; 10/L-030 sets price-margin measures only); PwC Kosovo pages last reviewed 7.8.2026 ("no significant corporate tax developments ... during the past year"; none for individuals). Capital gains (immovable property, securities) are taxed at the PIT rates (PwC income determination 7.8.2026), as in 2025; no PIT amendment 2025-26.
2026: kosovo-law laws.csv screened (every law published 2025-01..2026-11-10: budget 2026 10/L-001, banks, payment services, health insurance 10/L-028, temporary price measures 10/L-030, ratifications; no act amends the PIT law 05/L-028, VAT law 05/L-037, CIT law 06/L-105, excise laws 03/L-112, 04/L-021, 08/L-115, the Customs and Excise Code 08/L-247, property tax law 06/L-005, pension law 04/L-101 or vehicle tax law 04/L-117; 10/L-030 sets price-margin measures only); PwC Kosovo pages last reviewed 7.8.2026 ("no significant corporate tax developments ... during the past year"; none for individuals). Capital gains (immovable property, securities) are taxed at the PIT rates (PwC income determination 7.8.2026), as in 2025; no PIT amendment 2025-26.
Parameters:
* capital gains of individuals: PIT scale on the gain added to taxable income, EUR a year: stacked on the PIT (as stated) (2025) -> stacked on the PIT (as stated) (2026); Ligji 05/L-028 (PIT) arts. on gross income from capital gains and the rate scale

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below state that each rule's charge equals the 1.x model's own income tax with the included amount less the tax without it (`pitDiff`, computed in Lean on the same PIT line), that the amount moves the 1.x tax, and the empty line.
-/

namespace XkGlobal.F3Stack0
open TaxKernel TaxKernel.Global

def name : String := "1100 Gains of individuals on shares and property (disposals) (F3)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def tax : String := "Gains of individuals on shares and property (disposals)"

def rules25 : List StackRule :=
  [{ name := "Tatimi në fitimet kapitale të individëve", statute := "Ligji 05/L-028 (PIT) on gross income from capital gains and the rate scale (art. 6 as replaced by 08/L-142); the 1.x model prices the gain at the scale", gainKinds := [.realEstate, .land, .listedShares, .unlistedShares, .bonds, .business, .vehicle, .other], into := .capitalGains }]

def rules26 : List StackRule :=
  [{ name := "Tatimi në fitimet kapitale të individëve", statute := "Ligji 05/L-028 (PIT) on gross income from capital gains and the rate scale (art. 6 as replaced by 08/L-142); the 1.x model prices the gain at the scale", gainKinds := [.realEstate, .land, .listedShares, .unlistedShares, .bonds, .business, .vehicle, .other], into := .capitalGains }]

/-- The 1.x income tax with `amt` added to the household field `f`, less without it (the stacked charge of an amount that is all included). -/
def pitDiff (m : GlobalModel) (g : CanonGlobal) (f : StackField) (amt : Int) : Int :=
  jsonIncomeTax (m.pit [] (f.addTo (m.route g) 0 amt)) - jsonIncomeTax (m.pit [] (m.route g))

def famOf (m : GlobalModel) (rs : List StackRule) : Family := stackRuleFamily m.pit m.route rs name
def family25 (m : GlobalModel) : Family := famOf m rules25
def family26 (m : GlobalModel) : Family := famOf m rules26

def reasonOf (k : AssetKind) : String :=
  match k with
  | .home => "the principal-home exemption is not in the research"
  | .deposits => "a deposit is not a transmission with a gain"
  | .pensionFund => "pension payouts are work income, not a gain"
  | _ => "no rule of this family takes this kind of asset"

/-- Disposals of a kind no rule takes: listed, never charged 0. -/
def kindNotes (rs : List StackRule) (g : CanonGlobal) : List String :=
  if g.entity == .company then [] else
  (g.disposals.zipIdx.filter fun (d, _) => !(rs.any fun r => r.gainKinds.contains d.kind)).map fun (d, i) =>
    "1100 " ++ tax ++ ": disposal " ++ toString (i + 1) ++ " (" ++ d.kind.name ++ "): " ++ reasonOf d.kind ++ " (not computed, incomplete)"

def notes25 (m : GlobalModel) (args : List String) (g : CanonGlobal) : List String :=
  stackUnknown m.pit m.route rules25 args g ++ kindNotes rules25 g
def notes26 (m : GlobalModel) (args : List String) (g : CanonGlobal) : List String :=
  stackUnknown m.pit m.route rules26 args g ++ kindNotes rules26 g

#guard isum (dues (famOf (base) [rules25[0]!]) (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":80000,\"cost\":20000,\"heldMonths\":1,\"stakeBp\":10000}]}")) == pitDiff (base) (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":80000,\"cost\":20000,\"heldMonths\":1,\"stakeBp\":10000}]}") .capitalGains 60000
#guard 0 < pitDiff (base) (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":80000,\"cost\":20000,\"heldMonths\":1,\"stakeBp\":10000}]}") .capitalGains 60000
#guard (dues (famOf (base) [rules25[0]!]) (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":10000,\"cost\":20000,\"heldMonths\":1,\"stakeBp\":10000}]}")).all (· == 0)
#guard isum (dues (famOf (base) [rules25[0]!]) (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":30000,\"cost\":10000,\"heldMonths\":1,\"stakeBp\":10000}]}")) == 2000
#guard dues (family25 (base)) (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (family25 (base)).name == name
#guard (notes25 (base) [] (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length == 0

end XkGlobal.F3Stack0
