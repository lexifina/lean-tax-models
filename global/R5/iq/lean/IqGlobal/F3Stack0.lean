import TaxKernel.Global2
import IqTax.Legacy

/-!
# IQ 0: Capital income and gains of individuals (detail) (1100), generated (2026-11-23)

Kind `brackets_on_base`, input `stack`.
2025: Deloitte Iraq Highlights 2025 and 2026 (both updated January), individual taxation, same wording: gains of individuals are ordinary income taxed at the individual marginal rate (Federal Iraq ITL 113/1982 scale, as in the 1.x PIT model). A builder stacks disposals[] gains on the PIT base of the same year. Real-estate transfers bear the separate real estate transfer tax (3 % to 6 %, Deloitte 2026), a 4400 item outside this entry.
2026: Deloitte Iraq Highlights 2025 and 2026 (both updated January), individual taxation, same wording: gains of individuals are ordinary income taxed at the individual marginal rate (Federal Iraq ITL 113/1982 scale, as in the 1.x PIT model). A builder stacks disposals[] gains on the PIT base of the same year. Real-estate transfers bear the separate real estate transfer tax (3 % to 6 %, Deloitte 2026), a 4400 item outside this entry.
Parameters:
* gains of individuals: stacked on the PIT (as stated) (2025) -> stacked on the PIT (as stated) (2026); Income Tax Law 113/1982 arts. 2, 13

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below state that each rule's charge equals the 1.x model's own income tax with the included amount less the tax without it (`pitDiff`, computed in Lean on the same PIT line), that the amount moves the 1.x tax, and the empty line.
-/

namespace IqGlobal.F3Stack0
open TaxKernel TaxKernel.Global

def name : String := "1100 Capital income and gains of individuals (detail) (F3)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def tax : String := "Capital income and gains of individuals (detail)"

def rules25 : List StackRule :=
  [{ name := "ضريبة الدخل: أرباح رأس المال للأفراد (بالسلم)", statute := "Income Tax Law 113/1982 arts. 2, 13: gains of individuals are income taxed at the scale of art. 13 (1) as in the 1.x model", gainKinds := [.realEstate, .land, .listedShares, .unlistedShares, .bonds, .business, .vehicle, .other], into := .selfEmployment }]

def rules26 : List StackRule :=
  [{ name := "ضريبة الدخل: أرباح رأس المال للأفراد (بالسلم)", statute := "Income Tax Law 113/1982 arts. 2, 13: gains of individuals are income taxed at the scale of art. 13 (1) as in the 1.x model", gainKinds := [.realEstate, .land, .listedShares, .unlistedShares, .bonds, .business, .vehicle, .other], into := .selfEmployment }]

/-- The 1.x income tax with `amt` added to the household field `f`, less without it (the stacked charge of an amount that is all included). -/
def pitDiff (m : GlobalModel) (g : CanonGlobal) (f : StackField) (amt : Int) : Int :=
  jsonIncomeTax (m.pit [] (f.addTo (m.route g) 0 amt)) - jsonIncomeTax (m.pit [] (m.route g))

def famOf (m : GlobalModel) (rs : List StackRule) : Family := stackRuleFamily m.pit m.route rs name
def family25 (m : GlobalModel) : Family := famOf m rules25
def family26 (m : GlobalModel) : Family := famOf m rules26

def reasonOf (k : AssetKind) : String :=
  match k with
  | .home => "a principal-home relief is not in the research"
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

#guard isum (dues (famOf (GlobalModel.ofCountry IqTax.country) [rules25[0]!]) (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":3000000}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":80000,\"cost\":20000,\"heldMonths\":1,\"stakeBp\":10000}]}")) == pitDiff (GlobalModel.ofCountry IqTax.country) (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":3000000}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":80000,\"cost\":20000,\"heldMonths\":1,\"stakeBp\":10000}]}") .selfEmployment 60000
#guard 0 < pitDiff (GlobalModel.ofCountry IqTax.country) (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":3000000}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":80000,\"cost\":20000,\"heldMonths\":1,\"stakeBp\":10000}]}") .selfEmployment 60000
#guard (dues (famOf (GlobalModel.ofCountry IqTax.country) [rules25[0]!]) (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":3000000}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":10000,\"cost\":20000,\"heldMonths\":1,\"stakeBp\":10000}]}")).all (· == 0)
#guard dues (family25 (GlobalModel.ofCountry IqTax.country)) (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (family25 (GlobalModel.ofCountry IqTax.country)).name == name
#guard (notes25 (GlobalModel.ofCountry IqTax.country) [] (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length == 0

end IqGlobal.F3Stack0
