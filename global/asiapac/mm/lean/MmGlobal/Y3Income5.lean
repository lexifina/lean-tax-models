import TaxKernel.Global2

/-!
# MM 5: Capital gains tax of individuals (Union Taxation Law s. 27 (b)) (1100), generated (2026-11-23)

Kind `flat_on_base`, input `income`. (2026-11-23): Union Taxation Law 2026 ss. 27 (b), 28.
2025: RW2: Union Taxation Law 2026 s. 27 (b): capital gains of individuals 10 %, exempt when the assets sold in the year total up to MMK 10,000,000 (s. 28, MMK 100 lakh); the s. 34 list of other Union taxes is the same 21 items as in UTL 2025, and the 2025 rate and exemption are the same per the earlier reading. FY 2026-27 key starts 1.4.2026; builders: fiscal-year key, no change of rate.
2026: RW2: Union Taxation Law 2026 s. 27 (b): capital gains of individuals 10 %, exempt when the assets sold in the year total up to MMK 10,000,000 (s. 28, MMK 100 lakh); the s. 34 list of other Union taxes is the same 21 items as in UTL 2025, and the 2025 rate and exemption are the same per the earlier reading. FY 2026-27 key starts 1.4.2026; builders: fiscal-year key, no change of rate.
Parameters:
* capital gains tax rate, individuals: 10 % (2025) -> 10 % (2026); Union Taxation Law 2026 s. 27 (b)

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace MmGlobal.Y3Income5
open TaxKernel TaxKernel.Global

def name : String := "1100 Capital gains tax of individuals (Union Taxation Law s. 27 (b)) (Y3)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

inductive IField where
  | interest | dividends | rentalIncome | capitalGains | disposals
  deriving BEq

structure ILevy where
  name : String
  oecd : Oecd
  level : Level
  bearer : Bearer
  field : IField
  rateNum : Int
  rateDen : Int
  above : Int := 0
  kinds : List AssetKind := []
  statute : String := ""

/-- (the amount taxed, the amount tested against `above`): a household field is both; for the disposals of the levy's kinds the net gain (never below 0) and the proceeds. -/
def amountOf (l : ILevy) (g : CanonGlobal) : Int × Int :=
  match l.field with
  | .interest => (g.household.interest, g.household.interest)
  | .dividends => (g.household.dividends, g.household.dividends)
  | .rentalIncome => (g.household.rentalIncome, g.household.rentalIncome)
  | .capitalGains => (g.household.capitalGains, g.household.capitalGains)
  | .disposals =>
    let ds := g.disposals.filter fun d => l.kinds.contains d.kind
    (pos (isum (ds.map (·.gain))), isum (ds.map (·.proceeds)))

def levies25 : List ILevy :=
  [{ name := "Capital gains tax of individuals (10 %)", oecd := .pit, level := .central, bearer := .entity, field := .disposals, rateNum := 1, rateDen := 10, above := 10000000, kinds := [.home, .realEstate, .land, .listedShares, .unlistedShares, .bonds, .business, .other], statute := "Union Taxation Law s. 27 (b) (10 % of the capital gain of an individual) and s. 28 (exempt when the assets sold in the year total up to MMK 10,000,000, i.e. 100 lakh); the 2025 Law the same" }]

def levies26 : List ILevy :=
  [{ name := "Capital gains tax of individuals (10 %)", oecd := .pit, level := .central, bearer := .entity, field := .disposals, rateNum := 1, rateDen := 10, above := 10000000, kinds := [.home, .realEstate, .land, .listedShares, .unlistedShares, .bonds, .business, .other], statute := "Union Taxation Law 2026 (NDSC Law 18/2026) s. 27 (b): 10 % of the capital gain of an individual; s. 28: exempt when the assets sold in the year total up to MMK 10,000,000 (the 2025 Law the same)" }]

def charges (ls : List ILevy) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  ls.filterMap fun l =>
    let (amt, test) := amountOf l g
    if amt ≤ 0 || test ≤ l.above then none else
    some (charge l.oecd l.name amt pos (fun x => divR .down (l.rateNum * x) l.rateDen) (event := "household") (level := l.level) (bearer := l.bearer) (statute := l.statute))

def family25 : Family := { name := name, covers := [.pit], run := fun _ g _ => charges levies25 g }
def family26 : Family := { name := name, covers := [.pit], run := fun _ g _ => charges levies26 g }
def notes25 (_ : CanonGlobal) : List String := []
def notes26 (_ : CanonGlobal) : List String := []

#guard dues family25 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40}]},\"disposals\":[{\"kind\":\"home\",\"proceeds\":10000000,\"cost\":0}]}") == []
#guard dues family25 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40}]},\"disposals\":[{\"kind\":\"home\",\"proceeds\":10010000,\"cost\":1000}]}") == [1000900]
#guard dues family25 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40}]},\"disposals\":[{\"kind\":\"home\",\"proceeds\":40040000,\"cost\":30000000}]}") == [1004000]
#guard dues family25 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40}]},\"disposals\":[{\"kind\":\"home\",\"proceeds\":10010000,\"cost\":10020000}]}") == []
#guard dues family25 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40}]},\"disposals\":[{\"kind\":\"home\",\"proceeds\":500,\"cost\":100}]}") == []
#guard dues family25 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40}]},\"disposals\":[{\"kind\":\"vehicle\",\"proceeds\":30000000,\"cost\":0}]}") == []
#guard dues family25 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40,\"wages\":100000}]}}") == []
#guard dues family25 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{}}") == []
#guard dues family26 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40}]},\"disposals\":[{\"kind\":\"home\",\"proceeds\":10000000,\"cost\":0}]}") == []
#guard dues family26 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40}]},\"disposals\":[{\"kind\":\"home\",\"proceeds\":10010000,\"cost\":1000}]}") == [1000900]
#guard dues family26 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40}]},\"disposals\":[{\"kind\":\"home\",\"proceeds\":40040000,\"cost\":30000000}]}") == [1004000]
#guard dues family26 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40}]},\"disposals\":[{\"kind\":\"home\",\"proceeds\":10010000,\"cost\":10020000}]}") == []
#guard dues family26 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40}]},\"disposals\":[{\"kind\":\"home\",\"proceeds\":500,\"cost\":100}]}") == []
#guard dues family26 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40}]},\"disposals\":[{\"kind\":\"vehicle\",\"proceeds\":30000000,\"cost\":0}]}") == []
#guard dues family26 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40,\"wages\":100000}]}}") == []
#guard dues family26 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{}}") == []

end MmGlobal.Y3Income5
