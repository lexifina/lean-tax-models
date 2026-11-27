import TaxKernel.Global2

/-!
# PG 4: Withholding on resident individuals' dividends and interest (1100), generated (2026-11-23)

Kind `flat_on_base`, input `income`. Spec: PNG Parliament: ITA 1959 s.189B and Rates Act s.10 as replaced in 2017; ITA 2025 s.151(1) and Schedule 1 Part I item 15.
2025: ITA 1959 s.189B(2); Rates Act 1984 s.10 as replaced in 2017: dividends (other than unit trust dividends) paid by a resident company, 15 percent
2026: ITA 2025 s.151(1), Schedule 1 Part I item 15: on dividends paid to a resident individual, resident partnership, or resident trust, 15%
Parameters:
* ordinary resident-company dividends to resident individuals: 15 % (2025) -> 15 % (2026); ITA 2025 s.151(1), Schedule 1 Part I item 15: on dividends paid to a resident individual, resident partnership, or resident trust, 15%
* interest received by resident individuals (withholding): 15 % (2025) -> 15 % (2026); Income Tax Act 2025 Part 10, Schedule 1

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The generated guards are arithmetic checks; the PG owner checks payer scope separately on the dated executable.
-/

namespace PgGlobal.Y3Income4
open TaxKernel TaxKernel.Global

def name : String := "1100 Withholding on resident individuals' dividends and interest (Y3)"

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
  [{ name := "Withholding on dividends of residents", oecd := .pit, level := .central, bearer := .entity, field := .dividends, rateNum := 3, rateDen := 20, above := 0, kinds := [], statute := "ITA 1959 s.189B(2); Rates Act 1984 s.10 as replaced in 2017: dividends (other than unit trust dividends) paid by a resident company, 15 percent" },
   { name := "Withholding on interest of residents", oecd := .pit, level := .central, bearer := .entity, field := .interest, rateNum := 3, rateDen := 20, above := 0, kinds := [], statute := "Income Tax Act 1959 / Income Tax Act 2025 Part 10, Schedule 1: 15 % withholding on interest paid to residents (PwC Papua New Guinea)" }]

def levies26 : List ILevy :=
  [{ name := "Withholding on dividends of residents", oecd := .pit, level := .central, bearer := .entity, field := .dividends, rateNum := 3, rateDen := 20, above := 0, kinds := [], statute := "ITA 2025 s.151(1), Schedule 1 Part I item 15: on dividends paid to a resident individual, resident partnership, or resident trust, 15%" },
   { name := "Withholding on interest of residents", oecd := .pit, level := .central, bearer := .entity, field := .interest, rateNum := 3, rateDen := 20, above := 0, kinds := [], statute := "ITA 2025 s.151(4), Schedule 1 Part I item 17: on interest paid to a resident individual by a resident company or a PNG permanent establishment of a non-resident person, 15%" }]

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

#guard dues family25 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40}],\"dividends\":1000}}") == [150]
#guard dues family25 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40}],\"dividends\":50000}}") == [7500]
#guard dues family25 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40}],\"dividends\":3000000}}") == [450000]
#guard dues family25 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40}],\"interest\":1000}}") == [150]
#guard dues family25 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40}],\"interest\":50000}}") == [7500]
#guard dues family25 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40}],\"interest\":3000000}}") == [450000]
#guard dues family25 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40,\"wages\":100000}]}}") == []
#guard dues family25 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{}}") == []
#guard dues family26 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40}],\"dividends\":1000}}") == [150]
#guard dues family26 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40}],\"dividends\":50000}}") == [7500]
#guard dues family26 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40}],\"dividends\":3000000}}") == [450000]
#guard dues family26 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40}],\"interest\":1000}}") == [150]
#guard dues family26 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40}],\"interest\":50000}}") == [7500]
#guard dues family26 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40}],\"interest\":3000000}}") == [450000]
#guard dues family26 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40,\"wages\":100000}]}}") == []
#guard dues family26 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{}}") == []

end PgGlobal.Y3Income4
