import TaxKernel.Global2

/-!
# PG 4: Withholding on resident individuals' dividends and interest (1100), generated (2026-11-23)

Kind `flat_on_base`, input `income`. (2026-11-23): PwC Papua New Guinea (reviewed 23.9.2026), ITA 2025 Part 10, Schedule 1.
2025: RW2: both years recorded from the existing PwC PNG pages (reviewed 2026): resident individuals: dividends withheld 15 % under ITA 2025 (17 % under ITA 1959, so 2025 17 %), interest 15 %; capital gains of individuals not taxed (CGT only on interests in mining and petroleum projects).
2026: RW2: both years recorded from the existing PwC PNG pages (reviewed 2026): resident individuals: dividends withheld 15 % under ITA 2025 (17 % under ITA 1959, so 2025 17 %), interest 15 %; capital gains of individuals not taxed (CGT only on interests in mining and petroleum projects).
Parameters:
* dividends received by resident individuals (withholding, final): 17 % (2025) -> 15 % (2026, from 2026-01-01); Income Tax Act 2025 Part 10, Schedule 1
* interest received by resident individuals (withholding): 15 % (2025) -> 15 % (2026); Income Tax Act 2025 Part 10, Schedule 1

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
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
  | interest | dividends | rentalIncome | capitalGains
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
  statute : String := ""

def IField.of (f : IField) (c : Canon) : Int :=
  match f with
  | .interest => c.interest | .dividends => c.dividends | .rentalIncome => c.rentalIncome | .capitalGains => c.capitalGains

def levies25 : List ILevy :=
  [{ name := "Final withholding on dividends of residents", oecd := .pit, level := .central, bearer := .entity, field := .dividends, rateNum := 17, rateDen := 100, above := 0, statute := "Income Tax Act 1959 and the Dividend (Withholding) Tax rates: 17 % final withholding on dividends paid to residents (PwC Papua New Guinea; Income Tax Act 2025 from 1.1.2026)" },
   { name := "Withholding on interest of residents", oecd := .pit, level := .central, bearer := .entity, field := .interest, rateNum := 3, rateDen := 20, above := 0, statute := "Income Tax Act 1959 / Income Tax Act 2025 Part 10, Schedule 1: 15 % withholding on interest paid to residents (PwC Papua New Guinea)" }]

def levies26 : List ILevy :=
  [{ name := "Final withholding on dividends of residents", oecd := .pit, level := .central, bearer := .entity, field := .dividends, rateNum := 3, rateDen := 20, above := 0, statute := "Income Tax Act 2025 Part 10, Schedule 1: 15 % final withholding on dividends paid to residents (from 1.1.2026; PwC Papua New Guinea reviewed 23.9.2026)" },
   { name := "Withholding on interest of residents", oecd := .pit, level := .central, bearer := .entity, field := .interest, rateNum := 3, rateDen := 20, above := 0, statute := "Income Tax Act 1959 / Income Tax Act 2025 Part 10, Schedule 1: 15 % withholding on interest paid to residents (PwC Papua New Guinea)" }]

def charges (ls : List ILevy) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  ls.filterMap fun l =>
    let amt := l.field.of g.household
    if amt ≤ 0 || amt ≤ l.above then none else
    some (charge l.oecd l.name amt pos (fun x => divR .down (l.rateNum * x) l.rateDen) (event := "household") (level := l.level) (bearer := l.bearer) (statute := l.statute))

def family25 : Family := { name := name, covers := [.pit], run := fun _ g _ => charges levies25 g }
def family26 : Family := { name := name, covers := [.pit], run := fun _ g _ => charges levies26 g }
def notes25 (_ : CanonGlobal) : List String := []
def notes26 (_ : CanonGlobal) : List String := []

#guard dues family25 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40}],\"dividends\":1000}}") == [170]
#guard dues family25 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40}],\"dividends\":50000}}") == [8500]
#guard dues family25 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40}],\"dividends\":3000000}}") == [510000]
#guard dues family25 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40}],\"interest\":1000}}") == [150]
#guard dues family25 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40}],\"interest\":50000}}") == [7500]
#guard dues family25 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40}],\"interest\":3000000}}") == [450000]
#guard dues family25 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40,\"wages\":100000}]}}") == []
#guard dues family25 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40}],\"dividends\":1000000,\"interest\":1000000}}") == [170000, 150000]
#guard dues family25 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{}}") == []
#guard dues family26 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40}],\"dividends\":1000}}") == [150]
#guard dues family26 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40}],\"dividends\":50000}}") == [7500]
#guard dues family26 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40}],\"dividends\":3000000}}") == [450000]
#guard dues family26 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40}],\"interest\":1000}}") == [150]
#guard dues family26 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40}],\"interest\":50000}}") == [7500]
#guard dues family26 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40}],\"interest\":3000000}}") == [450000]
#guard dues family26 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40,\"wages\":100000}]}}") == []
#guard dues family26 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40}],\"dividends\":1000000,\"interest\":1000000}}") == [150000, 150000]
#guard dues family26 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{}}") == []

end PgGlobal.Y3Income4
