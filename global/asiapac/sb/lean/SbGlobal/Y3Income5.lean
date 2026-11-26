import TaxKernel.Global2

/-!
# SB 5: Withholding on resident dividends and interest (Income Tax Act Cap. 123 ss. 36, 36B) (1100), generated (2026-11-23)

Kind `flat_on_base`, input `income`. (2026-11-23): Income Tax Act Cap. 123 (reprint 5.2.2024) ss. 36 (1) (a), 36B (1).
2025: RW2: Income Tax Act Cap. 123 (reprint 5.2.2024) read: s. 36 (1) (a) a resident company deducts tax at 20 % from the gross dividend paid to a resident corporate or individual shareholder (s. 36 (2): not on exempt dividends); s. 36B (1)-(2) interest paid by a resident person or a permanent establishment to a resident person is withheld at 10 %, except interest paid to a financial institution, exempt interest and interest paid by an individual not in business; no capital-gains charging provision in the Act (a search for "capital gain" finds none; s. 3 charges income and the s. 5 definition of capital outgoings only). R9 list screen of Parliament Acts 2025-26 and IRD legislation page: no amendment. Same in 2025 and 2026. for the two withholding rates, B for "no gains tax" (absence in the Act).
2026: RW2: Income Tax Act Cap. 123 (reprint 5.2.2024) read: s. 36 (1) (a) a resident company deducts tax at 20 % from the gross dividend paid to a resident corporate or individual shareholder (s. 36 (2): not on exempt dividends); s. 36B (1)-(2) interest paid by a resident person or a permanent establishment to a resident person is withheld at 10 %, except interest paid to a financial institution, exempt interest and interest paid by an individual not in business; no capital-gains charging provision in the Act (a search for "capital gain" finds none; s. 3 charges income and the s. 5 definition of capital outgoings only). R9 list screen of Parliament Acts 2025-26 and IRD legislation page: no amendment. Same in 2025 and 2026. for the two withholding rates, B for "no gains tax" (absence in the Act).
Parameters:
* dividend withholding, resident individual shareholder: 20 % (2025) -> 20 % (2026); Income Tax Act Cap. 123 s. 36 (1) (a)
* interest withholding, interest paid to a resident person: 10 % (2025) -> 10 % (2026); Income Tax Act Cap. 123 s. 36B (1)

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace SbGlobal.Y3Income5
open TaxKernel TaxKernel.Global

def name : String := "1100 Withholding on resident dividends and interest (Income Tax Act Cap. 123 ss. 36, 36B) (Y3)"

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
  [{ name := "Dividend withholding tax (20 %)", oecd := .pit, level := .central, bearer := .entity, field := .dividends, rateNum := 1, rateDen := 5, above := 0, statute := "Income Tax Act Cap. 123 s. 36 (1) (a): a resident company deducts tax at 20 % from the gross dividend paid to a resident individual or corporate shareholder (s. 36 (2): not on exempt dividends)" },
   { name := "Interest withholding tax (10 %)", oecd := .pit, level := .central, bearer := .entity, field := .interest, rateNum := 1, rateDen := 10, above := 0, statute := "Income Tax Act Cap. 123 s. 36B (1): interest paid by a resident person or a permanent establishment to a resident person is withheld at 10 %" }]

def levies26 : List ILevy :=
  [{ name := "Dividend withholding tax (20 %)", oecd := .pit, level := .central, bearer := .entity, field := .dividends, rateNum := 1, rateDen := 5, above := 0, statute := "Income Tax Act Cap. 123 s. 36 (1) (a): a resident company deducts tax at 20 % from the gross dividend paid to a resident individual or corporate shareholder (s. 36 (2): not on exempt dividends)" },
   { name := "Interest withholding tax (10 %)", oecd := .pit, level := .central, bearer := .entity, field := .interest, rateNum := 1, rateDen := 10, above := 0, statute := "Income Tax Act Cap. 123 s. 36B (1): interest paid by a resident person or a permanent establishment to a resident person is withheld at 10 %" }]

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

#guard dues family25 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40}],\"dividends\":1000}}") == [200]
#guard dues family25 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40}],\"dividends\":50000}}") == [10000]
#guard dues family25 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40}],\"dividends\":3000000}}") == [600000]
#guard dues family25 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40}],\"interest\":1000}}") == [100]
#guard dues family25 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40}],\"interest\":50000}}") == [5000]
#guard dues family25 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40}],\"interest\":3000000}}") == [300000]
#guard dues family25 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40,\"wages\":100000}]}}") == []
#guard dues family25 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40}],\"dividends\":1000000,\"interest\":1000000}}") == [200000, 100000]
#guard dues family25 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{}}") == []
#guard dues family26 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40}],\"dividends\":1000}}") == [200]
#guard dues family26 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40}],\"dividends\":50000}}") == [10000]
#guard dues family26 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40}],\"dividends\":3000000}}") == [600000]
#guard dues family26 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40}],\"interest\":1000}}") == [100]
#guard dues family26 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40}],\"interest\":50000}}") == [5000]
#guard dues family26 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40}],\"interest\":3000000}}") == [300000]
#guard dues family26 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40,\"wages\":100000}]}}") == []
#guard dues family26 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y3\",\"adults\":[{\"age\":40}],\"dividends\":1000000,\"interest\":1000000}}") == [200000, 100000]
#guard dues family26 (gl "{\"id\":\"y3\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{}}") == []

end SbGlobal.Y3Income5
