import ThGlobal.Pit

/-!
# Thailand 2025: inheritance tax and tax on gifts (4300)
(B.) Inheritance Tax Act B.E. 2558: 10 % of the inheritance above 100 m baht, 5 % for ascendants and descendants; spouses
exempt. Revenue Code s. 42 (27), (28), s. 48 (6), (7) (as amended by Revenue Code Amendment Act No. 40 B.E. 2558; rd.go.th
s. 38-64, read 22.11.2026): gifts from ascendants, descendants **or the spouse** are
exempt up to 20 m baht in the tax year (s. 42 (27)), gifts from others up to 10 m (s. 42 (28)); the excess is taxed at 5 %
separately (s. 48 (6), (7)). 2025 fix (FIXES_2025 th 13; FINDINGS TH 2025-FIX-1): the model exempted gifts from
a spouse in full and cited the repealed s. 42 (10), 48 (1/1).
-/

namespace ThGlobal.Transfers
open TaxKernel TaxKernel.Global

def inh : InheritanceTax :=
  { name := "Inheritance tax", exemptRelations := [.spouse, .charity],
    classOf := fun r => if r == .child || r == .grandchild || r == .parent then 0 else 1,
    classes := [{ allowance := 100000000, sched := Schedule.flat 500 }, { allowance := 100000000, sched := Schedule.flat 1000 }] }
def gift : InheritanceTax :=
  { name := "Income tax on gifts (5 %)", exemptRelations := [.charity],
    classOf := fun r => if r == .child || r == .grandchild || r == .parent || r == .spouse then 0 else 1,
    classes := [{ allowance := 20000000, sched := Schedule.flat 500 }, { allowance := 10000000, sched := Schedule.flat 500 }] }
def inhF : Family :=
  { name := "4300 inheritance tax, gift tax", covers := [.estate],
    run := fun _ g _ => inh.charges (g.transfers.filter (·.kind == .inheritance)) "Inheritance Tax Act B.E. 2558 s. 16"
      ++ gift.charges (g.transfers.filter (·.kind == .gift)) "Revenue Code s. 42 (27), (28), s. 48 (6), (7)" }

def families : List Family := [inhF]

def absent : List Absent :=
  [{ oecd := .wealth, why := "No net wealth tax" }]

def notes : List String := []

def unsupported (_ : List String) (_ : CanonGlobal) : List String := []

#guard (inhF.run [] { id := "t", household := { id := "t" }, transfers := [{ kind := .inheritance, value := 120000000, relation := .child }] } []).map (·.due) == [1000000]

-- a 30 m baht gift from the spouse: 5 % of the 10 m above the s. 42 (27) slice
#guard (inhF.run [] { id := "t", household := { id := "t" }, transfers := [{ kind := .gift, value := 30000000, relation := .spouse }] } []).map (·.due) == [500000]
#guard (inhF.run [] { id := "t", household := { id := "t" }, transfers := [{ kind := .gift, value := 30000000, relation := .parent }] } []).map (·.due) == [500000]

end ThGlobal.Transfers
