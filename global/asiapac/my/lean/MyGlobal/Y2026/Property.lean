import MyGlobal.Property

/-! # Malaysia 2026: stamp duty on property transfers (4400)

Finance Act 2025 (Act 874, 27.12.2025) s. 29 inserts Stamp Act 1949 First Schedule item 32 (ab): a sale of residential
property from 1 January 2026 "to a foreign company or a person who is not a citizen and not a permanent resident" is
stamped at a flat 8 % of the greater of the consideration and the market value. Every
other transfer keeps the item 32 (a) scale (1 / 2 / 3 / 4 %), which Act 874 does not amend. A purchase marked
`nonResident` of a `home` is read as such a sale; its `assessed` value, when given, is the market value. -/

namespace MyGlobal.Y2026.Property
open TaxKernel TaxKernel.Global

def dutyForeign : TransferDuty :=
  { name := "Stamp duty on transfers (item 32 (ab), foreign buyer)", sched := Schedule.flat 800, kinds := [.home],
    higherOfAssessed := true }

def foreignHome (p : Purchase) : Bool := p.nonResident && p.kind == .home

def fam : Family :=
  { MyGlobal.Property.fam0 with
    run := fun _ g _ =>
      MyGlobal.Property.duty0.charges (g.purchases.filter (fun p => !foreignHome p))
        "Stamp Act 1949 First Schedule item 32 (a); 2026: not amended by Finance Act 2025 (Act 874)" (level := .central)
      ++ dutyForeign.charges (g.purchases.filter foreignHome)
        "Stamp Act 1949 First Schedule item 32 (ab) (Finance Act 2025, Act 874 s. 29): 8 % of the greater of consideration and market value, from 2026-01-01" (level := .central) }

def families26 : List Family := [fam]

/- 600 000 RM: residents 1 000 + 8 000 + 3 000 = 12 000 in both years; a foreign buyer 8 % = 48 000 in 2026 (the 2025
model charged the scale), or 8 % of a higher market value of 700 000 = 56 000. -/
#guard MyGlobal.Property.duty0.amount { kind := .home, price := 600000 } == 12000
#guard dutyForeign.amount { kind := .home, price := 600000 } == 48000
#guard dutyForeign.amount { kind := .home, price := 600000, assessed := 700000 } == 56000
#guard foreignHome { kind := .home, price := 1, nonResident := true } && !foreignHome { kind := .land, price := 1, nonResident := true }

end MyGlobal.Y2026.Property
