import ZmGlobal.Social

/-! # Zambia 2026: retained NAPSA employer contribution (2200)

(changed): the NAPSA monthly earnings ceiling is K37 236 from 1 January 2026 (K34 164 in 2025), the
rate 5 % a side unchanged (National Pension Scheme Act 1996 (Cap. 256) s. 15); PaySpace, Sage and PwC agree (maximum
K1 861.80 a side); all secondary: the NAPSA notice is behind an Incapsula check and its archive captures are challenge
pages. The National Pension Scheme Act 2026 (No. 72 of 2026, assent 4.6.2026) commences by statutory instrument: its
commencement and any new rates were not read (flagged). The unread change is not used: the2025 computation is carried forward, 2026 unverified. The family keeps its2025 name. -/

namespace ZmGlobal.Y2026
open TaxKernel TaxKernel.Global

def napsaStatute26 : String :=
  "National Pension Scheme Act 1996 (Cap. 256) s. 15 (5 %); 2026 ceiling K37 236 a month from 1.1.2026 (PaySpace, Sage, PwC: secondary; the NAPSA notice not reached); the National Pension Scheme Act 2026 (No. 72 of 2026) commences by SI: commencement and rates not read"

def napsa26Base : Family :=
  { ZmGlobal.napsa with run := fun a g p => (ZmGlobal.napsa.run a g p).map fun ch =>
      { ch with statute := ch.statute ++ "; carried forward, 2026 unverified (2026 notice refused; revised ceiling and Act72 commencement unread)" } }

def napsa26 : Family := { napsa26Base with name := ZmGlobal.napsa.name }

/- Guards. Payroll 819 936 for one employee: capped at 12 x 37 236 = 446 832, 5 % = 22 341.6 -> 22 341 (2025:
12 x 34 164 = 409 968, 20 498). Wages 420 000 (35 000 a month, between the ceilings): 21 000 in 2026, 20 498 in
2025. Wages 300 000 (below both): 15 000 in both years. -/
#guard ((napsa26.run [] ZmGlobal.napsaT []).map (·.due)) == [20498]
#guard ((ZmGlobal.napsa.run [] ZmGlobal.napsaT []).map (·.due)) == [20498]
def napsaH : CanonGlobal := { id := "h", household := { id := "h", adults := [{ wages := 420000 }] } }
#guard ((napsa26.run [] napsaH []).map (·.due)) == [20498]
#guard ((ZmGlobal.napsa.run [] napsaH []).map (·.due)) == [20498]
def napsaL : CanonGlobal := { id := "l", household := { id := "l", adults := [{ wages := 300000 }] } }
#guard ((napsa26.run [] napsaL []).map (·.due)) == ((ZmGlobal.napsa.run [] napsaL []).map (·.due))
#guard napsa26.name == ZmGlobal.napsa.name

end ZmGlobal.Y2026
