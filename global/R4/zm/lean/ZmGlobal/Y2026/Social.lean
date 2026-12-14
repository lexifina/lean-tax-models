import ZmGlobal.Social

/-! # Zambia 2026: NAPSA employer contribution (2200)

* National Pension Scheme Act, 1996 (Cap. 256) and National Pension Scheme (Pensionable Earnings) Regulations, 2000
  (SI 22 of 2000): 5 % employer + 5 % employee on gross monthly earnings up to 4 x National Average Monthly Earnings (NAE).
* Zambia Government Gazette No. 7861 of 31 December 2025, Statutory Instruments Supplement p. 916 (verbatim ZambiaLII
  index excerpt held in `world/B09-southern-africa/zm/law/s4.json`, sha256
  `d52b184670e20157a21475db6d026cd72ff41b8890d991dec9879c201d8f71a4`; URL
  `https://zambialii.org/akn/zm/officialGazette/government-gazette/2025-12-31/7861/eng@2025-12-31`):
  First Schedule (Reg. 3): `"National Average Monthly Earnings ... 1st January, 2026 — 31st December, 2026 ... K9,309.00"`;
  Fourth Schedule (Reg. 6) maximum ceiling = `4 x K9,309.00 = K37,236.00/month` (`K446,832/year`); 5 % each side =
  `K1,861.80/month` (`K22,341.60/year` -> `K22,342/year` nearest whole Kwacha), matching `ZmGlobal.Y2026.Pit.napsa26` and corroborated by PaySpace, Sage, PwC.
* National Pension Scheme Act, 2026 (Act No. 72 of 2026): verified `Uncommenced` on ZambiaLII legislation index
  (`https://zambialii.org/legislation/?q=National+Pension+Scheme`, checked 2026-11-27); Cap. 256 remains in force for 2026.
* Keeps 2025 family name for year-over-year diff compatibility. -/

namespace ZmGlobal.Y2026
open TaxKernel TaxKernel.Global

def napsaStatute26 : String :=
  "National Pension Scheme Act 1996 (Cap. 256) & SI 22 of 2000 (5 % employer up to 4 x NAE); 2026 NAE K9 309.00 -> ceiling K37 236 a month (K446 832 a year) from 1.1.2026 per Zambia Government Gazette No. 7861 of 31 Dec 2025, SI Supplement p. 916 (verbatim excerpt world/B09-southern-africa/zm/law/s4.json); National Pension Scheme Act No. 72 of 2026 verified Uncommenced on ZambiaLII (2026-11-27)"

def napsa26 : Family :=
  { (ZmGlobal.zmPayrollCapFamily .sscEmployer "NAPSA employer contribution (5 % up to the 2026 ceiling K37 236 a month)" 500 446832 napsaStatute26 (level := .social))
    with name := ZmGlobal.napsa.name }

/- Guards. Payroll 819 936 for one employee: capped at 12 x 37 236 = 446 832, 5 % = 22 341.60 -> 22 342 nearest whole Kwacha (2025:
12 x 34 164 = 409 968, 5 % = 20 498.40 -> 20 498). Wages 420 000 (35 000 a month, between the ceilings): 21 000 in 2026, 20 498 in
2025. Wages 300 000 (below both): 15 000 in both years. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((napsa26.run [] ZmGlobal.napsaT []).map (·.due)) == [22342]
#guard ((ZmGlobal.napsa.run [] ZmGlobal.napsaT []).map (·.due)) == [20498]
def napsaH : CanonGlobal := { id := "h", household := { id := "h", adults := [{ wages := 420000 }] } }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((napsa26.run [] napsaH []).map (·.due)) == [21000]
#guard ((ZmGlobal.napsa.run [] napsaH []).map (·.due)) == [20498]
def napsaL : CanonGlobal := { id := "l", household := { id := "l", adults := [{ wages := 300000 }] } }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((napsa26.run [] napsaL []).map (·.due)) == ((ZmGlobal.napsa.run [] napsaL []).map (·.due))
#guard napsa26.name == ZmGlobal.napsa.name

end ZmGlobal.Y2026

/- S1 13 Dec 2026: PwC Worldwide Tax Summaries, Zambia Corporate - Other taxes (last reviewed 25 Nov 2026): "The combined contribution rate
is 10% of an employee's earnings, capped at ZMW 3,723.60 monthly (ZMW 1,861.80 each) for the 2026 charge year." Employer share for
payroll 819 936: 12 x 1 861.80 = 22 341.60 -> 22 342 (nearest Kwacha); ceiling 1 861.80 / 5 % = 37 236 a month = 446 832 a year. -/
-- provenance: independent (secondary: PwC, Worldwide Tax Summaries Zambia Corporate - Other taxes, 2026)
#guard ((ZmGlobal.Y2026.napsa26.run [] ZmGlobal.napsaT []).map (·.due)) == [22342]
