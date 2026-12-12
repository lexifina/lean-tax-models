import NgGlobal.Other
import NgGlobal.Y2026.Corporate

/-! # Nigeria 2026: stamp duty on conveyances (Nigeria Tax Act 2025)

Stamp Duties Act Cap. S8 repealed (NTA s. 195 (i)); NTA s. 130 and the Ninth Schedule (Dutiable instruments), item 15
"Conveyance or transfer on sale | Ad Valorem | 1.5% | Transferee", exemption "Where the property has a value of
N10,000,000 or less" (print copy `R4/fetch/p15/ng_nta2025_gazette_print.pdf`, read by builder 3). The rate equals the
2025 75 kobo per N50; the exemption is new. The other exemption of item 15 (transfers between associated companies) is
not modelled (no input).

Withholding: NTA s. 198 (b) keeps regulations made under the repealed CITA/PITA in force as if made under the NTA; the
Deduction of Tax at Source (Withholding) Regulations 2024 are not revoked (research ng.json entry 3, errata
2026-11-22, grade B). Builder 2's 2026 CIT family (`Y2026.Corporate`) dropped the 2025 family's withholding charges
(payments abroad); `corporate` adds them back with that evidence. Builder 3. -/

namespace NgGlobal.Y2026.Other
open TaxKernel TaxKernel.Global

def exemptMax : Int := 10000000
def statute26 : String :=
  "Nigeria Tax Act 2025 s. 130 and Ninth Schedule item 15 (conveyance or transfer on sale, ad valorem 1.5 %, transferee; exempt where the property has a value of N10,000,000 or less), in force 2026-01-01"

def stampConveyance : Family :=
  { NgGlobal.stampConveyance with
    run := fun a g p => ((NgGlobal.stampConveyance.run a g p).filter fun ch => ch.base > exemptMax).map
      fun ch => { ch with statute := statute26 } }

def whtEvidence : String :=
  "; 2026: continued by Nigeria Tax Act 2025 s. 198 (b) (regulations under the repealed CITA/PITA stay in force; not revoked by s. 197), grade B"

/-- 2026 CIT family: builder 2's NTA s. 56 / s. 59 charges plus the 2025 withholding charges (Regulations 2024). -/
def corporate : Family :=
  { Corporate.corporate with
    run := fun a g p => Corporate.corporate.run a g p ++
      (if g.entity != .company then [] else
        (NgGlobal.whtR.charges g.company).map fun ch => { ch with statute := ch.statute ++ whtEvidence }) }

def coW0 : Company := { turnover := 50000000, profit := 1000000, paymentsAbroad := [{ kind := .dividend, amount := 1000000 }] }
def coW : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := coW0 }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((corporate.run [] coW []).map (·.due)) == [0, 100000]
/- 2025: medium company, the 0.5 % minimum tax on turnover (250,000 > 20 % of profit), and the same withholding. -/
#guard ((NgGlobal.corporate.run [] coW []).map (·.due)) == [250000, 100000]

def home (v : Int) : CanonGlobal := { id := "h", household := { id := "h" }, purchases := [{ kind := .home, price := v }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((stampConveyance.run [] (home 1000000) []).map (·.due)) == []
#guard ((stampConveyance.run [] (home 10000000) []).map (·.due)) == []
#guard ((stampConveyance.run [] (home 10000001) []).map (·.due)) == [150000]
#guard ((stampConveyance.run [] (home 20000000) []).map (·.due)) == [300000]
/- 2025: 75 kobo per N50 on any value. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((NgGlobal.stampConveyance.run [] (home 10000000) []).map (·.due)) == [150000]

end NgGlobal.Y2026.Other
