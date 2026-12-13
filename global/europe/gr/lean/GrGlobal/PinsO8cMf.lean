import GrGlobal.MF
import GrGlobal.Y2026.Model
/-! Exact-value pins (agent O8C, ltm-o8c) for literal sites of `GrGlobal/MF.lean` listed in
`the build tools` (lines 88, 91, 100, 102, 104, 106, 112, 136). Expected values by hand.
Texts: e-EFKA Circular 6/03.02.2026 (owngr/efka_circular6_2026_official.pdf, sha8 6b6de250) Α.α table and
«Κλάδου Ανεργίας (ΟΑΕΔ) ύψους 10€»; FEK B241/2025 (exchange/law/GR/gr_fekB241_2025_contributions.pdf) for 2025;
ν.4670/2020 (exchange/law/GR/gr_law4670_2020_20261127.pdf, sha8 618d8f0f) «το συνολικό ποσοστό εισφοράς κλάδου
σύνταξης ... ορίζεται σε 20%»; ν.5162/2024 (exchange/law/GR/gr_law5162_2024_20261127.pdf, sha8 fe3001c0)
«Από την 1η.1.2025 ... ορίζεται σε ποσοστό 6,10%»; ΚΦΕ codification 06.04.2026 ADA Ε7ΔΠΗ-Φ32
(owngr/gr_kfe_codif_20260406_check.pdf) art. 48(1)(δ) «ελάχιστο ποσοστό συμμετοχής τουλάχιστον δέκα τοις εκατό (10%)».
Year in force: 2026 (2025 figures only on the 2025 key). -/
namespace GrGlobal.PinsO8cMf
open Lean TaxKernel TaxKernel.Global

def adult (months : Option Int) (par : Option Int) : Json :=
  Json.mkObj ((match months with | some m => [("gr_selfEmploymentMonths", toJson m)] | none => []) ++
    (match par with | some p => [("gr_parallelMonths", toJson p)] | none => []))

-- provenance: property (wages 0, months absent → 12 months of category 1 plus unemployment: 12 × (18509 + 597 + 5971 + 1000) = 312924 cents = 3129.24 € → 3129)
#guard GrGlobal.MF.seAmount "2026" 0 (adult none none) == 3129
-- provenance: statute (Circular6/2026 6b6de250 «1η 185,09 5,97 59,71», «2η 222,12 7,16 71,65», «ΟΑΕΔ ύψους 10€»; ν.4670/2020 «20%»; ν.5162/2024 «6,10%»: wages 9876 €, months 15 → capped 12, parallel 9; wageMonth = 987600/12 = 82300 cents; pension paid 82300 × 20 % = 16460, health 82300 × 6.10 % = 5020.3 → 5020; shortfall (22212 − 16460) + (716 + 7165 − 5020) = 5752 + 2861 = 8613; total 3 × (18509 + 6568) + 9 × 8613 + 3 × 1000 = 75231 + 77517 + 3000 = 155748 cents → 1557.48 € → 1557)
#guard GrGlobal.MF.seAmount "2026" 9876 (adult (some 15) (some 9)) == 1557
-- provenance: statute (FEK B241/2025 «1η κατηγορία 180,58 5,82 58,25», «2η κατηγορία 216,70 6,99 69,90»: wages 12345 €, months 11, parallel 3; wageMonth = 1234500/12 = 102875; pension 20575, health 102875 × 6.10 % = 6275.375 → 6275; shortfall (21670 − 20575) + (7689 − 6275) = 1095 + 1414 = 2509; total 8 × (18058 + 6407) + 3 × 2509 + 8 × 1000 = 195720 + 7527 + 8000 = 211247 → 2112.47 € → 2112)
#guard GrGlobal.MF.seAmount "2025" 12345 (adult (some 11) (some 3)) == 2112
-- provenance: statute (ν.4670/2020 «20%», ν.5162/2024 «6,10%», Circular6/2026 «2η 222,12 7,16 71,65»: wages 9876, months default 12, parallel default 12; shortfall 8613 (as above) × 12 = 103356 cents → 1033.56 € → 1034)
#guard GrGlobal.MF.seAmount "2026" 9876 (adult none none) == 1034
-- provenance: statute (ν.5162/2024 «6,10%», Circular6/2026 «2η 222,12 7,16 71,65»: wages 1028 €, months 12, parallel 9; wageMonth = 102800/12 = 8566; pension 8566 × 20 % = 1713.2 → 1713; health 8566 × 6.10 % = 522.526 → 523; shortfall 20499 + 7358 = 27857; total 3 × 25077 + 9 × 27857 + 3 × 1000 = 75231 + 250713 + 3000 = 328944 → 3289.44 € → 3289)
#guard GrGlobal.MF.seAmount "2026" 1028 (adult (some 12) (some 9)) == 3289

def co (bp divs : Int) (foreign : Option Int := none) : CanonGlobal :=
  let g : CanonGlobal := default
  { g with company := { g.company with participationBp := bp, dividendsReceived := divs },
           raw := match foreign with
             | some f => Json.mkObj [("company", Json.mkObj [("foreignDividendsReceived", toJson f)])]
             | none => g.raw }

-- provenance: statute (ΚΦΕ art. 48(1)(δ) «τουλάχιστον δέκα τοις εκατό (10%)»: holding 10.00 % (1000 bp), domestic dividends 7654321 → all exempt)
#guard GrGlobal.MF.exemptDivs GrGlobal.Y2026.model (co 1000 7654321) == 7654321
-- provenance: statute (ΚΦΕ art. 48(1)(δ) «τουλάχιστον δέκα τοις εκατό (10%)»: holding 9.99 % (999 bp) → nothing exempt)
#guard GrGlobal.MF.exemptDivs GrGlobal.Y2026.model (co 999 7654321) == 0
-- provenance: statute (ΚΦΕ art. 48(1)(δ) «τουλάχιστον δέκα τοις εκατό (10%)»: holding 12.34 %, dividends 7654321 of which foreign 1234567 → exempt 6419754, the whole domestic part)
#guard GrGlobal.MF.exemptDivs GrGlobal.Y2026.model (co 1234 7654321 (some 1234567)) == 6419754

end GrGlobal.PinsO8cMf
