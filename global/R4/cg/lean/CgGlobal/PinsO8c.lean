import CgGlobal.Salary
import CgGlobal.Y2026.PitLine

/-! # CG pins (O8C): exact-value tests of 2026 salary-tax literal sites (probe/cg.survivors.tsv).
Sources: law/cg_lf2026_loi42-2025_jo-es3-2026_20261126.txt (sha 287e383649206463, LF 2026 Loi 42-2025, JO 5 Jan 2026,
CGI tome 1 arts. 116 A-116 G, in force 2026); CAMU Décret 2024-133 art. 2 (exchange/law/CG/camu_decree2024_133.pdf,
sha 7b70ede802446c51, scanned, read visually in owners/CG/PENSION_HEALTH.md; LF 2026 art. 5 keeps texts in force);
DGID Instruction 0507 of 26 Mar 2026 p. 160 (exchange/law/CG/cg_instruction26_rank466.pdf, sha f578f29559953070,
read visually in owners/CG/CNSS_PENSION_CEILING_2026.md).
Not 2026 path (left unpinned here): Salary.lean schedule25, assessed25 rounding, out25 IRVM 15 % and its
roundedHeadTaxableIncome (2025 key only). Social.lean 14 400 000 / 28 800 000 and PitLine 3 000 000 / 300 000 /
6 000 000 are test inputs. -/

namespace CgGlobal.PinsO8c
open Lean TaxKernel

def hh (s : String) : HouseholdLine :=
  match Json.parse s with
  | .ok j => (match parseCanon j with | .ok c => c | .error _ => default)
  | .error _ => default

/- CGI 116 D 1°: children «âgés de moins de 21 ans ou s'ils sont infirmes. La limite d'âge est, sous réserve de
   justification, reportée à 25 ans pour les enfants poursuivant leurs études». Children 20; 21, 24 and 25 with
   justified studies; 22 without: dependants = 20 (under 21) + 21, 24 (students under 25) = 3; 22 and 25 are not. -/
def hStud : HouseholdLine := hh "{\"id\":\"s\",\"year\":2026,\"adults\":[{\"wages\":5000000}],\"children\":[{\"age\":20},{\"age\":21,\"justifiedStudies\":true},{\"age\":24,\"justifiedStudies\":true},{\"age\":25,\"justifiedStudies\":true},{\"age\":22}]}"
-- provenance: statute (cg_lf2026 sha 287e3836, CGI 116 D 1° «moins de 21 ans» / «reportée à 25 ans pour les enfants poursuivant leurs études»: 1 + 2 = 3)
#guard CgGlobal.Salary.studentDependents26 hStud == 2 ∧ CgGlobal.Salary.dependents26 hStud == 3

/- CGI 116 D 1° «ou s'ils sont infirmes» (no age limit); 116 C(2)/D: an adult infirm child counts as one part.
   Children infirm aged 20, 21, 24 (with studies), 25: adult infirm (>= 21) = 21, 24, 25 = 3; additional (not already a
   student under 25) = 21, 25 = 2; dependants = 20 + 24 (student) + 21 + 25 = 4. -/
def hInf : HouseholdLine := hh "{\"id\":\"i\",\"year\":2026,\"adults\":[{\"wages\":5000000}],\"children\":[{\"age\":20,\"infirm\":true},{\"age\":21,\"infirm\":true},{\"age\":24,\"infirm\":true,\"justifiedStudies\":true},{\"age\":25,\"infirm\":true,\"justifiedStudies\":true}]}"
-- provenance: statute (cg_lf2026 sha 287e3836, CGI 116 D 1° «moins de 21 ans ou s'ils sont infirmes», «reportée à 25 ans»: 3 / 2 / 4)
#guard CgGlobal.Salary.adultInfirmDependents26 hInf == 3 ∧ CgGlobal.Salary.additionalInfirmDependents26 hInf == 2 ∧ CgGlobal.Salary.dependents26 hInf == 4

/- CGI 116 A «arrondi au millier de franc inférieur» and 116 G(1) «1 200 F CFA pour la fraction comprise entre 0 et
   615 000»: 3 half-parts, taxable 999 -> 0: 1 200 x 1.5 = 1 800; taxable 1 000 -> 1 000 is not zero: no addition. -/
-- provenance: statute (cg_lf2026 sha 287e3836, CGI 116 A «arrondi au millier de franc inférieur», 116 G(1) «1 200 F CFA ... entre 0 et 615 000»: 1200*3/2 = 1800)
#guard CgGlobal.Salary.zeroSlice26 3 999 true == 1800 ∧ CgGlobal.Salary.zeroSlice26 3 1000 true == 0 ∧ CgGlobal.Salary.zeroSlice26 3 999 false == 0

/- CAMU Décret 2024-133 art. 2 «titulaires de pension : 2,27% des pensions vieillesse et/ou d'invalidité»:
   3 456 789 x 227 / 10 000 = 78 469.11 -> 78 469 (half-up). -/
def hPen : HouseholdLine := { id := "p", year := 2026, adults := [{ wages := 0, pension := 3456789 }] }
-- provenance: statute (camu_decree2024_133.pdf sha 7b70ede8, art. 2 «2,27% des pensions vieillesse et/ou d'invalidité»: 3456789*0.0227 = 78469.11)
#guard CgGlobal.Salary.pensionHealth hPen == 78469

/- DGID Instruction 0507 (26 Mar 2026) p. 160: CNSS pension branch «fixée à 1 200 000 FCFA le mois, soit 14 400 000 FCFA
   l'année»; employee share 4.55 % (LF 2026 art. 5 / LF 2025 art. 9 «cotisations de l'employé : 4,55%»):
   wage 20 000 000 -> 14 400 000 x 4.55 % = 655 200; wage 10 000 001 -> 455 000.0455 -> 455 000. -/
-- provenance: statute (cg_instruction26_rank466.pdf sha f578f295, p. 160 «soit 14 400 000 FCFA l'année»: 14400000*0.0455 = 655200)
#guard CgGlobal.Salary.pensionCeiling26 == 14400000 ∧ CgGlobal.Salary.cnssPension26 20000000 == 655200 ∧ CgGlobal.Salary.cnssPension26 10000001 == 455000

/- CGI 116 B «Célibataire, divorcé ou veuf ... 1 part», «Célibataire ou divorcé ayant un enfant à charge : 2 parts»,
   «jusqu'à un maximum de 6,5 parts» (13 half-parts): single with 12 children -> 13; married with 9 -> 13; with 8 -> 12. -/
-- provenance: statute (cg_lf2026 sha 287e3836, CGI 116 B «jusqu'à un maximum de 6,5 parts»)
#guard CgTax.halfParts false 12 == 13 ∧ CgTax.halfParts true 9 == 13 ∧ CgTax.halfParts true 8 == 12 ∧ CgGlobal.Salary.parts26 false 12 == 13 ∧ CgGlobal.Salary.parts26 false 1 == 4

/- Single parent, wages 5 000 000, one child aged 20 (under 21, 116 D 1°) -> 2 parts (116 B).
   CNSS 4.55 % = 227 500; net 4 772 500; less 20 % (art. 116 «une déduction de 20%») = 3 818 000; quotient 1 909 000:
   1 200 + 10 % x 885 000 + 15 % x 409 000 = 1 200 + 88 500 + 61 350 = 151 050 a part; x 2 = 302 100.
   Below the CNSS ceiling, so Salary.out26 equals the line result. -/
def hKid : HouseholdLine := { id := "k", year := 2026, adults := [{ wages := 5000000 }], children := [{ age := 20 }] }
-- provenance: statute (cg_lf2026 sha 287e3836, CGI 116 B «ayant un enfant à charge : 2 parts», 116 D «moins de 21 ans», 116 G(1) «10%», «15%»: arithmetic above)
#guard (CgGlobal.Y2026.Pit.out26 hKid).incomeTax == 302100 ∧ (CgGlobal.Salary.out26 hKid).incomeTax == 302100

/- CGI 116 D 1° «moins de 21 ans»: a child aged 21 without justified studies is not a dependant, so the single earner
   keeps 1 part. Pay 5 000 000; CNSS 4,55 % = 227 500; net 4 772 500; less 20 % (954 500) = 3 818 000 (already a
   multiple of 1 000); per part 1 200 + 10 % x 885 000 + 15 % x 2 000 000 + 20 % x 318 000 = 1 200 + 88 500 + 300 000
   + 63 600 = 453 300 (child aged 20 instead: 2 parts, 302 100, guard above). -/
def hKid21 : HouseholdLine := { id := "k", year := 2026, adults := [{ wages := 5000000 }], children := [{ age := 21 }] }
-- provenance: statute (cg_lf2026 sha 287e3836, CGI 116 D 1° «moins de 21 ans», 116 G(1) «1 200 F CFA», «10%», «15%», «20%»: arithmetic above = 453300)
#guard (CgGlobal.Y2026.Pit.out26 hKid21).incomeTax == 453300 ∧ (CgGlobal.Salary.out26 hKid21).incomeTax == 453300

end CgGlobal.PinsO8c
