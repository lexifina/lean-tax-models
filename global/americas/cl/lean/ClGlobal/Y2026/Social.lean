import ClGlobal.Social
import ClGlobal.Y2026.Pit.Basic

/-!
# CL 2026: employer contributions (2200) (research entry 18)
* Ley 19.728 art. 5 b): 2,4 %, unchanged (LeyChile version from 1.6.2026 read by research).
* Ley 21.735 art. cuarto transitorio b): "A partir del primer dia del mes decimo septimo siguiente al de la publicacion
  de esta ley, la tasa de cotizacion sera de 3,5%": 1,0 % to July 2026, 3,5 % from 1.8.2026.
* SIS (Superintendencia de Pensiones page captures 27.1.2026, 22.10.2026 and live): 1,54 % from January 2026 (February to
  July not captured: 1,54 % assumed), 1,78 % from August, 1,79 % from November 2026.
* Topes and UF: those of the 2026 PIT copy (`ClTax26.topeUFTenths`, `topeAFCOfMonth`, `ufPrev`), which still hold the
  2025 values (the 2026 Superintendencia resolutions were not read): exact below the topes, B above them.
-/

namespace ClGlobal.Y2026.Social
open TaxKernel TaxKernel.Global AmerCommon ClGlobal ClGlobal.Social

def afpCap26 (i : Nat) : Int := ClTax26.ufCap ClTax26.topeUFTenths (ClTax26.at! ClTax26.ufPrev i)
def afcCap26 (i : Nat) : Int := ClTax26.ufCap (ClTax26.topeAFCOfMonth i) (ClTax26.at! ClTax26.ufPrev i)
def contribs26 : List EmpContrib :=
  [{ name := afcName, cap := afcCap26, rates := [(0, 240)],
     statute := "Ley 19.728 art. 5 b) (2,4 %, indefinite contract; LeyChile version from 1.6.2026); tope of the 2026 PIT copy (2025 value, 2026 resolution not read)" },
   { name := sisName, cap := afpCap26, rates := [(0, 154), (7, 178), (10, 179)],
     statute := "DL 3.500 art. 59: SIS 1,54 % from January 2026 (February-July not captured, assumed), 1,78 % from August, 1,79 % from November 2026 (Superintendencia de Pensiones); tope of the 2026 PIT copy (2025 value)" },
   { name := l21735Name, cap := afpCap26, rates := [(0, 100), (7, 350)],
     statute := "Ley 21.735 art. cuarto transitorio b): 1,0 % to July 2026, 3,5 % from 1.8.2026; tope of the 2026 PIT copy (2025 value)" }]
/-- Current2026 art5(b) employer unemployment rates on the representative company payroll.
The private2025year selects the existing company calculation; caps remain explicitly unverified. -/
def employer26 : Family :=
  { empF contribs26 with
    run := fun args g p =>
      if g.entity == .company then
        (empCharges contribs26 { g with year := 2025 }).map fun ch =>
          { ch with statute := ch.statute ++ ";2026: currentLey19728art5(b)2.4%indefinite/3%fixed/domestic read in officialLeyChile2026-11-01 version. Representativeuniformclassification andequalannualworkerpay; caps/UF carried forward, 2026 unverified. SIS,retirement andaccident contributions oncompanypayroll notcomputed." }
      else (empF contribs26).run args g p }

def families : List Family := [employer26]
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  ((empNotes g).filter fun n => !n.startsWith "employer contributions (2200) on a company")
  ++ when (g.entity == .company) "2026companypayroll: unemployment insurance only; equalannualwages anduniformfinalclassification/exemption. SIS,Law21735retirement andaccident contributions notcomputed; caps/UF carried forward, 2026 unverified."
  ++ when (g.household.adults.any fun a => 0 < a.wages) "employer contributions 2026: topes and UF of the 2026 PIT copy (2025 values; the 2026 Superintendencia resolutions not read): exact below the topes (B)"

-- 2026, 1 000 000 a month: SIS 7 x 15 400 + 3 x 17 800 + 2 x 17 900 = 197 000; Ley 21.735 7 x 10 000 + 5 x 35 000 = 245 000
-- (2025: 192 900 and 50 000); cesantia 288 000 both years; 5 000 000 a month: per-month formula (cl18_patch.py)
#guard (yearContrib 12000000 afpCap26 [(0, 154), (7, 178), (10, 179)]).2 == 197000
#guard (yearContrib 12000000 afpCap26 [(0, 100), (7, 350)]).2 == 245000
#guard (yearContrib 12000000 afcCap26 [(0, 240)]).2 == 288000
#guard (yearContrib 60000000 afpCap26 [(0, 154), (7, 178), (10, 179)]).2 == 676636
#guard (yearContrib 60000000 afpCap26 [(0, 100), (7, 350)]).2 == 844975

end ClGlobal.Y2026.Social
