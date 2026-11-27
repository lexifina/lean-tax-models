import ClGlobal.Social
import ClGlobal.Y2026.Pit.Basic

/-!
# CL 2026: employer contributions (2200) (research entry 18)
* Ley 19.728 art. 5 b): 2,4 %, unchanged (LeyChile version from 1.6.2026 read by research).
* Ley 21.735 art. cuarto transitorio b): "A partir del primer dia del mes decimo septimo siguiente al de la publicacion
  de esta ley, la tasa de cotizacion sera de 3,5%": 1,0 % to July 2026, 3,5 % from 1.8.2026.
* Separate SIS (Superintendencia de Pensiones capture 27.1.2026): 1,54 % from January 2026 (February to
  July not captured: 1,54 % assumed). Ley 21.735 art. octavo transitorio: «sustituirá la cotización que establece
  el decreto ley N° 3.500, de 1980, para tal efecto» starting 1.8.2026; the new employer contribution finances SIS.
* DL 3.500 art. 16 and Ley 19.728 art. 6: annual indexed UF ceilings, adjusted only on a positive real-wage-index
  variation; the official SP notices establish provisional January and definitive February ceilings for 2026. Exact
  Spanish quotes and amounts sit beside the copied parameters. SII daily UF is the last day before each contribution-
  payment month; values are from SII uf2025.htm and uf2026.htm.
  ClGlobal/Y2026/Pit/Params.lean.
-/

namespace ClGlobal.Y2026.Social
open TaxKernel TaxKernel.Global AmerCommon ClGlobal ClGlobal.Social

def afpCap26 (i : Nat) : Int := ClTax26.ufCap (ClTax26.topeUFTenthsOfMonth i) (ClTax26.at! ClTax26.ufPrev i)
def afcCap26 (i : Nat) : Int := ClTax26.ufCap (ClTax26.topeAFCOfMonth i) (ClTax26.at! ClTax26.ufPrev i)
def contribs26 : List EmpContrib :=
  [{ name := afcName, cap := afcCap26, rates := [(0, 240)],
     statute := "Ley 19.728 art. 5 b), 6; 2026 official SP notices 16885/16921 set the month-specific AFC cap" },
   { name := sisName, cap := afpCap26, rates := [(0, 154), (7, 0)], -- Ley 21.735 art. octavo transitorio
     statute := "DL 3.500 art. 16, 59; 2026 pension cap from SP notices 16885/16921; separate SIS replaced from August under Ley 21.735 art. octavo transitorio" },
   { name := l21735Name, cap := afpCap26, rates := [(0, 100), (7, 350)],
     statute := "Ley 21.735 art. cuarto transitorio b); DL 3.500 art. 16; 2026 monthly cap from official SP notices 16885/16921" }]
/-- Current2026 art5(b) employer unemployment rates on the representative company payroll.
The private2025year selects the existing company calculation; caps use the 2026 official SP ceilings and SII UF values. -/
def employer26 : Family :=
  { empF contribs26 with
    run := fun args g p =>
      if g.entity == .company then
        (empCharges contribs26 { g with year := 2025 }).map fun ch =>
          { ch with statute := ch.statute ++ ";2026: currentLey19728art5(b)2.4%indefinite/3%fixed/domestic read in officialLeyChile2026-11-01 version. Representativeuniformclassification andequalannualworkerpay; caps use the official 2026 SP notices and prior-month-end SII UF. SIS,retirement andaccident contributions oncompanypayroll notcomputed." }
      else (empF contribs26).run args g p }

def families : List Family := [employer26]
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  ((empNotes g).filter fun n => !n.startsWith "employer contributions (2200) on a company")
  ++ when (g.entity == .company) "2026companypayroll: unemployment insurance only; equalannualwages anduniformfinalclassification/exemption. SIS,Law21735retirement andaccident contributions notcomputed; 2026 statutory caps and SII UF are modelled."
  ++ when (g.household.adults.any fun a => 0 < a.wages) "2026 contribution inputs spread each adult's annual wages equally over 12 months; separate apportionment among multiple employers and public-sector opt-in allowances are not modelled."

-- January/February figures are quoted at their parameter definitions; UF array is Dec 2025-Nov 2026.
#guard ClTax26.topeUFTenthsOfMonth 0 == 899 && ClTax26.topeUFTenthsOfMonth 1 == 900
#guard ClTax26.topeAFCOfMonth 0 == 1351 && ClTax26.topeAFCOfMonth 1 == 1352
#guard ClTax26.ufPrev.head! == 3972796 && ClTax26.ufPrev.getLast! == 4143989
#guard afpCap26 0 == 3571544 && afpCap26 1 == 3573546
#guard afcCap26 0 == 5367247 && afcCap26 1 == 5368261
-- The 2025 key remains on 87.8 UF AFP/health and 131.8/131.9 UF AFC.
#guard ClTax.topeUFTenths == 878 && ClTax.topeAFCOfMonth 0 == 1318 && ClTax.topeAFCOfMonth 1 == 1319
#guard ClTax.ufPrev.head! == 3841669 && ClTax.ufPrev.getLast! == 3964359
-- Boundaries: pension/health deductions saturate above the cap; AFC reaches its own higher cap.
#guard (ClTax26.wageContrib 0 (afpCap26 0 - 10000) 0).1 != (ClTax26.wageContrib 0 (afpCap26 0) 0).1
#guard (ClTax26.wageContrib 0 (afpCap26 0) 0).1 == (ClTax26.wageContrib 0 (afpCap26 0 + 10000) 0).1
#guard (ClTax26.wageContrib 0 (afcCap26 0 - 10000) 0).2.2 != (ClTax26.wageContrib 0 (afcCap26 0) 0).2.2
#guard (ClTax26.wageContrib 0 (afcCap26 0) 0).2.2 == (ClTax26.wageContrib 0 (afcCap26 0 + 10000) 0).2.2
-- 2026, 1 000 000 a month: separate SIS 7 x 15 400 = 107 800; Ley 21.735 7 x 10 000 + 5 x 35 000 = 245 000
-- (2025: 192 900 and 50 000); cesantia 288 000 both years; 5 000 000 a month: per-month formula (cl18_patch.py)
#guard ((contribs26.find? (fun c => c.name == sisName)).map (fun c => (yearContrib 12000000 c.cap c.rates).2)) == some 107800
#guard (yearContrib 12000000 afpCap26 [(0, 100), (7, 350)]).2 == 245000
#guard (yearContrib 12000000 afcCap26 [(0, 240)]).2 == 288000
#guard ((contribs26.find? (fun c => c.name == sisName)).map (fun c => (yearContrib 60000000 c.cap c.rates).2)) ==
  some ((List.range 7).foldl (fun total month => total + divR .halfUp (afpCap26 month * 154) 10000) 0)
#guard (yearContrib 60000000 afpCap26 [(0, 100), (7, 350)]).2 == 899725

end ClGlobal.Y2026.Social
