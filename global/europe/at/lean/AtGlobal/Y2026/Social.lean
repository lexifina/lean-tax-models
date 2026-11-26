import AtGlobal.Social

/-! # Austria 2026: 2200 employer KV and PV on the 2026 Höchstbeitragsgrundlage (FLAF, AV, IESG, UV and WBF added, 2026-11-23)

RESEARCH_ERRATA (at, SV-Werte 2026): BGBl. II Nr. 263/2025, tägliche Höchstbeitragsgrundlage 215,00 ->
231,00 € (monthly 6 930 €, Sonderzahlungen 13 860 € by ASVG § 45 (3), § 54): 12 x 6 930 + 13 860 = 97 020 € a year;
Geringfügigkeitsgrenze 551,10 € unchanged (ASVG § 810 (3)). (at 17, 18): ASVG § 51 Dienstgeber 3,78 % (KV)
and 12,55 % (PV) untouched 2025-01-01..2026-11-22 (A). The family's other parts (FLAF-DB, AV, IESG, UV, WBF,
Kommunalsteuer): adds them for 2026 ((FLAF 3,7 % ab 2025) and at 20 (UV 1,1 %, A; IESG-Zuschlag 0,10 %); AV 2,95 % (AMPFG § 2 since 1.1.2024) and WBF 0,5 % (WBFBG § 3) as read): the
2025 rates, with the 2026 Höchstbeitragsgrundlage 97 020 € as ceiling of AV, IESG and UV, and 12 x 6 930 = 83 160 € for the WBF (allgemeine Beitragsgrundlage, no Sonderzahlungen). -/

/-! nc1: FLAG1967 §41(4)(f), official RIS Fassung vom26.11.2026,
https://www.ris.bka.gv.at/GeltendeFassung.wxe?Abfrage=Bundesnormen&Gesetzesnummer=10008220&FassungVom=2026-11-26
source SHA2564a2078b77645a910dc1bbdad8e2a0268e7907e5b47be92ab3ed1c501b21dd45f.
Operative words: "Arbeitslöhne von Personen, die ab dem Kalendermonat gewährt
werden, der dem Monat folgt, in dem sie das60.Lebensjahr vollendet haben".
§41(5): "Ab dem Kalenderjahr2025 beträgt der Beitrag3,7v.H.der Beitragsgrundlage".
2026 rate unchanged. Household wages only; full-year age61+ qualifies,
age60 needs atFlafAgeExemptFullYear=true to declare every paid month follows
the birthdaymonth. Partial-year timing and mixed company workforce remain
uncomputed. 2025 retains its existing constant-age profile and outputs.
-/

namespace AtGlobal.Y2026.Social
open TaxKernel TaxKernel.Global

def hbgl26 : Int := 12 * 6930 + 13860

def kv : Contribution := { AtGlobal.Social.c0 with ceiling := hbgl26 }
def pv : Contribution := { AtGlobal.Social.c1 with ceiling := hbgl26 }

def ev : String := "; 2026: Höchstbeitragsgrundlage 231 € a day = 6 930 € a month, Sonderzahlungen 13 860 € (ASVG § 45 (1), (3), § 54; BGBl. II Nr. 263/2025): 97 020 € a year"

def contribs26 : List (Contribution × String) :=
  [(kv, "ASVG § 51 (1) Z 1 lit. b, (3): Dienstgeber 3,78 %" ++ ev), (pv, "ASVG § 51 (3) Z 2: Dienstgeber 12,55 %" ++ ev)]

def charges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then
    if g.company.payroll ≤ 0 then [] else
    let n : Int := max 1 (g.company.employees : Int)
    let avg := g.company.payroll / n
    contribs26.map fun (c, st) =>
      charge .sscEmployer c.name g.company.payroll id (fun _ => n * c.amount avg) (event := "payroll") (level := .social) (statute := st)
  else
    (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages && 14 * 55110 < a.wages * 100)).flatMap fun (a, i) =>
      contribs26.map fun (c, st) =>
        charge .sscEmployer c.name a.wages id (fun x => c.amount x) (event := s!"adult {i + 1}") (level := .social)
          (bearer := .employer) (statute := st)

/-- KommStG 1993 § 9 (3 %) for 2026: § 9 in force since 19.12.2001, RIS Fassung
vom 22.11.2026; charged as in 2025 (company payroll spread over employees; each adult's wages, geringfügig included). -/
def komm26 : String :=
  "KommStG 1993 § 9: 3% der Bemessungsgrundlage (§ 5); 2026: § 9 unchanged since 19.12.2001 (RIS Fassung vom 22.11.2026)"

def kommCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then
    if g.company.payroll ≤ 0 then [] else
    let n : Int := max 1 (g.company.employees : Int)
    let avg := g.company.payroll / n
    [charge .payroll AtGlobal.Social.c5.name g.company.payroll id (fun _ => n * AtGlobal.Social.c5.amount avg) (event := "payroll")
      (level := .social) (statute := komm26)]
  else
    (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).map fun (a, i) =>
      charge .payroll AtGlobal.Social.c5.name a.wages id (fun x => AtGlobal.Social.c5.amount x) (event := s!"adult {i + 1}")
        (level := .social) (bearer := .employer) (statute := komm26)

/-- 2026 Dienstgeber contributions beside KV and PV: the 2025 rates (c2 FLAF 3,7 %, no ceiling; c3 AV 2,95 %, c4 IESG-Zuschlag 0,10 %, cUV 1,1 %) on the 2026 ceiling, WBF 0,5 % to 12 x 6 930. -/
def c2 : Contribution := AtGlobal.Social.c2
def c3 : Contribution := { AtGlobal.Social.c3 with ceiling := hbgl26 }
def c4 : Contribution := { AtGlobal.Social.c4 with ceiling := hbgl26 }
def cUV : Contribution := { AtGlobal.Social.cUV with ceiling := hbgl26 }
def cWBF : Contribution := { AtGlobal.Social.cWBF with ceiling := 12 * 6930 }

def st2 : String := "FLAG 1967 § 41 (5): ab 2025 3,7 v.H. (2026 unchanged, RIS Fassung vom 22.11.2026)"
def st3 : String := "AMPFG § 2 (1), (3): 5,9 vH, Dienstgeber die Hälfte" ++ ev
def st4 : String := "IESG § 12 (1) Z 4; IESG-ZuschlagsVO: 0,1 vH (2026: the 2026 Verordnung not read, 0,1 vH since 1.1.2022)" ++ ev
def stUV : String := "ASVG § 51 (1) Z 2, (3): 1,1% (Dienstgeber zur Gänze); (6): from age 60 paid by the Unfallversicherung" ++ ev
def stUVg : String := "ASVG § 5 (2), § 53a (1): Unfallversicherung 1,1% (geringfügig Beschäftigte)"
def stWBF : String := "WBFBG § 3 (1) a, (2): 5 v. T. der allgemeinen Beitragsgrundlage (12/14 of the pay, at most 83 160 € in 2026: 12 x 6 930)"

/-- FLAF, AV, IESG on a household adult's wages (not geringfügig), UV, WBF as in 2025. -/
def moreCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then
    if g.company.payroll ≤ 0 then [] else
    let n : Int := max 1 (g.company.employees : Int)
    let avg := g.company.payroll / n
    [(c2, st2, Oecd.payroll), (c3, st3, .sscEmployer), (c4, st4, .sscEmployer)].map fun (c, st, o) =>
      charge o c.name g.company.payroll id (fun _ => n * c.amount avg) (event := "payroll") (level := .social) (statute := st)
  else
    (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).flatMap fun (a, i) =>
      let ev_ := s!"adult {i + 1}"
      -- FLAG 1967 §41(4)(f): every wage month follows the 60th birthday
      -- when attained age is above 60. At age 60, the explicit fact declares
      -- that all wage months are after that birthday month.
      let fullYearAgeExempt := a.age > 60 ||
        (a.age >= 60 && (g.household.bool? "atFlafAgeExemptFullYear").getD false)
      let flaf := if fullYearAgeExempt then [] else
        [charge .payroll c2.name a.wages id (fun x => c2.amount x) (event := ev_)
          (level := .social) (bearer := .employer) (statute := st2)]
      if a.wages * 100 ≤ 14 * 55110 then
        flaf ++ [charge .sscEmployer cUV.name a.wages id (fun x => cUV.amount x) (event := ev_) (level := .social) (bearer := .employer) (statute := stUVg)]
      else
        flaf ++ [charge .sscEmployer c3.name a.wages id (fun x => c3.amount x) (event := ev_) (level := .social) (bearer := .employer) (statute := st3),
         charge .sscEmployer c4.name a.wages id (fun x => c4.amount x) (event := ev_) (level := .social) (bearer := .employer) (statute := st4)]
        ++ (if a.age < 60 then [charge .sscEmployer cUV.name a.wages id (fun x => cUV.amount x) (event := ev_) (level := .social) (bearer := .employer) (statute := stUV)] else [])
        ++ [charge .sscEmployer cWBF.name a.wages AtGlobal.Social.regularPay (fun x => cWBF.amount x) (event := ev_) (level := .social) (bearer := .employer) (statute := stWBF)]

#guard AtGlobal.Social.c5.amount 50000 == 1500
#guard AtGlobal.Social.c5.name == "Kommunalsteuer"

def families : List Family :=
  [{ name := "2200/3000 employer contributions", covers := [.payroll, .sscEmployer], run := fun _ g _ => charges g ++ moreCharges g ++ kommCharges g }]

def unsupported26 (g : CanonGlobal) : List String :=
  if (g.entity == .company && g.company.payroll > 0) || g.household.adults.any (fun a => 0 < a.wages) then
    ["2026 employer contributions: KV, PV, AV, IESG-Zuschlag, Unfallversicherung on the 2026 ceiling 97 020 €, Dienstgeberbeitrag zum FLAF, Wohnbauförderungsbeitrag (83 160 €), Kommunalsteuer (added FLAF, AV, IESG, UV, WBF); the 2026 IESG-Zuschlag Verordnung not read (0,1 vH assumed); apprentices' AV 2,3 % and the AV reductions for older workers not applied; geringfügige Beschäftigung (up to 14 x 551,10 €): FLAF and UV only"]
  else []

#guard hbgl26 == 97020
-- below both ceilings nothing changes; at and above 97 020 the 2026 ceiling binds (2025: 90 300)
#guard kv.amount 50000 == AtGlobal.Social.c0.amount 50000
#guard pv.amount 50000 == AtGlobal.Social.c1.amount 50000
#guard kv.amount 200000 == kv.amount 97020
#guard AtGlobal.Social.c1.amount 200000 == AtGlobal.Social.c1.amount 90300
#guard pv.amount 95000 > AtGlobal.Social.c1.amount 95000
#guard pv.amount 50000 == 6275
#guard c2.amount 50000 == 1850
#guard c2.amount 200000 == 7400
#guard c3.amount 50000 == 1475
#guard c3.amount 200000 == c3.amount 97020
#guard c3.amount 200000 == 2862
#guard c4.amount 50000 == 50
#guard c4.amount 200000 == 97
#guard cUV.amount 50000 == 550
#guard cUV.amount 200000 == 1067
#guard cWBF.amount (AtGlobal.Social.regularPay 70000) == 300
#guard cWBF.amount (AtGlobal.Social.regularPay 200000) == 415

end AtGlobal.Y2026.Social
