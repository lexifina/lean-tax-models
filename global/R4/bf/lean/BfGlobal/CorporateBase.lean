import BfGlobal.Corporate
import BfGlobal.ChargeIds

/-! # Burkina Faso: turnover base for the ordinary company minimum, 2025 and 2026

CGI art. 89: "le chiffre d'affaires ... est arrondi aux cent mille (100.000) francs CFA inferieurs".
Read in official DGI CGI 2024 and CGI 2026, unchanged by the read LF/LFR 2025 amendments.
URLs, versions, hashes and conditions: global/owners/BF/CIT_BASE_REVIEW.md.
The current ordinary corporate family uses turnover only for its minimum.
Other families receive the original annual turnover; taxable profit and withholding are unchanged.
-/

namespace BfGlobal
open TaxKernel TaxKernel.Global

/-- An effective option under CGI art. 535, not a proposed election.
The option is an exception for an eligible CME taxpayer; the caller supplies its
actual in-force status for the selected year. Art. 529 ends RSI at 50 million. -/
def effectiveRsiOption (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) &&
  g.company.flags.contains "bfRsiOption" && g.company.turnover < 50000000

/-- CGI arts. 527/529: ordinary full-year RSI at 15 to below 50 million CFA.
Actual art. 530 RNI election or art. 527 retained RNI status is an exception
supplied for this year; no confirmation flag is needed for ordinary RSI.
Partial first-period classification is outside this annual convention. -/
def ordinaryRsiRegime (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) &&
  g.company.turnover >= 15000000 && g.company.turnover < 50000000 &&
  !(g.company.flags.contains "bfRniOption") &&
  !(g.company.flags.contains "bfRniRegimeContinues")

/-- Art. 89: 300000 CFA RSI minimum; an actual approved-centre member receives
50 percent reduction of that minimum. Figures read for both 2025 and 2026. -/
def rsiOptionMinimum (g : CanonGlobal) : R4.MinTax :=
  if g.company.flags.contains "bfApprovedManagementCentre" then
    { minT with bp := 25, floor := 150000 }
  else { minT with floor := 300000 }

/-- CGI art. 90: "Les societes nouvellement creees sont exonerees du minimum
forfaitaire pour leur premier exercice d'exploitation." The flag records both
new legal creation and the actual first operating exercise for the selected year. -/
def newCompanyFirstOperatingExercise (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) &&
  g.company.flags.contains "bfNewCompanyFirstOperatingExercise"

/-- CGI (édition officielle 2026) art. 533: « Sont imposables à la contribution des micro-entreprises, les contribuables
exerçant une activité professionnelle à titre indépendant dont le chiffre d'affaires annuel est inférieur à quinze millions
(15.000.000) de francs CFA »; art. 533-1 (loi n°035-2020/AN art. 31, loi n°029-2022/ALT art. 59): « Sont soumises à la
Contribution des micro-entreprises- régime déclaratif : ... Les personnes morales dont le chiffre d'affaires est inférieur à
15 000 000 de francs CFA »; art. 534: not for a profession libérale « quelle que soit la forme juridique »; art. 535: option
for the réel simplifié. A company with a stated turnover below 15 000 000 F therefore pays the contribution of art. 536 and
not the impôt sur les sociétés with its minimum, unless an option (bfRsiOption, bfRniOption, bfRniRegimeContinues) or the
profession libérale exception (flag bfLiberalProfession) is stated. A turnover that is not stated (0) changes nothing. -/
def cmeCompany (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) && g.company.turnover > 0 && g.company.turnover < 15000000 &&
  !(effectiveRsiOption g) && !(g.company.flags.contains "bfRniOption") &&
  !(g.company.flags.contains "bfRniRegimeContinues") && !(g.company.flags.contains "bfLiberalProfession")

/-- Art. 536: tariff by class (turnover) and zone. Zone A (Ouagadougou and Bobo-Dioulasso) unless the flag bfCmeZoneB,
bfCmeZoneC or bfCmeZoneD states another place. -/
def cmeCompanyDue (g : CanonGlobal) : Int :=
  let t := g.company.turnover
  let k : Nat := if t ≤ 1500000 then 7 else if t ≤ 3000000 then 6 else if t < 5000000 then 5 else if t ≤ 7000000 then 4
    else if t ≤ 9000000 then 3 else if t ≤ 11000000 then 2 else if t ≤ 13000000 then 1 else 0
  let row : List Int :=
    if g.company.flags.contains "bfCmeZoneD" then [80000, 48000, 30000, 18000, 14000, 6000, 3500, 2000]
    else if g.company.flags.contains "bfCmeZoneC" then [120000, 80000, 54000, 42000, 30000, 12000, 9000, 2500]
    else if g.company.flags.contains "bfCmeZoneB" then [160000, 120000, 80000, 60000, 42000, 20000, 12000, 6000]
    else [200000, 160000, 120000, 80000, 60000, 30000, 20000, 10000]
  row.getD k 0

/-- Art. 89: round positive annual turnover down before computing the minimum. -/
def corporateTurnoverBase (turnover : Int) : Int := pos turnover / 100000 * 100000

def corporateBaseFamily (f : Family) : Family :=
  { f with run := fun args g prev =>
      if g.entity != .company then f.run args g prev else
      let co := { g.company with turnover := corporateTurnoverBase g.company.turnover }
      (f.run args { g with company := co } prev).map fun c =>
        if c.isId BfGlobal.ChargeIds.ImpotSurLesSocietes && c.bearer == .entity then
          if cmeCompany g then
            { c with tax := "Contribution des micro-entreprises (régime déclaratif)", due := cmeCompanyDue g,
                     statute := "CGI 2026 arts. 533, 533-1 (personnes morales, chiffre d'affaires inférieur à 15 000 000 F), 536 (tarif par classe et zone; zone A unless bfCmeZoneB/C/D); replaces the impôt sur les sociétés and its minimum; options of art. 535 and the art. 534 exceptions by flag" }
          else
          let corrected := if newCompanyFirstOperatingExercise g then
            R4.citCharge citR { minT with bp := 0, fixed := 0, floor := 0 } co
              "CGI arts. 87/90 (2025/2026): newly created company in its first operating exercise, minimum exempt; ordinary profit tax retained; owners/BF/FIRST_EXERCISE_REVIEW.md" (step := 1000)
            else if effectiveRsiOption g || ordinaryRsiRegime g then
            R4.citCharge citR (rsiOptionMinimum g) co
              (if effectiveRsiOption g then "CGI arts. 87, 89, 535 (2025/2026): effective CME-to-RSI option, minimum floor 300000 CFA; approved-centre membership halves minimum; owners/BF/RSI_OPTION_REVIEW.md" else
                "CGI arts. 87, 89, 527, 529, 530 (2025/2026): ordinary annual RSI, minimum floor 300000 CFA; actual normal-regime election/history exceptions honoured; approved-centre membership halves minimum; owners/BF/ORDINARY_RSI_REVIEW.md") (step := 1000)
            else c
          { corrected with statute := corrected.statute ++ "; CGI art. 89: turnover rounded down to 100,000 CFA before the minimum (2025/2026); owners/BF/CIT_BASE_REVIEW.md" }
        else c }

def withCorporateBase (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families.map (fun f =>
      if f.isFamily corporate then corporateBaseFamily f else f)
    unsupported := fun args g => (m.unsupported args g).map (fun note =>
      if (effectiveRsiOption g || ordinaryRsiRegime g) && note == "CGI art. 24: 300 000 F floor for the régime du réel simplifié not applied" then
        if effectiveRsiOption g then
          "CGI arts. 89/535: effective RSI option minimum computed; ordinary regime/history/first-period classification remains incomplete"
        else "CGI arts. 89/529: ordinary annual RSI minimum computed; other regime/history/first-period classification remains incomplete"
      else note) }

end BfGlobal
