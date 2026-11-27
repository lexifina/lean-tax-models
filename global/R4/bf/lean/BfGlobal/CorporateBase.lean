import BfGlobal.Corporate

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

/-- Art. 89: round positive annual turnover down before computing the minimum. -/
def corporateTurnoverBase (turnover : Int) : Int := pos turnover / 100000 * 100000

def corporateBaseFamily (f : Family) : Family :=
  { f with run := fun args g prev =>
      if g.entity != .company then f.run args g prev else
      let co := { g.company with turnover := corporateTurnoverBase g.company.turnover }
      (f.run args { g with company := co } prev).map fun c =>
        if c.tax == "Impôt sur les sociétés" && c.bearer == .entity then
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
      if f.name == corporate.name then corporateBaseFamily f else f)
    unsupported := fun args g => (m.unsupported args g).map (fun note =>
      if (effectiveRsiOption g || ordinaryRsiRegime g) && note == "CGI art. 24: 300 000 F floor for the régime du réel simplifié not applied" then
        if effectiveRsiOption g then
          "CGI arts. 89/535: effective RSI option minimum computed; ordinary regime/history/first-period classification remains incomplete"
        else "CGI arts. 89/529: ordinary annual RSI minimum computed; other regime/history/first-period classification remains incomplete"
      else note) }

end BfGlobal
