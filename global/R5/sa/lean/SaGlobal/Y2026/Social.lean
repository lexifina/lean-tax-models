import SaGlobal.Model

/-! # Saudi Arabia 2026: GOSI employer contributions (2200). Builder 3, sixth session.
Research D2 (`y2026/research/sa.json` entry 4, A): new entrants (Law 1445H, first insured from 3.7.2024) pay annuities
of 19 % to June 2026 and 20 % from July 2026 (decision 1022 item 3(1)(c): "from the month after twenty-four months" of the
law), employer half 9.5 % then 10 %. Law 1421H contributors, occupational hazards, SANED and the SAR 45,000 ceiling
unchanged (Law 1421H text captured 07.08.2025, B). The 2025 family is copied with the two annuity lines moved. -/

namespace SaGlobal.Y2026
open TaxKernel TaxKernel.Global R5Common

def social26 : Family :=
  { name := "2200 GOSI employer contributions", covers := [.sscEmployer],
    run := fun _ g _ =>
      if g.entity == .company then (SaGlobal.companySocial2025 { g with year := 2025 }).map fun ch =>
        { ch with statute := ch.statute ++ "; carried forward, 2026 unverified (2025 company contribution rule; new-entrant2026 allocation not read)" }
      else
      let nat := nationalitySa g
      if nat == "gcc" then [] else
      if gosiScheme g == "1445" then
        employerPart "GOSI occupational hazards (employer, Law 1445H)" "Social Insurance Law 1445H art. 29(1) (2 %), 8(2) (SAR 45,000 a month)" 200 1 1 g
        ++ (if nat == "national" then
          employerPart "GOSI annuities Jan-Jun 2026 (employer, Law 1445H)" "Royal Decree M/273 item 3(1)(b), 3(2): 19 % from the month after twelve months, employer half (9.5 %)" 950 1 2 g
          ++ employerPart "GOSI annuities Jul-Dec 2026 (employer, Law 1445H)" "Council of Ministers decision 1022 (26/12/1445H) item 3(1)(c), 3(2): 20 % from the month after twenty-four months (July 2026), employer half (10 %)" 1000 1 2 g
          ++ employerPart "SANED unemployment insurance (employer, Law 1445H)" sanedStatute1445 75 1 1 g
          else [])
      else if nat == "national" then
        employerOn "GOSI annuities + occupational hazards (employer, Law 1421H)" "Social Insurance Law 1421H art. 18(1) (2 %), 18(2)(a) (9 %), 19(1)(b) (SAR 45,000 a month); Royal Decree M/273 items 2(1), 4" 1100 gosiCap g
        ++ employerPart "SANED unemployment insurance (employer)" "Unemployment Insurance Law M/18 (1435H); GOSI SANED guide served 2025: employer 0.75 % (grade B)" 75 1 1 g
      else
        employerOn "GOSI occupational hazards (employer, Law 1421H)" "Social Insurance Law 1421H art. 18(1) (2 %), 19(1)(b)" 200 gosiCap g }

def socialFamilies26 : List Family := [social26]

def socialUnsupported26 (g : CanonGlobal) : List String :=
  if g.entity == .company || !(g.household.adults.any (·.wages > 0)) then [] else
  (if (g.str? "gosiScheme").isNone && (g.household.str? "gosiScheme").isNone then
    ["GOSI: every worker taken as an existing contributor (Law 1421H); a worker first insured from 3/7/2024 needs gosiScheme \"1445\" (annuities 9.5 % / 10 % in 2026)"] else [])
  ++ ["wage base = basic wage + housing per the Regulations: wages used"]

def gN : CanonGlobal := { id := "t", household := { id := "t", adults := [{ wages := 120000 }] }, raw := (Lean.Json.parse "{\"gosiScheme\": \"1445\"}").toOption.getD Lean.Json.null }
-- new entrant, 120,000 a year: hazards 2 %, annuities 9.5 % x 60,000 + 10 % x 60,000 (2025: 9 % + 9.5 %), SANED 0.75 %
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (social26.run [] gN []).map (·.due) == [2400, 5700, 6000, 900]
#guard (SaGlobal.social.run [] gN []).map (·.due) == [2400, 5400, 5700, 900]
-- Law 1421H contributor: unchanged in both years
def gO : CanonGlobal := { id := "t", household := { id := "t", adults := [{ wages := 120000 }] } }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (social26.run [] gO []).map (·.due) == (SaGlobal.social.run [] gO []).map (·.due)

end SaGlobal.Y2026
