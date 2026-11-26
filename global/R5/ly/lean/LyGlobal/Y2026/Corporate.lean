import LyGlobal.Corporate
import LyGlobal.Social

/-! # Libya 2026: income tax on companies and retained Law 44/1970 charge

(changed): Income Tax Law 7/2010 art. 70 (20 %) not amended (Libyan Legal Compendium record,
23.11.2026: Law 2/2017 and Law 1/2025 touch art. 25 only). The Jihad tax on company profits (Law 44/1970, 4 %) was ruled
unconstitutional (Supreme Court, challenge 5/64 J., 3.2.2025) and cancelled from 14.7.2025 by Minister of Finance
directive 380/33 (EY alert 5.8.2025; secondary): the primary instrument remains unread. The 2025 computation is carried forward, 2026 unverified. The family keeps its 2025 name. -/

namespace LyGlobal.Y2026
open TaxKernel TaxKernel.Global R5Common LyGlobal

def citStatute26 : String :=
  "Income Tax Law 7/2010 art. 63, 66, 70 (20 %); 2026: art. 70 not amended (Libyan Legal Compendium record 23.11.2026: Law 2/2017 and Law 1/2025 amend art. 25 only); Law 44/1970 charge: carried forward, 2026 unverified; cancellation instrument unread"

def corporate26 : Family :=
  { corporate with
    run := fun _ g _ =>
      if g.entity != .company then [] else
      [it.citCharge g.company citStatute26] ++
        ((corporate.run [] { g with year := 2025 } []).filter fun ch => ch.tax == "ضريبة الجهاد").map fun ch =>
          { ch with statute := ch.statute ++ "; carried forward, 2026 unverified (cancellation instrument unread; 2025 model computation retained)" } }

def corporateUnsupported26 (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  ["income tax: exempt income and branch expense limits (art. 66: head-office charges ≤ 5 % of administrative expenses) taken as given",
   "Law 44/1970 company charge: carried forward, 2026 unverified; alleged cancellation judgment and directive unread"]
  ++ (if g.company.lossesForward ≠ 0 then ["losses: offset in full (no time limit applied)"] else [])

/-- The 2026 notes of the households: the 2025 social-security note (f35 2026-11-26: 2200 is applied on the 2026 key,
see LyGlobal/Social.lean). -/
def householdUnsupported26 (g : CanonGlobal) : List String := LyGlobal.socialUnsupported g

def unsupported26 (g : CanonGlobal) : List String := corporateUnsupported26 g ++ householdUnsupported26 g

def gC : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { profit := 1000000 } }
def gH : CanonGlobal := { id := "h", household := { id := "h", adults := [{ wages := 24000 }] } }
-- profit 1 000 000: the CIT only, 200 000 (2025: 200 000 + Jihad 21 260 in the 2025 fix)
#guard ((corporate26.run [] gC []).map (·.due)) == [200000, 21260]
#guard ((corporate.run [] gC []).map (·.due)) == [200000, 21260]
#guard corporate26.name == corporate.name
#guard (corporate26.run [] gH []).isEmpty
#guard unsupported26 gH == LyGlobal.socialUnsupported gH

end LyGlobal.Y2026
