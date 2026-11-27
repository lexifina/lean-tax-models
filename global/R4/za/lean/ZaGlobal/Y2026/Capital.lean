import ZaGlobal.Stack
import ZaGlobal.Transfers
import ZaGlobal.Y2026.Pit
import TaxKernel.Global2.MultiYear

/-! # South Africa 2026: capital gains tax stacked on the 2026 income tax (1100) and donations tax (4300)

Key 2026 = year of assessment 2027 (1 March 2026 - 28 February 2027), as the 2026 PIT (`Y2026.Pit.k26`).
* CGT (B: SARS 'CGT' page of 26/02/2026, official secondary; the Rates and Monetary Amounts
  Act 2026 not read): inclusion rate 40 % unchanged; from the 2027 year of assessment the annual exclusion is R50 000
  (R40 000) and the primary residence exclusion R3 000 000 (R2 000 000). The stacked family is rebuilt on the 2026 PIT
  (`withStack`, PATTERN.md § 2), never reused. Death-year and small-business exclusions are not modelled (as in 2025).
* Donations tax: existing computational parameters from the SARS publications (entry6,
  gradeB) are retained. Bill B34-2026 clause9 proposes an amendment to Income Tax Act
  s.56(2); Parliament showed Introduction on2026-11-27. The enacted amendment and
  assessment-year commencement are unverified. A source note marks the affected
  2026 computations; no tax parameter is changed by this metadata overlay. -/

namespace ZaGlobal.Y2026
open Lean TaxKernel TaxKernel.Global

def zaCgt26 : StackRule :=
  { zaCgt with
    statute := "Income Tax Act 58 of 1962 s. 26A; Eighth Schedule para 5 (1) (annual exclusion R50 000 from the 2027 year of assessment), para 10 (a) (inclusion rate 40 %), para 45 (1) (primary residence: R3 000 000 disregarded from the 2027 year of assessment) (SARS 'CGT' page 26/02/2026); rates: the 2027 table (Y2026/Pit.lean)",
    gainRule := { mainHomeExempt := true, mainHomeCap := 3000000 },
    exclusion := { amount := 50000 } }

def stackBase26 : GlobalModel := GlobalModel.ofCountry Pit.k26
def stackProbe26 : GlobalModel := stackBase26.withStack [zaCgt26]
def stacked26 : List Family :=
  stackProbe26.families.filter (·.name == "1100 income stacked on the 1.x income tax")
#guard stacked26.length == 1

def stackDue26 (g : CanonGlobal) : List Int :=
  ((stackProbe26.computeGlobal [] g).charges.filter (·.tax == zaCgt26.name)).map (·.due)

-- zs1 (wages 600 000, listed-share gain 240 000): (240 000 - 50 000) x 40 % = 76 000 included; 2027 table:
-- tax(676 000) - tax(600 000) = 36 % x 76 000 = 27 360 (2025: 29 010)
#guard stackDue26 zs1 == [27360] ∧ stackDue zs1 == [29010]
#guard stackDue26 zs2 == [0]
-- zs3: home gain 2 500 000 is below the R3 000 000 exclusion in 2026 (2025: 69 570)
#guard stackDue26 zs3 == [0] ∧ stackDue zs3 == [69570]
def zs4 : CanonGlobal := stackLine
  "{\"id\":\"z\",\"schema\":\"global/2.0\",\"household\":{\"id\":\"z\",\"adults\":[{\"age\":40,\"wages\":600000}]},\"disposals\":[{\"kind\":\"home\",\"proceeds\":5000000,\"cost\":1500000,\"mainHome\":true}]}"
-- zs4: home gain 3 500 000: (500 000 - 50 000) x 40 % = 180 000 included; tax(780 000) - tax(600 000) =
-- (185 215 + 39 % x 84 200) - (125 599 + 36 % x 69 800) = 218 053 - 150 727 = 67 326
#guard stackDue26 zs4 == [67326]
-- the 2026 PIT line is untouched by the stack
#guard (stackProbe26.computeGlobal [] zs1).pit == (stackBase26.computeGlobal [] zs1).pit

def donationsTax100 : Family :=
  R4.donorGiftFamily "Donations tax (20 % of donations to R30 million aggregated since 1 March 2018, 25 % above; first R150 000 a year exempt; spouses and PBOs exempt), on the donor" [(30000000, 2000)] 2500 100000 [.spouse, .charity] 7 "Income Tax Act 58 of 1962 s. 54, 56 (1) (b), (h), 56 (2) (b) (R100 000 for the 2026 year of assessment, to 28 February 2026), 59, 64 (1); SARS 'Donations Tax' page (19/08/2026). Liability: the donor (s. 59). Declared reading: each gift record is read from the donor's side (event 'gift i'), the donor's only gift of the year, on top of the record's 'prior' gifts made within 7 years (since 1 March 2018)"

/-- Source metadata generated
from cover/Y26D/generator_inputs/za_donations_source_warning.json.
The date identifies the existing computational branch, not a certified force date. -/
def donationsSourceNotes26 (g : CanonGlobal) : List String :=
  if (g.year == 2026 && !(eventDate g < "2026-03-01") &&
      g.transfers.any (fun t => t.kind == .gift &&
        !([Relation.spouse, .charity].contains t.relation))) then
    ["ZA 2026 donations: the enacted amendment to Income Tax Act s.56(2) and its assessment-year commencement are unverified. Bill B34-2026 clause 9 proposes the change; Parliament showed Introduction on 2026-11-27. The computed exemption is unverified."]
  else []

def donationsTax26 : Family :=
  -- 2025 fix (2026-11-22): ZaGlobal.donationsTax is now the 2025 R100 000 family; the R150 000 one is donationsTax150
  { ZaGlobal.donationsTax150 with
    run := fun a g p => if eventDate g < "2026-03-01" then donationsTax100.run a g p else ZaGlobal.donationsTax150.run a g p }

def transferFamilies26 : List Family := [donationsTax26]

def donT (d : String) : CanonGlobal :=
  { id := "h", household := { id := "h" }, transfers := [{ kind := .gift, value := 1150000, relation := .unrelated, prior := [(0, 1)] }],
    raw := Json.mkObj [("date", Json.str d)] }
-- gift 1 150 000 to an unrelated donee: (1 150 000 - 100 000) x 20 % in February, (1 150 000 - 150 000) x 20 % from March
#guard (donationsTax26.run [] (donT "2026-02-01") []).map (·.due) == [210000]
#guard (donationsTax26.run [] (donT "2026-03-01") []).map (·.due) == [200000]
-- undated 2026 line: 1 July 2026
#guard (donationsTax26.run [] { donT "2026-03-01" with raw := Json.mkObj [], year := 2026 } []).map (·.due) == [200000]

end ZaGlobal.Y2026
