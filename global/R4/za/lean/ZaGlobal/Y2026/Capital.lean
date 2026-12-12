import ZaGlobal.Stack
import ZaGlobal.Transfers
import ZaGlobal.Y2026.Pit
import TaxKernel.Global2.MultiYear

/-! # South Africa 2026: capital gains tax stacked on the 2026 income tax (1100) and donations tax (4300)

Key 2026 = year of assessment 2027 (1 March 2026 - 28 February 2027), as the 2026 PIT (`Y2026.Pit.k26`).
* CGT: Act 13 of 2016 ss. 11–12 retain the R40 000 annual exclusion and 40 % inclusion. The separate primary-residence
  parameter still follows the SARS CGT page of 26/02/2026. The family is rebuilt on the 2026 PIT with `withStack`.
  Death-year and small-business exclusions are not modelled (as in 2025).
* Donations tax: retain the s. 56 (2) (b) annual exemption. Parliament showed Bill B34-2026 at Introduction on
  27 November 2026. A source note identifies computations that may be affected if clause 9 is enacted. -/

namespace ZaGlobal.Y2026
open Lean TaxKernel TaxKernel.Global

def zaCgt26 : StackRule :=
  { zaCgt with
    statute := "Income Tax Act 58 of 1962 s. 26A; Eighth Schedule paras. 5(1), 10(a) as amended by Act 13 of 2016 ss. 11–12 (R40 000 annual exclusion and 40 % inclusion for a natural person); primary residence parameter: SARS 'CGT' page 26/02/2026 (R3 000 000); rates: Y2026/Pit.lean",
    gainRule := { mainHomeExempt := true, mainHomeCap := 3000000 } }

def stackBase26 : GlobalModel := GlobalModel.ofCountry Pit.k26
def stackProbe26 : GlobalModel := stackBase26.withStack [zaCgt26]
def stacked26 : List Family :=
  stackProbe26.families.filter (·.name == "1100 income stacked on the 1.x income tax")
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard stacked26.length == 1

def stackDue26 (g : CanonGlobal) : List Int :=
  ((stackProbe26.computeGlobal [] g).charges.filter (·.tax == zaCgt26.name)).map (·.due)

-- Act 13 of 2016 ss. 11–12 and Act 3 of 2026 Sch. I para. 1: 80 000 included; 36 % to 673 000 and 39 % above.
-- CALC-ZA-1: 2027 table (36 % to 695 800): wages 600 000 + 80 000 included = 28 800 (2026-year table: 29 010)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard stackDue26 zs1 == [28800] ∧ stackDue zs1 == [29010]
#guard stackDue26 zs2 == [0]
-- zs3: home gain 2 500 000 is below the R3 000 000 exclusion in 2026 (2025: 69 570)
#guard stackDue26 zs3 == [0] ∧ stackDue zs3 == [69570]
def zs4 : CanonGlobal := stackLine
  "{\"id\":\"z\",\"schema\":\"global/2.0\",\"household\":{\"id\":\"z\",\"adults\":[{\"age\":40,\"wages\":600000}]},\"disposals\":[{\"kind\":\"home\",\"proceeds\":5000000,\"cost\":1500000,\"mainHome\":true}]}"
-- Act 13 of 2016 ss. 11–12 and Act 3 of 2026 Sch. I para. 1: 36 % of 73 000 plus 39 % of 111 000.
-- CALC-ZA-1: 2027 table: 36 % of 95 800 plus 39 % of 88 200 = 68 886 (2026-year table: 69 570)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard stackDue26 zs4 == [68886]
-- the 2026 PIT line is untouched by the stack
#guard (stackProbe26.computeGlobal [] zs1).pit == (stackBase26.computeGlobal [] zs1).pit

/-- The date is the proposed commencement in B34-2026 clause 9(2), not an enacted force date. -/
def donationsSourceNotes26 (g : CanonGlobal) : List String :=
  if (g.year == 2026 && !(eventDate g < "2026-03-01") &&
      g.transfers.any (fun t => t.kind == .gift &&
        !([Relation.spouse, .charity].contains t.relation))) then
    ["ZA 2026 donations: the model retains the R100 000 exemption in Income Tax Act s. 56 (2) (b). Bill B34-2026 clause 9 proposes a change from 1 March 2026; Parliament showed Introduction on 2026-11-27."]
  else []

def donT (d : String) : CanonGlobal :=
  { id := "h", household := { id := "h" }, transfers := [{ kind := .gift, value := 1150000, relation := .unrelated, prior := [(0, 1)] }],
    raw := Json.mkObj [("date", Json.str d)] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (ZaGlobal.donationsTax.run [] (donT "2026-02-01") []).map (·.due) == [210000]
#guard (ZaGlobal.donationsTax.run [] (donT "2026-03-01") []).map (·.due) == [210000]
#guard (ZaGlobal.donationsTax.run [] { donT "2026-03-01" with raw := Json.mkObj [], year := 2026 } []).map (·.due) == [210000]

end ZaGlobal.Y2026
