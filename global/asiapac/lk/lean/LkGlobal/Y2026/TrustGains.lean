import LkGlobal.ChargeIds
import LkGlobal.Y2026.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Sri Lanka 2026: investment-asset gains of a trust (IRA First Schedule para 3 (2) (a), Act No. 11 of 2026 s. 36 (3))

Model fix by (30 Nov 2026) for the tax-code search's LK row. Source: Inland Revenue (Amendment) Act, No. 11 of
2026 (held copy `exchange/law/LK/lk_ira_amendment11_2026_adj16.pdf`, read with pdftotext 30 Nov 2026), s. 36 (3):
in item (a) of sub-paragraph (2) of paragraph 3 of the First Schedule "at the rate of 10%" becomes "(i) 10%, prior to
the date on which the provisions referred to in subsection (2) of section 1 come into operation; and (ii) 30%, with
effect from" that date (3 June 2026, as `Y2026/Pit.lean` reads s. 1 (2)); s. 36 (1) gives individuals 15 % (para 1).
Para 3 (3), on a trust's gains "not otherwise covered", keeps 10 % (the search's fault): the disposals the model reads
(real estate, land, unlisted shares) are investment assets, so para 3 (2) (a) applies to them.

Input: `"taxpayer": "trust"` (top level or in the household object) on a line with `disposals`. Only the gains
family changes; the trust's other income is still computed on the individual scale (noted).
-/

namespace LkGlobal.Y2026.TrustGains
open TaxKernel TaxKernel.Global

def isTrust (g : CanonGlobal) : Bool :=
  TaxKernel.K.«taxpayer».str g.raw == "trust" || TaxKernel.K.«taxpayer».str g.household.raw == "trust"

def trustRateOn (date : String) : Int := if date < "2026-06-03" then 1000 else 3000

def trustCharges (g : CanonGlobal) : List Charge :=
  (g.disposals.zipIdx.filter fun (d, _) => [.realEstate, .land, .unlistedShares].contains d.kind).map fun (d, k) =>
    let item := (TaxKernel.K.«disposals».arr g.raw).getD k Lean.Json.null
    let date := TaxKernel.K.«date».str item
    let r := trustRateOn (if date == "" then eventDate g else date)
    charge .pit (if r == 3000 then "Capital gains tax, trust (30 %)" else "Capital gains tax, trust (10 %)") d.gain pos
      (fun b => divR .down (r * b) BP) (event := s!"disposal {k + 1}") (onDisposal := true) (level := .central) (chargeId := some LkGlobal.ChargeIds.CapitalGainsTax)
      (statute := if r == 3000 then "IRA 2017 s. 37, Third Schedule; First Schedule para 3 (2) (a) as amended by IRA (Amendment) Act No. 11 of 2026 s. 36 (3) (30 % from 2026-06-03)"
        else "IRA 2017 s. 37, Third Schedule; First Schedule para 3 (2) (a) (10 % before 2026-06-03)")

/-- `Y2026.Pit.gains26` for individuals; the trust rate for a trust's line. -/
def family : Family :=
  { LkGlobal.Y2026.Pit.gains26 with
    run := fun args g prev =>
      if g.entity == .company || !isTrust g then LkGlobal.Y2026.Pit.gains26.run args g prev
      else trustCharges g }

def families : List Family := [family]

def unsupported (g : CanonGlobal) : List String :=
  if g.entity != .company && isTrust g then
    ["1100 trust: investment-asset gains at First Schedule para 3 (2) (a) (10 % / 30 % from 3 June 2026); para 3 (3) still names 10 % for gains not otherwise covered; the trust's other income is computed on the individual scale (para 3 (1) not modelled)"]
  else []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard trustRateOn "2026-06-02" == 1000 && trustRateOn "2026-06-03" == 3000

end LkGlobal.Y2026.TrustGains
