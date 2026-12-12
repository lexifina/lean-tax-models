import LyGlobal.Corporate
import LyGlobal.Social
import LyGlobal.Transfers

/-! # Libya 2026: company income tax; Law 44/1970 current status unresolved

Income Tax Law 7/2010 art. 70 prints the historical 20 % basic company rate in the official 2016 Tax Authority
compilation. Official Parliament Gazette Law 1/2025 amends art. 25 only. Law 44/1970 arts. 1–2 separately
name an additional profits charge, but the primary text and annual-profit treatment of its reported 2025
cancellation have not been read. The 2025 proration is not carried into 2026; no Law 44 amount is computed. -/

namespace LyGlobal.Y2026
open TaxKernel TaxKernel.Global R5Common LyGlobal

def citStatute26 : String :=
  "Income Tax Law 7/2010 arts. 63, 66, 70 (historical 20 % basic rate); official Parliament Gazette Law 1/2025 amends art. 25 only; 2026 continuation not fully consolidated"

def corporate26 : Family :=
  { corporate with
    run := fun _ g _ =>
      if g.entity != .company || LyGlobal.corporateLossAgeUnstated g then [] else
      [it.citCharge g.company citStatute26] }

def corporateUnsupported26 (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  ["income tax: exempt income and branch expense limits (art. 66: head-office charges ≤ 5 % of administrative expenses) taken as given",
   "Law 44/1970 arts. 1–2 company-profit charge not computed: primary cancellation instrument, annual-profit treatment and 2026 status unread"]
  ++ (if LyGlobal.corporateLossAgeUnstated g then
        ["lossesForward: loss-year eligibility not stated; Law 7/2010 arts. 42, 71 historical five-year limit; company income tax not computed; 2026 status unread"]
      else if g.company.lossesForward > 0 then
        ["lossesForward: input asserts all losses within five prior tax years (Law 7/2010 arts. 42, 71 in official 2016 text); 2026 status unread"]
      else [])

/-- The 2026 notes of the households: the 2025 social-security note (f35 2026-11-26: 2200 is applied on the 2026 key,
see LyGlobal/Social.lean). -/
def householdUnsupported26 (g : CanonGlobal) : List String := LyGlobal.socialUnsupported g

/-- Preserve the 2026 unknown 4400 classification when no 2025 item-21 charge
can be emitted because a paid purchase has no positive stated value. -/
def missingValueUnknown26 (g : CanonGlobal) : List String :=
  if g.purchases.any (fun p => p.kind.isRealEstate && p.price <= 0) &&
      (LyGlobal.transfers.run [] g []).isEmpty then
    ["4400 ضريبة الدمغة على التصرفات العقارية: 2026 not modelled (grade C)"]
  else []

def unsupported26 (g : CanonGlobal) : List String :=
  corporateUnsupported26 g ++ householdUnsupported26 g ++
    LyGlobal.transfersUnsupported g ++ missingValueUnknown26 g

def gC : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { profit := 1000000 } }
def gH : CanonGlobal := { id := "h", household := { id := "h", adults := [{ wages := 24000 }] } }
-- Profit 1 000 000: only the basic company income tax is computed on either dated key.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((corporate26.run [] gC []).map (·.due)) == [200000]
#guard ((corporate.run [] gC []).map (·.due)) == [200000]
#guard corporate26.name == corporate.name
#guard (corporate26.run [] gH []).isEmpty
#guard unsupported26 gH == LyGlobal.socialUnsupported gH

end LyGlobal.Y2026
