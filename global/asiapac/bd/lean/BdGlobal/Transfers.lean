import BdGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Bangladesh: net wealth surcharge (4200) not modelled; no estate tax

Finance Ordinance 2025: surcharge on income tax for net wealth above Tk 4 crore (10-35 %): depends on the income tax and the declared net wealth (C). Gift Tax Act 1990: status in 2025 not confirmed (C). No estate duty. No social security contributions (registry).
-/

namespace BdGlobal.Transfers
open TaxKernel TaxKernel.Global

def families : List Family := []

def absent : List Absent :=
  [{ oecd := .sscEmployer, why := "No social security contributions in Bangladesh (registry: not levied); grade B" }]

def notes : List String := []

/-- Gift records describe recipients, while GiftTaxAct1990 s3 addresses
"কোন ব্যক্তি কর্তৃক কোন আর্থিক বৎসরে কৃত সকল দানের উপর".
The official historical copy's ss3-5 require donor-year, exemption and valuation
facts; the current2025/2026 schedule is not established. Disclose this gap,
without inferring a recipient liability or a zero tax rate.
IRD official copy/version/hash and limits: owners/BD/GIFT_READING.md. -/
def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  -- Compact company inputs retain transfer records in raw, but not in g.transfers.
  let ts := if g.entity == .company && g.transfers.isEmpty then
      (TaxKernel.K.«transfers».arr g.raw).toList.map parseTransfer else g.transfers
  if ts.any (fun t => t.kind == .gift && (t.value != 0 || t.assessed > 0)) then
    ["gift tax is not assessed: transfer records describe recipients; donor-year aggregation, current exemptions, valuation and the applicable Gift Tax Act schedule are not established; no gift-tax liability is included"]
  else []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard absent.length == 1

end BdGlobal.Transfers
