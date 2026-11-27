import R4Common

/-! # CF 2025: Transfers (P3-P7; generated from specs/pkgs/cf.json and owners/CF/generators/transfers_scope_config.json)

No family modelled: the notes list what is not modelled and why. -/

namespace CfGlobal
open TaxKernel TaxKernel.Global


def transfersNotes (g : CanonGlobal) : List String :=
  if g.transfers.isEmpty then [] else
    ["4300 inheritance or gift transfer: not computed; estate allocation, exemptions and applicable tariff require facts and current law (CGI registration arts. 304-309)"]

end CfGlobal
