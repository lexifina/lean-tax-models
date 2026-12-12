import BdGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! ITA2023 s137 concerns collection from stock-exchange members at payment.
Original Bengali: "স্টক এক্সচেঞ্জের সদস্যদের নিকট হইতে কর সংগ্রহ";
"সিকিউরিটিজ লেনদেনের মূল্য পরিশোধকালে". A seller's disposal does not
establish those facts. Member collection and its annual tax treatment remain
uncomputed; this is not a capital-income exemption. Both year keys.
Official sources, amendment chain, hashes and conditions:
owners/BD/EXCHANGE_COLLECTION.md. -/

namespace BdGlobal.Capital
open TaxKernel TaxKernel.Global

def sttF : Family :=
  { name := "4400 tax on stock-exchange transactions (ITA 2023 s. 137)",
    covers := [], run := fun _ _ _ => [] }

def families : List Family := [sttF]
def absent : List Absent := []
def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  let relevant := fun (d : Disposal) => d.kind == .listedShares && d.proceeds != 0
  if g.disposals.any relevant ||
      ((TaxKernel.K.«disposals».arr g.raw).toList.map parseDisposal).any relevant then
    ["ITA2023 s137 collection from stock-exchange members is not computed: a listed-share disposal does not establish the member, qualifying transaction value or payment event; no separate seller transaction tax is inferred"]
  else []

end BdGlobal.Capital
