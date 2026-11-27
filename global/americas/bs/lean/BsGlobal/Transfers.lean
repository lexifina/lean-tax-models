import BsGlobal.Pit
import TaxKernel.Global2.Vehicle

/-!
# BS 2025/2026: Transfers family — amounts not computed

* Dated real-property VAT and Real Property Tax provisions are held in the BS owner evidence notes. Complete year-specific charging conditions and required transaction facts are not represented here. Stamp-duty charging text remains unread.
* The held Road Traffic Act ch. 220 ss. 31(3), 32(4) requires a fee for a motor-vehicle licence and fitness certificate, but its 2006 schedule conflicts with an undated department weight table. The operative 2025/2026 fee and geographic application remain unread.
-/

namespace BsGlobal.Transfers
open TaxKernel TaxKernel.Global AmerCommon BsGlobal

def families : List Family := []

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (true) "Real-property VAT, stamp duties and recurrent property tax: full year-specific basis or required transaction facts not represented; amounts not computed"
  ++ when (!g.vehicles.isEmpty) "Vehicle registration, licensing and inspection fees: applicable year-specific schedule, category and place not established; amounts not computed"


end BsGlobal.Transfers
