import TaxKernel.Global2

/-!
# MH 0: Immovable property income tax on land leases (Net Profit Tax Act 2025 s. 7) (1100), generated (2026-11-23)

Kind `flat_on_base`, input `property`. Net Profit Tax Act 2025 s. 7.
2025: Net Profit Tax Act 2025 s. 49 (2): applies to tax years commencing on or after 1.10.2026: no tax on land-lease income in 2025; individuals' private interest, dividends and gains are not taxed (NPT Act ss. 10, 11 (1) (a)), unchanged
2026: Complete list screen: Nitijela Public Laws by year, P.L. 2024-1..18, 2025-19..55, 2026-56..81 (contiguous; last P.L. 2026-81 Appropriations FY2027). Tax Acts in it: P.L. 2024-14 and 2025-34 (wage tax), 2025-31 (Import Duties s. 227), 2025-38 Net Profit Tax, 2025-39 (sports import-duty exemption), 2025-46 Excise Tax, 2025-47 Consumption Tax, 2025-48 Tax Administration, 2026-68 Income Tax (Amendment), 2026-69 Betelnut (import duty); no Act on social security, property, wealth, inheritance or transfer taxes. Net Profit Tax Act 2025 (P.L. 2025-38, OCR of the official scan) s. 49 (2): "This Chapter shall apply to tax years commencing on or after October 1, 2026"; tax year = 12 months ending 30 September (s. 2 mmm); s. 48 repeals ITA 1989 Parts III (gross revenue), IV, VI (non-resident), VII (incentives) from that date. Net profit tax reaches only business income: gross revenue (s. 10) = receipts of a business, investment receipts of a business and gains on business assets; distributions are exempt (s. 11 (1) (a)). So private interest, dividends and gains of individuals stay untaxed in 2026. New: s. 7 immovable property income tax, 3 % of gross income from leases of immovable property (land, exclusive of buildings), a final tax withheld under s. 42, for tax years from 1.10.2026.
Parameters:
* immovable property income tax on land-lease income: None (2025) -> 3 (2026, from 2026-01-01); Net Profit Tax Act 2025 s. 7 (48 MIRC Ch. 7 s. 707)

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace MhGlobal.G2Property0
open TaxKernel TaxKernel.Global

def name : String := "1100 Immovable property income tax on land leases (Net Profit Tax Act 2025 s. 7) (G2)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def levies25 : List PropertyLevy :=
  []
def levies26 : List PropertyLevy :=
  [{ tax := "Immovable property income tax on land leases (Net Profit Tax Act 2025 s. 7)", oecd := .pit, base := .rentalValue, conds := [.use [.vacant]], rate := { bands := [{ rateNum := 3 }], rateDen := 100 }, statute := "Net Profit Tax Act 2025 (P.L. 2025-38, 48 MIRC Ch. 7) s. 7: 3 % of the gross income from leases of immovable property (land, exclusive of buildings), final, withheld (s. 42); tax years commencing on or after 1.10.2026 (s. 49 (2))" }]
def transfers25 : List TransferLevy :=
  []
def transfers26 : List TransferLevy :=
  []

def family25 : Family := { name := name, covers := [], run := fun _ _ _ => [] }
def notes25 (_ : CanonGlobal) : List String := []
def familyStart26 : Family := propertyLevyFamily name levies26 transfers26
def family26 : Family := { familyStart26 with run := fun a g p => if decide (eventDate g < "2026-10-01") then [] else familyStart26.run a g p }
def notes26 (g : CanonGlobal) : List String := if decide (eventDate g < "2026-10-01") then [] else propertyLevyNotes levies26 transfers26 g

#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length == 0
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-10-01\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"rentalValue\":1000000,\"use\":\"vacant\"}}") == [30000]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-01-15\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"rentalValue\":1000000,\"use\":\"vacant\"}}") == []
#guard (notes26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-01-15\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"rentalValue\":1000000,\"use\":\"vacant\"}}")) == []
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-10-01\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-10-01\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1

end MhGlobal.G2Property0
