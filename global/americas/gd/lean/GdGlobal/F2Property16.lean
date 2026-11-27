import TaxKernel.Global2

/-!
# GD 16: Property transfer tax (4400), generated (2026-11-23)

Kind `table_by_class`, input `property`. Spec: owngd/gd_property_transfer_spec.json; official Cap. 257C, Act 23/2015, Act 9/2016 and S.R.O. 27/2016.
2025: Official Property Transfer Tax Act Cap. 257C ss. 2, 4-6 as amended by Act 23/2015 effective 14 August 2015: tax depends on citizenship, property type, transfer kind, market value, connected-transfer aggregation, exemptions and reliefs. Act 9/2016 investment-waiver amendments commenced 1 May 2016 by S.R.O. 27/2016. Exact case facts are not in the property-transfer input; no rate is assigned from buyer residence or price alone.
2026: Official Property Transfer Tax Act Cap. 257C ss. 2, 4-6 as amended by Act 23/2015 effective 14 August 2015: tax depends on citizenship, property type, transfer kind, market value, connected-transfer aggregation, exemptions and reliefs. Act 9/2016 investment-waiver amendments commenced 1 May 2016 by S.R.O. 27/2016. Exact case facts are not in the property-transfer input; no rate is assigned from buyer residence or price alone.
Parameters:
* seller tax on land or other property: None (2025) -> None (2026); Cap. 257C ss. 2, 5(1)(a)-(c), 5(2)-(3), 5A, 6
* purchaser tax on property: None (2025) -> None (2026); Cap. 257C ss. 2, 5(1)(d), 5(2)-(3), 5A, 6
Held official Cap. 257C, URL https://laws.gov.gd/index.php/chapters/p-224-269a/1391-cap257c-property-transfer-tax-act/download, SHA-256 5e62a6aba13b7492a625d642259c5196f16af6787549f8e5c780028f52060402; its PDF was modified 2021-05-20 but lists amendments only through Act 15/2010. Section 5(1)(a) says land vendor citizen pays “five per cent of the market value”; (b) land vendor not a citizen “fifteen per cent of the market value”; (c) noncitizen vendor of other property “ten per cent”; (d) noncitizen purchaser “ten per cent”. Section 5(2) uses gift value “exceeding one hundred and fifty thousand dollars”; 5(3) nongift land value “exceeding twenty thousand dollars”. Act 23/2015, effective 14 August 2015, URL https://laws.gov.gd/index.php/acts/814-act-no-23-of-2015-property-transfer-tax-amendment/download, SHA-256 0ceae99f5a87861d2d846e6a8f5992af98904cc6c1ae1153fc2ab18579033ff1, adds s5(5) aggregation for connected property transfers; s5(6) reduced purchaser rate “five percent” for qualifying investment; and replaces s5A: first tourism-complex villa/apartment transfer “one per cent” vendor and “five percent” noncitizen purchaser, subsequent transfer “two and one-half percent” for each applicable side, with complex conditions and protection for older approved developments. Act 9/2016, URL https://laws.gov.gd/index.php/acts/843-act-no-9-of-2016-property-transfer-tax-amendment-act/download, SHA-256 a3ea42326bd2acffa7b3d26d3ad09db49d916e2635c22e8fa3b7e4c7a31f6c7c, replaces s5(6)-(7) with possible investment waivers of fifty, seventy-five or one hundred per cent; it commenced 1 May 2016 by S.R.O. 27/2016, URL https://laws.gov.gd/index.php/s-r-o/253-sr-o-27-of-2016-property-transfer-tax-amendment-act-commencement-order/download, SHA-256 d23e0513028f89fecdac0baae2da081b79858053c792d5cb6485a9f777fbddde. The official 2017-2026 Acts title lists screened showed no later Property Transfer Tax titled Act. These figures are source facts potentially operative in 2025 and 2026, not figures entered in this model. The transfer input gives price and buyerType, not citizenship, land/share kind, market value, gift/ordinary transfer kind, connectedness, tourism-complex or investment facts, or exemptions. Seller and buyer charges therefore remain uncomputed.
An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below exercise this specification; they are not independent legal expectations.
-/

namespace GdGlobal.F2Property16
open TaxKernel TaxKernel.Global

def name : String := "4400 Property transfer tax (F2)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def levies25 : List PropertyLevy :=
  []
def levies26 : List PropertyLevy :=
  []
def transfers25 : List TransferLevy :=
  [{ tax := "Property transfer tax (transferor)", side := .seller, unpriced := some "Cap. 257C ss. 2, 5 and 6 require vendor citizenship, land/share class, market value, gift/ordinary transfer status, connected transfers, exemptions and any approved-tourism or investment relief; these facts are unavailable on this transfer", statute := "Property Transfer Tax Act Cap. 257C ss. 2, 4-6 as amended by Act 23/2015; Act 9/2016 s. 2 (in force 1 May 2016 by S.R.O. 27/2016)" },
   { tax := "Property transfer tax (transferee)", unpriced := some "Cap. 257C ss. 2, 5 and 6 require purchaser citizenship, property class, market value, transfer kind, connected transfers, exemptions and applicable relief; buyer residence alone does not identify the taxable class", statute := "Property Transfer Tax Act Cap. 257C ss. 2, 4-6 as amended by Act 23/2015; Act 9/2016 s. 2 (in force 1 May 2016 by S.R.O. 27/2016)" }]
def transfers26 : List TransferLevy :=
  [{ tax := "Property transfer tax (transferor)", side := .seller, unpriced := some "Cap. 257C ss. 2, 5 and 6 require vendor citizenship, land/share class, market value, gift/ordinary transfer status, connected transfers, exemptions and any approved-tourism or investment relief; these facts are unavailable on this transfer", statute := "Property Transfer Tax Act Cap. 257C ss. 2, 4-6 as amended by Act 23/2015; Act 9/2016 s. 2 (in force 1 May 2016 by S.R.O. 27/2016)" },
   { tax := "Property transfer tax (transferee)", unpriced := some "Cap. 257C ss. 2, 5 and 6 require purchaser citizenship, property class, market value, transfer kind, connected transfers, exemptions and applicable relief; buyer residence alone does not identify the taxable class", statute := "Property Transfer Tax Act Cap. 257C ss. 2, 4-6 as amended by Act 23/2015; Act 9/2016 s. 2 (in force 1 May 2016 by S.R.O. 27/2016)" }]

def family25 : Family := propertyLevyFamily name levies25 transfers25
def family26 : Family := propertyLevyFamily name levies26 transfers26
def notes25 (g : CanonGlobal) : List String := propertyLevyNotes levies25 transfers25 g
def notes26 (g : CanonGlobal) : List String := propertyLevyNotes levies26 transfers26 g

#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"transfers\":[{\"price\":1000000,\"date\":\"2025-06-01\",\"role\":\"seller\"}]}}") == []
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"transfers\":[{\"price\":1000000,\"date\":\"2025-06-01\"}]}}") == []
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"transfers\":[{\"price\":1000000,\"date\":\"2026-06-01\",\"role\":\"seller\"}]}}") == []
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"transfers\":[{\"price\":1000000,\"date\":\"2026-06-01\"}]}}") == []
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1

end GdGlobal.F2Property16
