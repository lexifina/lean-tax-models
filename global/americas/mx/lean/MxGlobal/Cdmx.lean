import MxGlobal.Place
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/- Mexico City 2025 stated cadastral property and full-interest acquisition.
Codigo Fiscal arts38,112-117,126-127,130I/III,131,133; fixed quota plus
factor on excess over exact cent-denominated lower bounds. Art113 factors
are fractions; art130 factors are percentages. Art38 payment totals round
half up to MXN. Predial is bimonthly; six stated unchanged assessments,
January8% or February5% advance-payment reduction under131. Confirmed
130III conservation80%, limited-use30%, restoration100% qualifications,
including required certificates and advertising restrictions, are supplied.
Confirmed133 public/diplomatic/international property exemptions require
the current authority declaration; they do not exempt water/service fees.
ISAI base is highest price/cadastral/appraisal under116; only full interest
and ordinary stated acquisition supported. Confirmed114 declaration or115I
succession qualification (all three conditions: <=27185dailyUMA, deedwithin
fiveyears, spouse/concubine/firstdegreeascendant/descendant) gives zero.
Current legal qualification, valuation, annualchanges, other benefits,
partial interests/usufructs and service charges are outside this interface.
Tables: official Congress2024-12-23 committee finaldecree printed153-154,
visually checked against Finance machine-readable2025proposal; SCJN
official2024-12-27 summary confirms113/130 amendment effective2025-01-01.
Direct final2025Gazette table/date chain remains a source-review limit.
https://www.congresocdmx.gob.mx/archivo-396b9a097cb7bbde75639fc715a16b827d8e443.pdf
Item17 publicattachment: https://drive.google.com/file/d/1WM8dR11Mak9IA58ZgcMfzmTM3mx64DR4/view
https://www.finanzas.cdmx.gob.mx/servicios/proyecto-paquete-economico
Unchanged provisions read in official held Codigo Fiscal; amendment scope
agrees with officialSCJNsummary. No national local-rate default is selected.
-/
namespace MxGlobal.Cdmx
open Lean TaxKernel TaxKernel.Global
structure Band where
  lower : Int := 0
  quota : Int := 0
  factor : Int := 0
def isaiBands : List Band := [{ lower := 12, quota := 31497, factor := 1392 },
    { lower := 12398882, quota := 204090, factor := 2967 },
    { lower := 19838204, quota := 424816, factor := 3876 },
    { lower := 29757277, quota := 809280, factor := 4522 },
    { lower := 59514568, quota := 2154906, factor := 5023 },
    { lower := 148786416, quota := 6639032, factor := 5487 },
    { lower := 297572835, quota := 14802944, factor := 5952 },
    { lower := 573247612, quota := 31211108, factor := 6183 },
    { lower := 1492832393, quota := 88069036, factor := 6251 },
    { lower := 2752993864, quota := 166841730, factor := 6300 },
    { lower := 5505987722, quota := 340280344, factor := 8679 }]
def predialBands : List Band := [{ lower := 12, quota := 22231, factor := 2002 },
    { lower := 22624871, quota := 26761, factor := 3743 },
    { lower := 45249675, quota := 35230, factor := 11692 },
    { lower := 90499517, quota := 88137, factor := 14075 },
    { lower := 135749188, quota := 151827, factor := 14169 },
    { lower := 180999034, quota := 215943, factor := 16169 },
    { lower := 226248704, quota := 289108, factor := 16410 },
    { lower := 271498375, quota := 363364, factor := 17616 },
    { lower := 316748222, quota := 443077, factor := 18106 },
    { lower := 361997892, quota := 525007, factor := 18318 },
    { lower := 407247739, quota := 607897, factor := 18566 },
    { lower := 452497408, quota := 691909, factor := 18757 },
    { lower := 497747080, quota := 776785, factor := 19499 },
    { lower := 543040019, quota := 865103, factor := 25343 },
    { lower := 1629119875, quota := 3617556, factor := 25158 },
    { lower := 3428864606, quota := 8145355, factor := 29746 }]
/-- 2026: Código Fiscal de la Ciudad de México, texto vigente of the Consejería Jurídica (última reforma G.O. CDMX
8.10.2026), art. 113 and art. 130 fracción I «Cuotas reformadas G.O. CDMX 19/12/25» (the decree's artículo primero
transitorio: in force 1 January 2026). Same band limits as 2025 for art. 113; quotas and factors as printed. Art. 131
(8 % in January, 5 % in February) and art. 130 III unchanged. -/
def isaiBands26 : List Band := [{ lower := 12, quota := 32729, factor := 1446 },
    { lower := 12398882, quota := 212018, factor := 3083 },
    { lower := 19838204, quota := 441373, factor := 4028 },
    { lower := 29757277, quota := 840914, factor := 4699 },
    { lower := 59514568, quota := 2239210, factor := 5219 },
    { lower := 148786416, quota := 6898309, factor := 5702 },
    { lower := 297572835, quota := 15382112, factor := 6185 },
    { lower := 573247612, quota := 32432598, factor := 6425 },
    { lower := 1492832393, quota := 91515921, factor := 6495 },
    { lower := 2752993864, quota := 173363409, factor := 6546 },
    { lower := 5505987722, quota := 353574388, factor := 9018 }]
def predialBands26 : List Band := [{ lower := 12, quota := 23100, factor := 2080 },
    { lower := 23509503, quota := 27991, factor := 3889 },
    { lower := 47018937, quota := 37135, factor := 12149 },
    { lower := 94038048, quota := 94260, factor := 14625 },
    { lower := 141056981, quota := 163026, factor := 14723 },
    { lower := 188076096, quota := 232253, factor := 16801 },
    { lower := 235095028, quota := 311251, factor := 17052 },
    { lower := 282113961, quota := 391429, factor := 18305 },
    { lower := 329133077, quota := 477498, factor := 18814 },
    { lower := 376152010, quota := 565960, factor := 19034 },
    { lower := 423171126, quota := 655457, factor := 19292 },
    { lower := 470190057, quota := 746167, factor := 19490 },
    { lower := 517208991, quota := 837808, factor := 20261 },
    { lower := 564272884, quota := 933165, factor := 26334 },
    { lower := 1692818462, quota := 3905078, factor := 26142 },
    { lower := 3562933212, quota := 8793933, factor := 30909 }]
def numer (rows : List Band) (denom value : Int) (small : Bool := false) : Int :=
  let cents := pos value * 100
  let first := rows.headD {}
  let band := (rows.reverse.find? fun b => b.lower <= cents).getD first
  let quota := if small && cents < first.quota then 0 else band.quota
  quota * denom + pos (cents-band.lower) * band.factor
def predialEnabled (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) && g.entity == .household && g.assets.length == 1 &&
    g.purchases.isEmpty && g.transfers.isEmpty &&
    g.assets.all (fun a => MxGlobal.MxPlace.ofText a.region == MxGlobal.MxPlace.cdmx && a.kind.isRealEstate && 0 <= a.assessed) &&
    TaxKernel.K.«mxCdmxPredialCompleteFacts».bool g.raw &&
    boolField g.raw (if g.year == 2026 then "mxCdmxPredialConstantAssessment2026" else "mxCdmxPredialConstantAssessment2025") &&
    TaxKernel.K.«mxCdmxPredialNoOtherBenefits».bool g.raw &&
    TaxKernel.K.«mxCdmxPredialNoDisqualifyingAdvertising».bool g.raw &&
    (["bimonthly","january","february"].contains (TaxKernel.K.«mxCdmxPredialPaymentMode».str g.raw)) &&
    (let red := TaxKernel.K.«mxCdmxPredialReduction».str g.raw
     red == "standard" ||
       (["conservation","limited_use","restoration"].contains red &&
         TaxKernel.K.«mxCdmxPredialReductionQualified».bool g.raw))
def predialAmount (bands : List Band) (raw : Json) (value : Int) : Int :=
  if TaxKernel.K.«mxCdmxPredialExemption133Confirmed».bool raw then 0 else
  let n := numer bands 10000000 value true
  let red := match TaxKernel.K.«mxCdmxPredialReduction».str raw with
    | "conservation" => 80 | "limited_use" => 30 | "restoration" => 100 | _ => 0
  let mode := TaxKernel.K.«mxCdmxPredialPaymentMode».str raw
  if mode == "bimonthly" then 6 * divR .halfUp (n*(100-red)) 100000000000
  else divR .halfUp (n*6*(100-red)*(if mode == "january" then 92 else 95)) 10000000000000
def predialFamily : Family :=
  { name := "4100 Mexico City stated cadastral property", covers := [.propertyRecurrent],
    run := fun _ g _ => if predialEnabled g then
      g.assets.map (fun a => charge .propertyRecurrent "Predial (Mexico City)" a.assessed id
        (predialAmount (if g.year == 2026 then predialBands26 else predialBands) g.raw) (level := .local)
        (statute := if g.year == 2026 then "Código Fiscal de la Ciudad de México arts. 38, 126, 127, 130 I (cuotas G.O. 19.12.2025), 130 III, 131, 133; six stated 2026 periods"
          else "Codigo Fiscal38/126/127/130I/III/131/133; statedsix2025periods; exactcentbounds/paymentrounding"))
      else [] }
def isaiEnabled (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) && g.entity == .household && g.purchases.length == 1 &&
    g.assets.isEmpty && g.transfers.isEmpty &&
    g.purchases.all (fun p => MxGlobal.MxPlace.ofText p.region == MxGlobal.MxPlace.cdmx && p.kind.isRealEstate && 0 < p.price) &&
    TaxKernel.K.«mxCdmxIsaiCompleteFacts».bool g.raw && TaxKernel.K.«mxCdmxIsaiFullInterest».bool g.raw &&
    TaxKernel.K.«mxCdmxIsaiNoOtherBenefits».bool g.raw && 0 <= TaxKernel.K.«mxCdmxIsaiAppraisal».int g.raw (-1)
def isaiFamily : Family :=
  { name := "4400 Mexico City stated acquisition", covers := [.transactions],
    run := fun _ g _ => if isaiEnabled g then
      g.purchases.map (fun p =>
        let value := max (max p.price p.assessed) (TaxKernel.K.«mxCdmxIsaiAppraisal».int g.raw)
        charge .transactions "ISAI (Mexico City)" value id
          (fun b => if TaxKernel.K.«mxCdmxIsaiExemption114Confirmed».bool g.raw ||
            TaxKernel.K.«mxCdmxIsaiSuccession115Confirmed».bool g.raw then 0
            else divR .halfUp (numer (if g.year == 2026 then isaiBands26 else isaiBands) 100000 b) 10000000)
          (event := "purchase 1") (level := .local)
          (statute := "Codigo Fiscal38/112/113/114/115I/116/117; fullinterest; suppliedexemptionconfirmation"))
      else [] }
def select (dm : DatedModel) (lawDate : Option String) (line : String) : DatedModel :=
  match Json.parse line >>= parseGlobal with
  | .error _ => dm
  | .ok g =>
    let w := lineWhen lawDate g
    if w.year == 2025 && w.eventYear == 2025 then
      let h := { g with year := 2025 }
      if predialEnabled h then { dm with base := dm.base.withFamily predialFamily }
      else if isaiEnabled h then { dm with base := dm.base.withFamily isaiFamily }
      else dm
    else if w.year == 2026 && w.eventYear == 2026 then
      let h := { g with year := 2026 }
      if predialEnabled h then { dm with years := dm.years.map (fun m => m.withFamily predialFamily) }
      else if isaiEnabled h then { dm with years := dm.years.map (fun m => m.withFamily isaiFamily) }
      else dm
    else dm
end MxGlobal.Cdmx

-- B8 statute tests: begin
/- B8 (wrong-number detection): Código Fiscal de la Ciudad de México, texto vigente (última reforma G.O. CDMX 8.10.2026;
law/codigo_fiscal_cdmx_26.2_consejeria_b8_20261212.txt), "Cuotas reformadas G.O. CDMX 19/12/25", in centavos and factors
x 100,000: art. 113 ISAI tarifa, rangos A-K (límite inferior, cuota fija, factor sobre el excedente): $0.12 / $327.29 /
0.01446 ... $55,059,877.22 / $3,535,743.88 / 0.09018; art. 130 fracción I predial tarifa, rangos A-P: $0.12 / $231.00 /
0.02080 ... $35,629,332.12 / $87,939.33 / 0.30909. -/
-- provenance: statute (Código Fiscal de la Ciudad de México arts. 113 and 130 fr. I, reformed G.O. CDMX 19.12.2025, law/codigo_fiscal_cdmx_26.2_consejeria_b8_20261212.txt)
#guard MxGlobal.Cdmx.isaiBands26.map (fun b => (b.lower, b.quota, b.factor)) ==
  [(12, 32729, 1446), (12398882, 212018, 3083), (19838204, 441373, 4028), (29757277, 840914, 4699), (59514568, 2239210, 5219),
   (148786416, 6898309, 5702), (297572835, 15382112, 6185), (573247612, 32432598, 6425), (1492832393, 91515921, 6495),
   (2752993864, 173363409, 6546), (5505987722, 353574388, 9018)]
#guard MxGlobal.Cdmx.predialBands26.map (fun b => (b.lower, b.quota, b.factor)) ==
  [(12, 23100, 2080), (23509503, 27991, 3889), (47018937, 37135, 12149), (94038048, 94260, 14625), (141056981, 163026, 14723),
   (188076096, 232253, 16801), (235095028, 311251, 17052), (282113961, 391429, 18305), (329133077, 477498, 18814),
   (376152010, 565960, 19034), (423171126, 655457, 19292), (470190057, 746167, 19490), (517208991, 837808, 20261),
   (564272884, 933165, 26334), (1692818462, 3905078, 26142), (3562933212, 8793933, 30909)]
-- B8 statute tests: end

-- B8 statute tests (2): begin
/- B8 (wrong-number detection): Código Fiscal de la Ciudad de México (law/codigo_fiscal_cdmx_26.2_consejeria_b8_20261212.txt)
art. 130 fr. I 2026, rango D: $942.60 + 0.14625 % of the excess over $940,380.48: a cadastral value of $1,000,000 ->
942.60 + 87.19 = 1,029.79 a bimester; art. 38 rounding to the peso (up to 49 centavos down, from 50 up) -> 1,030, six bimesters 6,180;
art. 131: the six paid in January 8 % less: 6,178.76 x 0.92 = 5,684.46 -> 5,684; in February 5 % less: 5,869.82 -> 5,870;
art. 130 fr. III 1 (conservation land) 80 % less: 205.96 -> 206 a bimester, 1,236. -/
-- provenance: statute (Código Fiscal de la Ciudad de México arts. 38, 130 fr. I and III, 131, law/codigo_fiscal_cdmx_26.2_consejeria_b8_20261212.txt)
#guard [("bimonthly", "standard", 6180), ("january", "standard", 5684), ("february", "standard", 5870), ("bimonthly", "conservation", 1236)].all fun (mode, red, due) =>
  MxGlobal.Cdmx.predialAmount MxGlobal.Cdmx.predialBands26 (Lean.Json.mkObj [("mxCdmxPredialPaymentMode", Lean.Json.str mode), ("mxCdmxPredialReduction", Lean.Json.str red)]) 1000000 == due
-- B8 statute tests (2): end
