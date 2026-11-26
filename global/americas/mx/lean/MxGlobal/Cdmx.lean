import TaxKernel.Global2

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
def numer (rows : List Band) (denom value : Int) (small : Bool := false) : Int :=
  let cents := pos value * 100
  let first := rows.headD {}
  let band := (rows.reverse.find? fun b => b.lower <= cents).getD first
  let quota := if small && cents < first.quota then 0 else band.quota
  quota * denom + pos (cents-band.lower) * band.factor
def predialEnabled (g : CanonGlobal) : Bool :=
  g.year == 2025 && g.entity == .household && g.assets.length == 1 &&
    g.purchases.isEmpty && g.transfers.isEmpty &&
    g.assets.all (fun a => a.region == "CDMX" && a.kind.isRealEstate && 0 <= a.assessed) &&
    boolField g.raw "mxCdmxPredialCompleteFacts" &&
    boolField g.raw "mxCdmxPredialConstantAssessment2025" &&
    boolField g.raw "mxCdmxPredialNoOtherBenefits" &&
    boolField g.raw "mxCdmxPredialNoDisqualifyingAdvertising" &&
    (["bimonthly","january","february"].contains (strField g.raw "mxCdmxPredialPaymentMode")) &&
    (let red := strField g.raw "mxCdmxPredialReduction"
     red == "standard" ||
       (["conservation","limited_use","restoration"].contains red &&
         boolField g.raw "mxCdmxPredialReductionQualified"))
def predialAmount (raw : Json) (value : Int) : Int :=
  if boolField raw "mxCdmxPredialExemption133Confirmed" then 0 else
  let n := numer predialBands 10000000 value true
  let red := match strField raw "mxCdmxPredialReduction" with
    | "conservation" => 80 | "limited_use" => 30 | "restoration" => 100 | _ => 0
  let mode := strField raw "mxCdmxPredialPaymentMode"
  if mode == "bimonthly" then 6 * divR .halfUp (n*(100-red)) 100000000000
  else divR .halfUp (n*6*(100-red)*(if mode == "january" then 92 else 95)) 10000000000000
def predialFamily : Family :=
  { name := "4100 Mexico City stated cadastral property", covers := [.propertyRecurrent],
    run := fun _ g _ => if predialEnabled g then
      g.assets.map (fun a => charge .propertyRecurrent "Predial (Mexico City)" a.assessed id
        (predialAmount g.raw) (level := .local)
        (statute := "Codigo Fiscal38/126/127/130I/III/131/133; statedsix2025periods; exactcentbounds/paymentrounding"))
      else [] }
def isaiEnabled (g : CanonGlobal) : Bool :=
  g.year == 2025 && g.entity == .household && g.purchases.length == 1 &&
    g.assets.isEmpty && g.transfers.isEmpty &&
    g.purchases.all (fun p => p.region == "CDMX" && p.kind.isRealEstate && 0 < p.price) &&
    boolField g.raw "mxCdmxIsaiCompleteFacts" && boolField g.raw "mxCdmxIsaiFullInterest" &&
    boolField g.raw "mxCdmxIsaiNoOtherBenefits" && 0 <= intField g.raw "mxCdmxIsaiAppraisal" (-1)
def isaiFamily : Family :=
  { name := "4400 Mexico City stated acquisition", covers := [.transactions],
    run := fun _ g _ => if isaiEnabled g then
      g.purchases.map (fun p =>
        let value := max (max p.price p.assessed) (intField g.raw "mxCdmxIsaiAppraisal")
        charge .transactions "ISAI (Mexico City)" value id
          (fun b => if boolField g.raw "mxCdmxIsaiExemption114Confirmed" ||
            boolField g.raw "mxCdmxIsaiSuccession115Confirmed" then 0
            else divR .halfUp (numer isaiBands 100000 b) 10000000)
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
    else dm
end MxGlobal.Cdmx
