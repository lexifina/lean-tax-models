import ArGlobal.Place
import ArGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Global2.TransferX
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# AR 2025: Transfers family: CABA property taxes (4100); stamp duty grade C

Source: Ley Tarifaria para el año 2025 de la Ciudad Autónoma de Buenos Aires (Ley 6.806, Anexo, IF-2024-47992374-GCABA-MHFGC; archived `ar/law/ley6806_tarifaria_2025_anexo.*`):
* **art. 43** Impuesto Inmobiliario (Código Fiscal art. 364 a)): II = CF + (VFH - lm) x al x USC; segments A 0-17,950,000 0.60 %, B to 26,600,000 CF 107,700 + 0.65 %, C to 38,000,000 CF 163,925 + 0.70 %, D to 56,000,000 0.75 %, E to 85,000,000 0.80 %, F to 136,000,000 0.85 %, G to 260,000,000 0.90 %, H to 800,000,000 1.00 %, I to 5,000,000,000 1.10 %, J above 1.20 % (the cuotas fijas are the sums of the lower segments: a marginal schedule); the 5 % of Ley 23.514 is included.
* **art. 44** Tasa Retributiva (ABL, art. 364 b)): TRS = VFH x 0.80 % x [1 + (CG x 0.5)] x USC, CG by barrio/subzone 0 to 2.00: the barrio is not an input, CG = 0 (lower bound).
* **art. 45** USC = 1.
Not applied (flagged): art. 46 caps each instalment at the previous one plus the IPCBA (+2/3/4 % by zone) and sets a $12,800 minimum per partida; Código Fiscal art. 363 exemptions. The base is the asset's statutory value (VFH when `assessed` is given). Impuesto de Sellos stays C (Código Fiscal articles not read).

**Vehicles (kernel 2.4.0):** Ley Tarifaria 2025 art. 51 a) patente on automobiles and motorcycles: marginal scale 1.60 % to 8.00 % of the valuación fiscal (cuotas fijas = sums of the lower segments), + 10 % (f), the effective rate at most 6 % of the valuation (binds above $48,655,978), minimum $8,750. The vehicle's `value` is taken as the valuación fiscal.
-/

namespace ArGlobal.Transfers
open TaxKernel TaxKernel.Global AmerCommon ArGlobal

/-- Ley Tarifaria 2025 CABA art. 43: marginal segments of the Valuación Fiscal Homogénea (whole pesos), USC = 1 (art. 45). -/
def inmob : PropertyTax :=
  { name := "Impuesto Inmobiliario (CABA)",
    sched := Schedule.ofList [(0, 60), (17950000, 65), (26600000, 70), (38000000, 75), (56000000, 80), (85000000, 85), (136000000, 90), (260000000, 100), (800000000, 110), (5000000000, 120)] }

-- provenance: property (well-formedness of the parameter record)
theorem inmob_valid : TaxKernel.Global.PropertyTax.wf inmob = true := by decide
/-- art. 44: alícuota base 0.80 %; the barrio coefficient CG (0 to 2.00, weight 0.5) is not an input: CG = 0. -/
def trs : PropertyTax := { name := "Tasa Retributiva por Alumbrado, Barrido y Limpieza (ABL, CABA)", sched := Schedule.flat 80 }

-- provenance: property (well-formedness of the parameter record)
theorem trs_valid : TaxKernel.Global.PropertyTax.wf trs = true := by decide
/- CABA, City of Buenos Aires, not Buenos Aires province. Ley6806/2024 art1:
"los impuestos, tasas y demás contribuciones de la Ciudad Autónoma de Buenos Aires
a partir del año2025"; Ley6927/2025 art1 repeats City taxes from2026.
Fresh official AGIP act texts: https://www.agip.gob.ar/api/pages/regulations/389
(2024 law, effective2025-01-01), /404 (2025 law, effective2026-01-01).
Held URL/version/full hashes: owners/AR/law/CABA_SCOPE_SOURCES.json.
Asset.region establishes place. An empty region retains the existing CABA convention;
a stated different place receives no CABA tariff. Rates, valuation, caps and exemptions
are unchanged by this scope correction. Original asset indexes and national taxes persist. -/
def cabaPropertyFamily (fname : String) (p : PropertyTax) (statute : String) : Family :=
  { name := fname, covers := [.propertyRecurrent], run := fun _ g _ =>
      p.charges (g.assets.map fun a => if ArGlobal.ArPlace.ofText a.region == ArGlobal.ArPlace.unstated || ArGlobal.ArPlace.ofText a.region == ArGlobal.ArPlace.caba then a else { a with kind := .other }) statute }

def inmobF : Family := cabaPropertyFamily "4100 impuesto inmobiliario (CABA)" inmob "Ley Tarifaria 2025 de la Ciudad Autónoma de Buenos Aires (Ley 6.806, Anexo) art. 43: II = CF + (VFH - lm) x al x USC, segments A-J 0.60 % to 1.20 % of the Valuación Fiscal Homogénea (5 % of Ley 23.514 included); art. 45: USC = 1"
def trsF : Family := cabaPropertyFamily "4100 tasa retributiva ABL (CABA)" trs "Ley Tarifaria 2025 CABA (Ley 6.806, Anexo) art. 44: TRS = VFH x 0.80 % x [1 + (CG x 0.5)] x USC; CG by barrio 0 to 2.00 (taken as 0); art. 45: USC = 1"

/-- Ley Tarifaria 2025 art. 51 a): marginal scale on the valuación fiscal (the vehicle's `value`). -/
def patTbl : QtyTable := { steps := [(0, 160), (4909680, 400), (11292480, 450), (17675280, 550), (24058080, 650), (33145200, 700), (48116160, 800)], den := 10000 }
/-- f) +10 %; the 6 % cap on the effective rate binds above $48,655,978 (1.1 x scale = 6 % of value there). -/
def patCap : Int := 48655978
def patA : VehicleTax := { name := "Patente sobre vehículos (CABA)", kinds := [.car, .motorcycle], «when» := [(.value, -1, patCap)], parts := [(.value, patTbl)], multiplierBp := 11000, minAmount := 8750, level := .local, statute := "Ley Tarifaria 2025 CABA (Ley 6.806, Anexo) art. 51 a): automobiles, motorcycles and the like, on the valuación fiscal (Código Fiscal art. 414 table): to $4,909,680 1.60 %, CF 78,555 + 4.00 % to $11,292,480, ... CF 2,610,777 + 8.00 % above $48,116,160; f) + 10 %; effective rate at most 6 % of the valuation; minimum $8,750 a year" }
def patB : VehicleTax := { name := "Patente sobre vehículos (CABA, 6 % cap)", kinds := [.car, .motorcycle], «when» := [(.value, patCap, 1000000000000000)], parts := [(.value, QtyTable.perUnit 600 10000)], level := .local, statute := "Ley Tarifaria 2025 CABA (Ley 6.806, Anexo) art. 51 a): automobiles, motorcycles and the like, on the valuación fiscal (Código Fiscal art. 414 table): to $4,909,680 1.60 %, CF 78,555 + 4.00 % to $11,292,480, ... CF 2,610,777 + 8.00 % above $48,116,160; f) + 10 %; effective rate at most 6 % of the valuation; minimum $8,750 a year" }
def patTs : List VehicleTax := [patA, patB]
def patF : Family := vehicleTaxFamily "patentes sobre vehículos (CABA)" patTs

/- Ley10397Arts306-307,314,315(4),318-321; Ley15479Arts57-58,
prorogued for2025 by Decreto3681/2024Art2.
https://normas.gba.gob.ar/documentos/VmykbNtl.html
https://normas.gba.gob.ar/documentos/05MrvoF5.html
An ordinary monetary acquisition by a natural person domiciled in BuenosAiresprovince.
Printed fixed amounts and thousandths-of-percent rates are retained literally.
Five-year acquisitions, other property and conditional relief require further facts. -/
def tgbTable25_0 : List (Int × Int × Int) := [(0, 0, 1603), (3891423, 62380, 1633), (7782834, 125927, 1693), (15565678, 257691, 1813), (31131346, 539897, 2053), (62262702, 1179024, 2534), (124525395, 2756761, 3496), (249050790, 7110169, 5419), (498101589, 20606232, 6380), (1088937500, 58301563, 6514), (2177875000, 129234952, 6753), (4355750000, 276306851, 7008)]
def tgbTable25_1 : List (Int × Int × Int) := [(0, 0, 2404), (3891423, 93550, 2434), (7782834, 188267, 2494), (15565678, 382371, 2614), (31131346, 789258, 2855), (62262702, 1678058, 3335), (124525395, 3754519, 4297), (249050790, 9105375, 6220), (498101589, 24596335, 7181), (1088937500, 67024262, 7524), (2177875000, 148955920, 7754), (4355750000, 317828348, 8191)]
def tgbTable25_2 : List (Int × Int × Int) := [(0, 0, 3205), (3891423, 124720, 3235), (7782834, 250607, 3295), (15565678, 507052, 3415), (31131346, 1038620, 3656), (62262702, 2176782, 4137), (124525395, 4752590, 5098), (249050790, 11100895, 7021), (498101589, 28586752, 7983), (1088937500, 75753183, 8259), (2177875000, 165688531, 8519), (4355750000, 351221702, 8753)]
def tgbTable25_3 : List (Int × Int × Int) := [(0, 0, 4006), (3891423, 155890, 4036), (7782834, 312947, 4097), (15565678, 631810, 4217), (31131346, 1288214, 4457), (62262702, 2675739, 4938), (124525395, 5750271, 5899), (249050790, 13096024, 7822), (498101589, 32576777, 8784), (1088937500, 84475803, 9024), (2177875000, 182741523, 9255), (4355750000, 384303854, 9513)]

def tgbClass25 : Relation → Nat
  | .spouse | .child | .parent => 0
  | .grandchild => 1
  | .sibling => 2
  | _ => 3

def tgbDue25 (relation : Relation) (value : Int) : Int :=
  let v := pos value
  let threshold := if tgbClass25 relation == 0 then 8488486 else 2038752
  let rows := match tgbClass25 relation with
    | 0 => tgbTable25_0
    | 1 => tgbTable25_1
    | 2 => tgbTable25_2
    | _ => tgbTable25_3
  let row := rows.foldl (fun acc r => if r.1 < v then r else acc) (0, 0, 0)
  if v ≤ threshold then 0 else row.2.1 + (v - row.1) * row.2.2 / 100000

def tgbScope25 (g : CanonGlobal) : Bool :=
  g.year == 2025 && TaxKernel.K.«recipientProvince».str g.raw == "BuenosAires" &&
    TaxKernel.K.«noPriorFreeAcquisitions5Years».bool g.raw &&
    TaxKernel.K.«ordinaryUnconditionalAcquisition».bool g.raw && g.transfers.length == 1 &&
    (transfersX g).all (fun tx => tx.2.assetKind == some .deposits && tx.1.prior.isEmpty)

def tgbF25 : Family :=
  { name := "4300 Transmisión Gratuita de Bienes (Buenos Aires)", covers := [.estate],
    run := fun _ g _ => if tgbScope25 g then g.transfers.map (fun t =>
      charge .estate "Transmisión Gratuita de Bienes (Buenos Aires)" t.statutoryValue id
        (tgbDue25 t.relation) (event := if t.kind == .gift then "gift 1" else "inheritance 1")
        (statute := "Ley10397Arts306-307,314,315(4),318-321; Ley15479Arts57-58; Decreto3681/2024Art2; ordinary monetary acquisition with declared BuenosAiresprovince domicile; https://normas.gba.gob.ar/documentos/VmykbNtl.html")) else [] }

def families : List Family := [inmobF, trsF, patF, tgbF25]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String := (if g.assets.any (·.kind.isRealEstate) then [if g.assets.any (fun a => a.kind.isRealEstate && ArGlobal.ArPlace.ofText a.region != ArGlobal.ArPlace.unstated && ArGlobal.ArPlace.ofText a.region != ArGlobal.ArPlace.caba) then "CABA property/ABL: explicitly different asset regions are unpriced by these City tariffs; CABA assets retain the existing valuation, cap and exemption conventions" else "CABA inmobiliario and ABL on each real-estate asset at its statutory value (the VFH where `assessed` is given, else market value), every property taken as in CABA; ABL barrio coefficient taken as 0 (lower bound: up to x2); art. 46 instalment cap (previous instalment + IPCBA, plus 2/3/4 % by zone) and the $12,800 minimum per partida not applied; exemptions (Código Fiscal art. 363: jubilados, single homes up to $205,332,000 VFH and others) not applied"] else []) ++ (if !g.purchases.isEmpty then ["Impuesto de Sellos (CABA) on real-estate transfers not computed (grade C): Ley Tarifaria 2025 arts. 31, 35 read (1 %, 3.5 % for Código Fiscal arts. 323-325, 332), the Código Fiscal articles not read"] else []) ++ (if !g.vehicles.isEmpty then ["patentes (CABA): every vehicle taken as radicado in CABA; the vehicle's value taken as the art. 414 valuación fiscal; the 6 % cap read as on the amount with the 10 % increment; trucks, buses, taxis and machinery (b-e) not computed"] else []) ++ (if !g.transfers.isEmpty && !tgbScope25 g then ["4300 BuenosAiresprovince monetary acquisition: recipient domicile, single unconditional benefit and five-year acquisition history required; other property and relief conditions remain unmodelled"] else []) ++ vehicleTaxUnknown "patentes sobre vehículos (CABA)" patTs g ++ vehicleTaxUnmatched "patentes sobre vehículos (CABA)" patTs g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard inmob.amount { kind := .home, value := 17950000 } == 107700
#guard inmob.amount { kind := .home, value := 26600000 } == 163925
#guard inmob.amount { kind := .home, value := 260000000 } == 2160225
#guard inmob.amount { kind := .home, value := 6000000000 } == 53760225 + 12000000
#guard trs.amount { kind := .home, value := 100000000 } == 800000
#guard inmob.amount { kind := .deposits, value := 100000000 } == 0
#guard patTbl.amount 1000000 == 16000
#guard patA.amount 2025 { value := 1000000 } == 17600
#guard patA.amount 2025 { value := 100000 } == 8750
#guard patB.amount 2025 { value := 100000000 } == 6000000

end ArGlobal.Transfers
