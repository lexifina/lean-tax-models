import ArGlobal.Corporate
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Argentina 2025: impuesto a las ganancias de sociedades (1200)

Sources: Ley de Impuesto a las Ganancias (t.o. 2019) **art. 73** as replaced by Ley 27.630 (InfoLEG texto actualizado,
read in pass 1): a progressive scale of 25 %, 30 % and 35 % whose amounts "se ajustarán anualmente ... considerando la
variación anual del Índice de Precios al Consumidor"; and ARCA's table "Impuesto a las Ganancias Personas Jurídicas -
Escala 2025" (`documentos/Ganancias-Escala-PJ-2025.pdf` linked from the ARCA page "Escala" for "ejercicios fiscales
iniciados a partir del 1° de enero de 2025", fetched 2026-11-21): "0,00 - 101.679.575,26: 0,00 + 25 %;
101.679.575,26 - 1.016.795.752,62: 25.419.893,82 + 30 %; 1.016.795.752,62 en adelante: 299.954.747,02 + 35 %".
The kernel marginal schedule reproduces both fixed amounts (to the peso). Grade B (official table for the indexed
amounts). Not modelled: the 7 % on dividends (art. 97), withholding on payments abroad (arts. 102-104, not read).

**Pass 7 (2026-11-21), withholding on payments abroad:** Ley de Impuesto a las Ganancias (T.O. 2019): art. 97 (Ley 27.630): dividends paid to beneficiarios del exterior: 7 %, withheld, final; art. 102: the payer of any other net gain to a beneficiary abroad withholds 35 % (art. 103) of the net gain art. 104 presumes: interest c) 2. 100 % (43 % when the borrower is a Ley 21.526 entity or the lender a bank in a cooperative jurisdiction), royalties and technical assistance a) 80 % / 60 % for contracts registered under Ley 22.426, otherwise i) 90 %. Grade A.
-/

/-! # AR 2026: Impuesto a las ganancias (sociedades), LIG art. 73 scale indexed for 2026 (builder 2, y2026 S3)
ARCA "Escala 2026" (research ar.json entry 6, A): 25 % to $133,514,185.74; 30 % to $1,335,141,857.38; 35 % above
(fixed amounts 33,378,546.43 / 393,866,847.93), tramos in whole pesos as the 2025 family. -/
namespace ArGlobal.Y2026.Corporate
open TaxKernel TaxKernel.Global AmerCommon ArGlobal

def regime : CorpRegime :=
  { name := "Impuesto a las ganancias (sociedades)", sched := Schedule.ofList [(0, 2500), (133514185, 3000), (1335141857, 3500)] }

-- provenance: property (well-formedness of the parameter record)
theorem regime_valid : TaxKernel.Global.CorpRegime.wf regime = true := by decide

def citStatute : String := "LIG art. 73 (Ley 27.630); ARCA Escala 2026 (ejercicios iniciados desde el 1 Jan 2026): 25 % to $133,514,185.74, 30 % to $1,335,141,857.38 (fixed $33,378,546.43), 35 % above (fixed $393,866,847.93)"

def wht : Wht :=
  { name := "Withholding tax (non-residents)", rules := [{ kind := .dividend, rateBp := 700, statute := "LIG art. 97 (Ley 27.630) último párr.: beneficiarios del exterior 7 %, pago único y definitivo" }, { kind := .interest, rateBp := 3500, statute := "LIG arts. 102, 103, 104 c) 2.: 35 % of a presumed net gain of 100 %" }, { kind := .royalty, rateBp := 3150, statute := "LIG arts. 102, 103, 104 i): 35 % of a presumed 90 %" }, { kind := .services, rateBp := 3150, statute := "LIG arts. 102, 103, 104 i): 35 % of a presumed 90 %" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

def citF : Family := corpFamily "1200 Impuesto a las ganancias (sociedades)" (fun _ => regime) (fun _ => citStatute) wht (fun _ => [])

/-- Ley 11.683 (t.o. 1998, InfoLEG texto actualizado) art. 2: "Para determinar la verdadera naturaleza del hecho
imponible se atenderá a los actos, situaciones y relaciones económicas que efectivamente realicen, persigan o
establezcan los contribuyentes"; inadequate legal forms are set aside and "se considerará la situación económica
real". One business divided among associated companies to stay in the lower bands of the LIG art. 73 scale more than
once is taxed on its real economic situation.
Company key `associatedCompanies`: a list of records {`profit`, `artificialSplit`}. The profit of the records with
`artificialSplit` true (the finding that one business was divided among associated companies to reduce tax) is added
to the company's own profit, the tax is computed on the total, and the company bears its share by profit; the excess
over its own tax is booked here. Without a flagged record nothing changes: association alone moves nothing. -/
def associatedSplit (g : CanonGlobal) : List Charge :=
  if g.entity != .company then [] else
  let co := match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Lean.Json.null
  let other := isum ((TaxKernel.K.«associatedCompanies».arr co).toList.map fun r =>
    if TaxKernel.K.«artificialSplit».bool r then max (TaxKernel.K.«profit».int r 0) 0 else 0)
  let own := max g.company.profit 0
  if other ≤ 0 || own ≤ 0 then [] else
  let t (p : Int) : Int := regime.citTax { g.company with profit := p }
  let d := t (own + other) * own / (own + other) - t own
  if d ≤ 0 then [] else
  [flatCharge .cit "Impuesto a las ganancias: una explotación dividida entre sociedades vinculadas (Ley 11.683 art. 2)" d (base := own + other)
    (statute := "Ley 11.683 art. 2 (realidad económica): the art. 73 scale is applied once to the combined profit and borne by profit share")]

/-- The official updated LIG was read on 26 November 2026: art. 97 (Ley 27.630 art. 7) sets
7 % for foreign dividends; arts. 102, 103 and 104 set the remaining prescribed net-gain rules.
Source: https://www.argentina.gob.ar/normativa/nacional/decreto-824-2019-332890/actualizacion . -/
def families : List Family := [{ citF with run := fun args g prev => citF.run args g prev ++ associatedSplit g }]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (g.entity == .company) "losses brought forward, interest limitation and participation exemptions not modelled: taxable profit = profit + add-backs − exempt income"
  ++ when (g.entity == .company && !g.company.paymentsAbroad.isEmpty) "LIG art. 104 reduced presumptions are not modelled: interest 43 % under c) 1 conditions; royalties 80 % for qualifying technology-transfer contracts; technical assistance 60 % requires compliance with Ley 22.426 at payment, registration, actual performance and services unobtainable domestically in the competent authority's judgment"


-- the printed fixed amounts: 133 514 185 x 25 % = 33 378 546,25 (ARCA 33 378 546,43: centavos dropped); top band start
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (regime.citTax { profit := 133514185 } - 33378546).natAbs ≤ 1
#guard (regime.citTax { profit := 1335141857 } - 393866847).natAbs ≤ 1
-- year boundary: 120 000 000 is above the 2025 first tramo (30 % part) and inside the 2026 25 % band
#guard regime.citTax { profit := 120000000 } == 30000000 && ArGlobal.Corporate.regime.citTax { profit := 120000000 } > 30000000

end ArGlobal.Y2026.Corporate
