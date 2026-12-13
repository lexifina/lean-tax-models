import TaxKernel.World
import TaxKernel.WellFormed

/-!
# Venezuela 2025: Impuesto sobre la Renta of a resident natural person (Decreto-Ley ISLR, G.O. 6.210 Ext., 30-12-2015)

Source: Gaceta Oficial No. 6.210 Extraordinario (Decreto con Rango, Valor y Fuerza de Ley de Impuesto sobre la Renta),
the copy hosted by SENIAT at `declaraciones.seniat.gob.ve/portal/page/portal/MANEJADOR_CONTENIDO_SENIAT/01NOTICIAS/00IMAGENES/Gaceta6210.pdf`
(seniat.gob.ve answers 403 to the build server and the laptop; Internet Archive capture 2024-04-11, 112 scanned pages, sha256
7caafd928ea1b480...; OCR checked against the page images): art. 50 Tarifa No. 1 in unidades tributarias (6 % to
1.000 U.T.; 9 % to 1.500; 12 % to 2.000; 16 % to 2.500; 20 % to 3.000; 24 % to 4.000; 29 % to 6.000; 34 % above;
page 13 image), art. 58 ("desgravamen unico equivalente a setecientas setenta y cuatro unidades tributarias
(774 U.T.)"), art. 59 (rebaja "de diez (10) unidades tributarias (U.T.) anuales", plus ten for the spouse "no separado
de bienes" and ten for each dependent ascendant or descendant).
The 2025 value of the unidad tributaria (a SENIAT providencia) was not reached: the model computes in U.T. and needs
the optional input `veUT` (bolivares per U.T.); without it the tax cannot be expressed in bolivares (access B).
-/

namespace VeTax
open TaxKernel

/-- Art. 50 Tarifa No. 1 (U.T.; rates in bp). -/
def tarifa1Units : List (Int × Int) :=
  [(0, 600), (1000, 900), (1500, 1200), (2000, 1600), (2500, 2000), (3000, 2400), (4000, 2900), (6000, 3400)]
/-- The tarifa on thousandths of a U.T. -/
def tarifa1 : Schedule := Schedule.ofList (tarifa1Units.map fun (u, r) => (u * 1000, r))

-- provenance: property (well-formedness of the parameter record)
theorem tarifa1_valid : TaxKernel.Schedule.wf tarifa1 = true := by decide
/-- Art. 58: "desgravamen unico ... (774 U.T.)". -/
def desgravamenUnicoUT : Int := 774
/-- Art. 59: rebaja personal 10 U.T.; 10 U.T. for the spouse; 10 U.T. per dependent ascendant/descendant. -/
def rebajaUT : Int := 10

/-- Tax in thousandths of a U.T. for a net income given in thousandths of a U.T. -/
def taxMilliUT (netMilli : Int) (cargas : Int) : Int :=
  let base := pos (netMilli - desgravamenUnicoUT * 1000)
  let t := divR .halfUp (tarifa1.ticks base) BP
  pos (t - rebajaUT * 1000 * (1 + cargas))

structure Person where
  netMilliUT : Int
  taxMilliUT : Int
  taxBs : Int
  deriving Repr

def person (wage se rent ut : Int) (cargas : Int) : Person :=
  let gross := pos wage + pos se + pos rent
  let netMilli := if ut > 0 then divR .down (gross * 1000) ut else 0
  let tm := taxMilliUT netMilli cargas
  { netMilliUT := netMilli, taxMilliUT := tm, taxBs := if ut > 0 then divR .halfUp (tm * ut) 1000 else 0 }

def out (c : HouseholdLine) : Out :=
  let n := c.adults.length
  let sh := fun (x : Int) => if n == 2 then [half1 x, half2 x] else [x]
  let ut := (c.int? "veUT").getD 0
  let kids : Int := c.childrenUnder 18
  -- Decreto-Ley ISLR (G.O. N° 6.210 Ext., 30-12-2015), art. 59 Paragrafo Primero: when spouses file separately,
  -- the spouse rebate (num. 1) does not apply and only one spouse may claim family-charge rebates (num. 2, 10 U.T.
  -- per dependent). Allocate family charges symmetrically to whichever spouse yields the lower combined tax.
  let ps : List Person :=
    match c.adults.zip (sh c.rentalIncome) with
    | [(a0, r0), (a1, r1)] =>
      if kids > 0 then
        let p0c := person a0.wages a0.selfEmployment r0 ut kids
        let p10 := person a1.wages a1.selfEmployment r1 ut 0
        let p00 := person a0.wages a0.selfEmployment r0 ut 0
        let p1c := person a1.wages a1.selfEmployment r1 ut kids
        let b0 := p0c.taxBs + p10.taxBs
        let b1 := p00.taxBs + p1c.taxBs
        let t0 := p0c.taxMilliUT + p10.taxMilliUT
        let t1 := p00.taxMilliUT + p1c.taxMilliUT
        if b1 < b0 || (b1 == b0 && t1 < t0) then [p00, p1c] else [p0c, p10]
      else
        [person a0.wages a0.selfEmployment r0 ut 0, person a1.wages a1.selfEmployment r1 ut 0]
    | pairs =>
      pairs.zipIdx.map fun ((a, r), k) =>
        person a.wages a.selfEmployment r ut (if k == 0 then kids else 0)
  let unsup :=
    (if ut ≤ 0 then ["veUT (2025 value of the unidad tributaria, SENIAT providencia) not supplied and not reached: tax cannot be expressed in bolivares; incomeTax = 0"] else []) ++
    ["employee contributions (Seguro Social Obligatorio, Regimen Prestacional de Empleo, FAOV) not reached; employeeSocial = 0",
     "desgravamen unico (art. 58) used; the itemised desgravamenes of art. 57 not modelled",
     "spouses file separately; the spouse rebate (art. 59 num. 1) is not available then (Paragrafo Primero)"] ++
    (if c.interest != 0 || c.dividends != 0 || c.capitalGains != 0 then ["capital income: proportional regimes (dividends 34 %, etc.) not read; ignored"] else []) ++
    (if c.adults.any (·.selfEmployment != 0) || c.rentalIncome != 0 then ["selfEmployment/rent: gross taxed with wages; costs not modelled"] else []) ++
    (if c.adults.any (·.pension != 0) then ["pensions: not modelled"] else [])
  Out.make c "VE" "VES" (sumInts (ps.map (·.taxBs)))
    (detail := [Out.d "taxableIncomeMilliUT" (sumInts (ps.map (·.netMilliUT))),
                Out.d "taxMilliUT" (sumInts (ps.map (·.taxMilliUT))), Out.d "veUT" ut])
    (unsupported := unsup)

def country : Country :=
  { code := "VE", name := "Venezuela (ISLR, persona natural residente; Tarifa No. 1 en U.T.)", currency := "VES",
    year := "2025", compute := out }

/- 1.774 U.T. of income: 1.000 U.T. taxable at 6 % = 60 U.T., less the 10 U.T. rebate = 50 U.T. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard taxMilliUT 1774000 0 == 50000
/- Up to 774 + 166,67 U.T. the rebate cancels the tax (10 U.T. / 6 %). -/
#guard taxMilliUT (774000 + 166666) 0 == 0
/- Art. 59 Paragrafo Primero: single-claimant family-charge rebate is symmetric under spouse order. -/
private def qaCouple (w0 w1 : Int) : HouseholdLine :=
  { id := "qa", married := true,
    adults := [{ age := 45, wages := w0 }, { age := 45, wages := w1 }],
    children := [{ age := 10 }],
    raw := Lean.Json.mkObj [("veUT", Lean.toJson (43 : Int))] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (out (qaCouple 50000 0)).incomeTax == 143
#guard (out (qaCouple 0 50000)).incomeTax == 143
#guard (out (qaCouple 100000 50000)).incomeTax == 4494
#guard (out (qaCouple 50000 100000)).incomeTax == 4494
#guard (out (qaCouple 45000 50000)).incomeTax == (out (qaCouple 50000 45000)).incomeTax

/- Hand arithmetic, art. 50 Tarifa No. 1 and art. 59: net income 7 774 U.T., base 7 774 - 774 = 7 000 U.T.:
   1 000 x 6 % = 60; 500 x 9 % = 45; 500 x 12 % = 60; 500 x 16 % = 80; 500 x 20 % = 100; 1 000 x 24 % = 240;
   2 000 x 29 % = 580; 1 000 x 34 % = 340; total 1 505 U.T.; less 10 U.T. personal rebate = 1 495 U.T.;
   with one descendant (cargas 1) 1 505 - 20 = 1 485 U.T. Base 2 750 U.T. (net 3 524): 60 + 45 + 60 + 80 + 250 x 20 % = 295,
   less 10 = 285 U.T. -/
-- provenance: statute (Decreto-Ley ISLR G.O. 6.210 Ext. 2015 arts. 50, 58, 59; hand arithmetic)
#guard taxMilliUT 7774000 0 == 1495000
#guard taxMilliUT 7774000 1 == 1485000
#guard taxMilliUT 3524000 0 == 285000
/- Hand arithmetic, art. 59 num. 2 (descendants who are minors): U.T. Bs 43, wages 7 774 x 43 = Bs 334 282, net 7 774 U.T.;
   child aged 17 counts: 1 485 U.T. x 43 = Bs 63 855; child aged 18 does not: 1 495 x 43 = Bs 64 285. -/
private def pinKid (age : Nat) : HouseholdLine :=
  { id := "pk", adults := [{ age := 40, wages := 334282 }], children := [{ age := age }],
    raw := Lean.Json.mkObj [("veUT", Lean.toJson (43 : Int))] }
-- provenance: statute (Decreto-Ley ISLR 2015 art. 59 num. 2, descendants under majority age 18; hand arithmetic)
#guard (out (pinKid 17)).incomeTax == 63855
#guard (out (pinKid 18)).incomeTax == 64285

end VeTax
