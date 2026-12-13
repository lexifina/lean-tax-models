import EsGlobal.Y2026.PitLine
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Spain 2026: Sistema Especial para Empleados de Hogar (30 Nov 2026)

LGSS (RDLeg 8/2015) arts. 250-251: domestic workers employed directly by the head of a household are in the special
system of the Régimen General. Orden PJC/297/2026 (held `exchange/law/ES/boe_pjc297_2026.html`):
* art. 15.1: the contribution base by monthly pay bracket (pay including the prorated extra payments, LGSS art.
  147.1): up to 329,00 -> 306,00; to 510,00 -> 436,00; to 693,00 -> 602,00; to 877,00 -> 785,00; to 1.061,00 ->
  970,00; to 1.242,00 -> 1.151,00; to 1.424,40 -> 1.424,40; above: the monthly pay (within the general maximum base
  5.101,20, art. 6 of the Orden);
* art. 15.3: contingencias comunes 28,30 % (23,60 % employer, 4,70 % employee); art. 15.4: contingencias profesionales
  by the tarifa de primas, LGSS DA 61ª cuadro I, CNAE 97 "Actividades de los hogares como empleadores de personal
  doméstico": 0,80 + 0,70 = 1,50 %, employer only;
* art. 16: MEI 0,90 % (0,75 % employer, 0,15 % employee); art. 35: desempleo 7,05 % indefinido (5,50 / 1,55) or 8,30 %
  temporal (6,70 / 1,60), FOGASA 0,20 % employer;
* RDL 16/2022 DA 1ª.1: a 20 % reduction of the employer's contingencias comunes contribution in this system (the
  alternative bonificaciones of DA 1ª.2 are not modelled).

Input: adult `esEmpleadoHogar: true` (wages = the year's pay including extras, twelve equal months), optional
`esContratoTemporal: true`. For such an adult the Régimen General contributions the model computed (2100 share and
2200 employer charges) are replaced by this system's. Minimum bases by working time (art. 15.2) are not modelled.
New keys: `esEmpleadoHogar`, `esContratoTemporal`. Tax year 2026 only.
-/

namespace EsGlobal.Y2026.Hogar
open TaxKernel TaxKernel.Global Lean

/-- art. 15.1 base (cents) for monthly pay `r` (cents). -/
def base (r : Int) : Int :=
  let t : List (Int × Int) := [(32900, 30600), (51000, 43600), (69300, 60200), (87700, 78500), (106100, 97000),
    (124200, 115100), (142440, 142440)]
  match t.find? (fun (lim, _) => r ≤ lim) with
  | some (_, b) => b
  | none => min r 510120

/-- Monthly contributions (cents): (employee, employer). -/
def monthly (r : Int) (temporal : Bool) : Int × Int :=
  let b := base r
  let pc := fun (bp : Int) => divR .halfUp (b * bp) 10000
  let employee := pc 470 + pc 15 + pc (if temporal then 160 else 155)
  let employer := (pc 2360 - pc 472) + pc 75 + pc (if temporal then 670 else 550) + pc 20 + pc 150
  (employee, employer)

def flagged (g : CanonGlobal) (i : Nat) : Bool :=
  boolField ((TaxKernel.K.«adults».arr g.household.raw).getD i Json.null) "esEmpleadoHogar"

/-- The Régimen General employee contributions the 2026 PIT line computes for adult `i` alone (euros). -/
def rgEmployee (args : List String) (g : CanonGlobal) (i : Nat) : Int :=
  let a := (TaxKernel.K.«adults».arr g.household.raw).getD i Json.null
  let hh := Json.mkObj [("id", Json.str "solo"), ("year", toJson (2026 : Nat)), ("adults", Json.arr #[a])]
  TaxKernel.K.«employeeSocial».int (EsGlobal.Y2026.pitLine26 args hh)

def charges (args : List String) (g : CanonGlobal) (prev : List Charge) : List Charge :=
  if g.entity != .household then [] else
  let n := g.household.adults.length
  (List.range n).flatMap fun i =>
    if !flagged g i then [] else
    let a := g.household.adults.getD i default
    let temporal := boolField ((TaxKernel.K.«adults».arr g.household.raw).getD i Json.null) "esContratoTemporal"
    let r := divR .halfUp (pos a.wages * 100) 12
    let (ee, er) := monthly r temporal
    let ev := s!"adult {i + 1}"
    let st := "Orden PJC/297/2026 arts. 15, 16, 35; LGSS arts. 250-251, DA 61ª (CNAE 97: 1,50 %); RDL 16/2022 DA 1ª.1 (20 % reduction of the employer's contingencias comunes): Sistema Especial para Empleados de Hogar"
    let rg := rgEmployee args g i
    let rgEr := (prev.filter (fun c => c.oecd == .sscEmployer && c.event == ev && c.due != 0)).map fun c =>
      flatCharge c.oecd c.tax (-c.due) (event := c.event) (level := c.level) (bearer := c.bearer)
        (statute := "esEmpleadoHogar: the worker is in the Sistema Especial para Empleados de Hogar, not the ordinary Régimen General scale")
    (if rg == 0 then [] else [flatCharge .sscEmployee "employeeSocial" (-rg) (event := ev) (level := .social)
        (statute := "esEmpleadoHogar: the ordinary Régimen General employee contributions do not apply")])
    ++ rgEr
    ++ [flatCharge .sscEmployee "Cotización Empleados de Hogar (trabajador)" (divR .halfUp (12 * ee) 100) (event := ev)
          (level := .social) (base := divR .halfUp (12 * base r) 100) (statute := st),
        flatCharge .sscEmployer "Cotización Empleados de Hogar (empleador)" (divR .halfUp (12 * er) 100) (event := ev)
          (level := .social) (bearer := .employer) (base := divR .halfUp (12 * base r) 100) (statute := st)]

def family : Family :=
  { name := "2100/2200 Sistema Especial para Empleados de Hogar", covers := [], run := charges }

def unsupported (g : CanonGlobal) : List String :=
  if (List.range g.household.adults.length).any (flagged g) then
    ["esEmpleadoHogar: Sistema Especial para Empleados de Hogar 2026 (Orden PJC/297/2026 arts. 15, 16, 35; RDL 16/2022 DA 1ª.1); minimum bases by working time, the DA 1ª.2 bonificaciones and several employers per worker are not modelled; the income tax is unchanged"]
  else []

-- 1.500 € a month, indefinido: base 1.500 (tramo 8); employee 70,50 + 2,25 + 23,25 = 96,00;
-- employer 354,00 - 70,80 + 11,25 + 82,50 + 3,00 + 22,50 = 402,45
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard monthly 150000 false == (9600, 40245)
-- 600 € a month: base 602,00 (tramo 3): employee 28,29 + 0,90 + 9,33 = 38,52
#guard base 60000 == 60200 && (monthly 60000 false).1 == 3852
#guard base 600000 == 510120

-- O2C pins (13 Dec 2026). Source: Orden PJC/297/2026 (exchange/law/ES/boe_pjc297_2026.html, sha256 d979080f…),
-- in force from 1.1.2026. art. 15.1 escala: "3.º Desde 510,01 Hasta 693,00 602,00 … 8.º Desde 1.424,41 Retribución
-- mensual". Each guard is the first cent of the next tramo, so it takes that tramo's base (hand-read from the table).
-- provenance: statute (Orden PJC/297/2026 art. 15.1)
#guard base 51001 == 60200 && base 69301 == 78500 && base 87701 == 97000 && base 106101 == 115100
-- provenance: statute (Orden PJC/297/2026 art. 15.1: tramo 7 "Hasta 1.424,40 1.424,40"; tramo 8 = retribución mensual)
#guard base 124201 == 142440 && base 142441 == 142441 && base 32901 == 43600
/- Temporal contract, monthly pay 1.445,42 € (tramo 8, base 1.445,42). art. 15.3 "4,70 por ciento a cargo del empleado"
-> 67,93; art. 16 "0,15 por ciento" -> 2,17; art. 35.1.2.º "1, 60 por ciento, a cargo del empleado" -> 23,13: 93,23.
Employer: CC «23,60» -> 341,12 less RDL 16/2022 DA 1ª.1 20 % (4,72 % -> 68,22); MEI «0,75» -> 10,84; desempleo
«6,70» -> 96,84; FOGASA «0,20» -> 2,89; AT/EP CNAE 97 1,50 -> 21,68: 405,15. Each item rounded half-up to the cent. -/
-- provenance: statute (Orden PJC/297/2026 arts. 15.3, 16, 35; RDL 16/2022 DA 1ª.1; LGSS DA 61ª)
#guard monthly 144542 true == (9323, 40515)
/- Annual pay 17.345 € (twelve equal months, art. 15.1 / LGSS art. 147.1): 17.345 / 12 = 1.445,4167 -> 1.445,42;
annual employee 12 x 93,23 = 1.118,76 -> 1.119; employer 12 x 405,15 = 4.861,80 -> 4.862; base 12 x 1.445,42 =
17.345,04 -> 17.345. -/
private def o2cHogar : TaxKernel.Global.CanonGlobal :=
  match Lean.Json.parse "{\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"household\",\"household\":{\"id\":\"o2c\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":17345,\"esEmpleadoHogar\":true,\"esContratoTemporal\":true}],\"married\":false,\"children\":[]}}" with
  | .ok j => match TaxKernel.Global.parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
-- provenance: statute (Orden PJC/297/2026 arts. 15, 16, 35; RDL 16/2022 DA 1ª.1)
#guard ((charges [] o2cHogar []).filter (fun c => c.tax.startsWith "Cotización")).map (fun c => (c.due, c.base)) == [(1119, 17345), (4862, 17345)]

end EsGlobal.Y2026.Hogar
