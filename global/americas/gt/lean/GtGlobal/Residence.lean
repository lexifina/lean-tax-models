import TaxKernel.Global
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# GT: a non-resident adult (`resident: false` or `taxResident: false`), 2025 and 2026 keys (G-gfr2c-GT)

The model taxed a non-resident's Guatemalan income as a resident's (Título III scale on pay, Título IV capital income);
`resident: false` changed nothing. Ley de Actualización Tributaria, Decreto 10-2012, Libro I (SAT text held
`americas/gt/law/sat_decreto_10-2012_lat_wb20260417.txt`, read 2026-11-30):
* art. 68: the tax on work income is on pay "por personas individuales residentes en el país"; art. 85: capital income
  contributors are those "residentes en el territorio nacional";
* arts. 97, 98: a non-resident's income is taxed under Título V; art. 103: without a permanent establishment the base is
  "el monto que le haya sido efectivamente pagado o acreditado en cuenta"; art. 105: withheld "con carácter definitivo";
* art. 104: 1 e) dividends 5 %; 2 a) interest 10 %; 3 a) "Los sueldos y salarios, dietas, comisiones, bonificaciones
  y otras remuneraciones que no impliquen reintegro de gastos" 15 %; 4: "Otras rentas gravadas no especificadas en los
  numerales anteriores" 25 % (rent of property in Guatemala is not specified in 1 to 3).

Scope (anything else is computed as before): one adult stated non-resident, wages and the household's dividends,
interest and rent (aggregates or `incomes` records of those kinds, all paid from Guatemala), no self-employment,
pension, capital gains, disposals, charitable or pension contributions. The resident income tax lines (1100) are
reversed in one line and the art. 104 charges added on the gross amounts; IGSS, INTECAP and IRTRA are unchanged.
-/

namespace GtGlobal.Residence
open TaxKernel TaxKernel.Global Lean

def adult0 (hh : Json) : Json := (TaxKernel.K.«adults».arr hh).toList.getD 0 Json.null

/-- One adult, stated non-resident (`resident: false`, or `taxResident: false` as the CXX concept layer names it). -/
def nonResAdult (hh : Json) : Bool :=
  (TaxKernel.K.«adults».arr hh).size == 1 &&
    (!(TaxKernel.K.«resident».bool (adult0 hh) true) || !(TaxKernel.K.«taxResident».bool (adult0 hh) true))

def incomeRecs (g : CanonGlobal) : Array Json :=
  if (TaxKernel.K.«incomes».arr g.raw).size > 0 then TaxKernel.K.«incomes».arr g.raw else TaxKernel.K.«incomes».arr g.household.raw

def kindOf (j : Json) : String :=
  match TaxKernel.K.«kind».str j with
  | "dividends" => "dividend" | "rentalIncome" => "rent" | s => s

def foreignRec (j : Json) : Bool := TaxKernel.K.«foreign».bool j false || !(TaxKernel.K.«payerResident».bool j true)

def sumK (g : CanonGlobal) (k : String) : Int :=
  isum (((incomeRecs g).toList.filter (fun j => kindOf j == k)).map (fun j => pos (TaxKernel.K.«amount».int j)))

def inScope (g : CanonGlobal) : Bool :=
  let h := g.household.raw
  let a := adult0 h
  g.entity == .household && nonResAdult h &&
    TaxKernel.K.«selfEmployment».int a == 0 && TaxKernel.K.«pension».int a == 0 && g.household.capitalGains == 0 &&
    TaxKernel.K.«charitable».int h == 0 && TaxKernel.K.«pensionContributions».int h == 0 && g.disposals.isEmpty &&
    (incomeRecs g).all (fun j => ["dividend", "interest", "rent"].contains (kindOf j) && !foreignRec j)

/-- Decreto 10-2012 Libro I art. 104 rates (non-residents without PE), bp: num. 3 a) "quince por ciento (15%)" wages,
num. 2 a) "diez por ciento (10%)" interest, num. 1 e) "cinco por ciento (5%)" dividends, num. 4 "veinticinco por ciento
(25%)" other income. In force 2026 (no later reform found in the held text). -/
def nrWageBp : Int := 1500
def nrInterestBp : Int := 1000
def nrDividendBp : Int := 500
def nrOtherBp : Int := 2500

def nrc (tax : String) (bp x : Int) (statute : String) : Charge :=
  flatCharge .pit tax (divR .down (bp * x) BP) (base := x) (statute := statute)

def family : TaxKernel.Global.Family :=
  { name := "non-resident without permanent establishment (Decreto 10-2012 arts. 97-105)", covers := [],
    run := fun _ g prev =>
      if !inScope g then [] else
      let w := pos (TaxKernel.K.«wages».int (adult0 g.household.raw))
      let r := pos g.household.rentalIncome + sumK g "rent"
      let i := pos g.household.interest + sumK g "interest"
      let d := pos g.household.dividends + sumK g "dividend"
      let resIT := isum ((prev.filter (·.oecd == .pit)).map (·.due))
      [flatCharge .pit "ISR de residentes (Títulos III y IV, arts. 68, 85), no aplicable a un no residente" (-resIT)
         (statute := "Decreto 10-2012 Libro I arts. 68, 85, 97, 98"),
       nrc "ISR no residentes: sueldos y salarios (15 %, definitivo)" nrWageBp w "Decreto 10-2012 Libro I arts. 103, 104 num. 3 a), 105",
       nrc "ISR no residentes: intereses (10 %, definitivo)" nrInterestBp i "Decreto 10-2012 Libro I arts. 103, 104 num. 2 a), 105",
       nrc "ISR no residentes: dividendos (5 %, definitivo)" nrDividendBp d "Decreto 10-2012 Libro I arts. 103, 104 num. 1 e), 105",
       nrc "ISR no residentes: otras rentas, arrendamientos (25 %, definitivo)" nrOtherBp r "Decreto 10-2012 Libro I arts. 103, 104 num. 4, 105"] }

def withNR (m : GlobalModel) : GlobalModel := { m with families := m.families ++ [family] }

def dated (d : DatedModel) : DatedModel := { d with base := withNR d.base, years := d.years.map withNR }

/- hand arithmetic: 1 234 567 x 15 % = 185 185.05 -> 185 185; x 10 % = 123 456.7 -> 123 456; x 5 % = 61 728.35 -> 61 728;
x 25 % = 308 641.75 -> 308 641 (floor) -/
-- provenance: statute (Decreto 10-2012 art. 104 num. 3 a), 2 a), 1 e), 4: 15 %, 10 %, 5 %, 25 %)
#guard (nrc "x" nrWageBp 1234567 "s").due == 185185 && (nrc "x" nrInterestBp 1234567 "s").due == 123456 &&
  (nrc "x" nrDividendBp 1234567 "s").due == 61728 && (nrc "x" nrOtherBp 1234567 "s").due == 308641

end GtGlobal.Residence
