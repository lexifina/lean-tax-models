import TaxKernel.Global
import TaxKernel.Global2

/-!
# GT: a non-resident adult (`resident: false` or `taxResident: false`), 2025 and 2026 keys (G-gfr2c-GT)

The model taxed a non-resident's Guatemalan income as a resident's (Título III scale on pay, Título IV capital income);
`resident: false` changed nothing. Ley de Actualización Tributaria, Decreto 10-2012, Libro I (SAT text held
read 2026-11-30):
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

def adult0 (hh : Json) : Json := (arrField hh "adults").toList.getD 0 Json.null

/-- One adult, stated non-resident (`resident: false`, or `taxResident: false` as the CXX concept layer names it). -/
def nonResAdult (hh : Json) : Bool :=
  (arrField hh "adults").size == 1 &&
    (!(boolField (adult0 hh) "resident" true) || !(boolField (adult0 hh) "taxResident" true))

def incomeRecs (g : CanonGlobal) : Array Json :=
  if (arrField g.raw "incomes").size > 0 then arrField g.raw "incomes" else arrField g.household.raw "incomes"

def kindOf (j : Json) : String :=
  match strField j "kind" with
  | "dividends" => "dividend" | "rentalIncome" => "rent" | s => s

def foreignRec (j : Json) : Bool := boolField j "foreign" false || !(boolField j "payerResident" true)

def sumK (g : CanonGlobal) (k : String) : Int :=
  isum (((incomeRecs g).toList.filter (fun j => kindOf j == k)).map (fun j => pos (intField j "amount")))

def inScope (g : CanonGlobal) : Bool :=
  let h := g.household.raw
  let a := adult0 h
  g.entity == .household && nonResAdult h &&
    intField a "selfEmployment" == 0 && intField a "pension" == 0 && g.household.capitalGains == 0 &&
    intField h "charitable" == 0 && intField h "pensionContributions" == 0 && g.disposals.isEmpty &&
    (incomeRecs g).all (fun j => ["dividend", "interest", "rent"].contains (kindOf j) && !foreignRec j)

def nrc (tax : String) (bp x : Int) (statute : String) : Charge :=
  flatCharge .pit tax (divR .down (bp * x) BP) (base := x) (statute := statute)

def family : TaxKernel.Global.Family :=
  { name := "non-resident without permanent establishment (Decreto 10-2012 arts. 97-105)", covers := [],
    run := fun _ g prev =>
      if !inScope g then [] else
      let w := pos (intField (adult0 g.household.raw) "wages")
      let r := pos g.household.rentalIncome + sumK g "rent"
      let i := pos g.household.interest + sumK g "interest"
      let d := pos g.household.dividends + sumK g "dividend"
      let resIT := isum ((prev.filter (·.oecd == .pit)).map (·.due))
      [flatCharge .pit "ISR de residentes (Títulos III y IV, arts. 68, 85), no aplicable a un no residente" (-resIT)
         (statute := "Decreto 10-2012 Libro I arts. 68, 85, 97, 98"),
       nrc "ISR no residentes: sueldos y salarios (15 %, definitivo)" 1500 w "Decreto 10-2012 Libro I arts. 103, 104 num. 3 a), 105",
       nrc "ISR no residentes: intereses (10 %, definitivo)" 1000 i "Decreto 10-2012 Libro I arts. 103, 104 num. 2 a), 105",
       nrc "ISR no residentes: dividendos (5 %, definitivo)" 500 d "Decreto 10-2012 Libro I arts. 103, 104 num. 1 e), 105",
       nrc "ISR no residentes: otras rentas, arrendamientos (25 %, definitivo)" 2500 r "Decreto 10-2012 Libro I arts. 103, 104 num. 4, 105"] }

def withNR (m : GlobalModel) : GlobalModel := { m with families := m.families ++ [family] }

def dated (d : DatedModel) : DatedModel := { d with base := withNR d.base, years := d.years.map withNR }

end GtGlobal.Residence
