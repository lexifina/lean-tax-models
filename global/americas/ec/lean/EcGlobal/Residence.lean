import TaxKernel.Global
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# EC: a non-resident adult (`resident: false` or `taxResident: false`), 2025 and 2026 keys (G-gfr2c-EC)

The model taxed a non-resident's Ecuadorian income on the art. 36 a) table with its exempt band; `resident: false`
changed nothing. Ley de Régimen Tributario Interno (SRI consolidation, fetched 2026-11-30 from sri.gob.ec, held
`GAPFIX/gfr2c/law/ec_lrti_sri_20261130.txt`):
* art. 36 b): "Los ingresos obtenidos por personas naturales que no tengan residencia en el país, por servicios
  ocasionalmente prestados en el Ecuador, satisfarán la tarifa única prevista para sociedades sobre la totalidad del
  ingreso percibido.";
* art. 39: "Los ingresos gravables de no residentes que no sean atribuibles a establecimientos permanentes, siempre
  que no tengan un porcentaje de retención específico establecido en la normativa tributaria vigente ... pagarán la
  tarifa general prevista para sociedades sobre dicho ingreso gravable." (25 %, art. 37), withheld at source;
* dividends distributed to non-residents: "se aplicará una tarifa del 10%" (art. 39.2 num. 4).
A term deposit of 180 days or more is exempt for residents and non-residents alike (art. 9 num. 15.1); the scan's
interest is not stated as such and is taken as taxable, as the model takes it for a resident.

Scope (anything else is computed as before): one adult stated non-resident, wages and the household's dividends,
interest and rent (aggregates or `incomes` records of those kinds, all paid from Ecuador), no self-employment,
pension, capital gains, disposals, charitable or pension contributions. The resident income tax lines (1100) are
reversed in one line; pay, rent and interest are charged 25 % of the gross and dividends 10 %; IESS is unchanged.
-/

namespace EcGlobal.Residence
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

def nrc (tax : String) (bp x : Int) (statute : String) : Charge :=
  flatCharge .pit tax (divR .down (bp * x) BP) (base := x) (statute := statute)

def family : TaxKernel.Global.Family :=
  { name := "non-resident individual (LRTI arts. 36 b), 39, 39.2)", covers := [],
    run := fun _ g prev =>
      if !inScope g then [] else
      let w := pos (TaxKernel.K.«wages».int (adult0 g.household.raw))
      let r := pos g.household.rentalIncome + sumK g "rent"
      let i := pos g.household.interest + sumK g "interest"
      let d := pos g.household.dividends + sumK g "dividend"
      let resIT := isum ((prev.filter (·.oecd == .pit)).map (·.due))
      [flatCharge .pit "Impuesto a la renta de residentes (art. 36 a) tabla), no aplicable a un no residente" (-resIT)
         (statute := "LRTI arts. 36 a), b), 39"),
       nrc "Impuesto a la renta de no residentes: ingresos del trabajo (25 % sobre la totalidad)" 2500 w "LRTI arts. 36 b), 37, 39",
       nrc "Impuesto a la renta de no residentes: arrendamientos (25 %)" 2500 r "LRTI arts. 37, 39",
       nrc "Impuesto a la renta de no residentes: intereses (25 %)" 2500 i "LRTI arts. 37, 39 (art. 9 num. 15.1 term deposits not stated)",
       nrc "Impuesto a la renta sobre dividendos distribuidos a no residentes (10 %)" 1000 d "LRTI art. 39.2 num. 4"] }

def withNR (m : GlobalModel) : GlobalModel := { m with families := m.families ++ [family] }

def dated (d : DatedModel) : DatedModel := { d with base := withNR d.base, years := d.years.map withNR }

end EcGlobal.Residence
