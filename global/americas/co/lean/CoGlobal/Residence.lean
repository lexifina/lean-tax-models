import TaxKernel.Global
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# CO: a foreign non-resident adult (`resident: false` or `taxResident: false`), 2025 and 2026 keys (G-gfr2c-CO)

The model taxed a non-resident's Colombian income as a resident's (art. 241 scale, art. 206 num. 10 and art. 336
exemptions, cedular dividends); `resident: false` changed nothing. Estatuto Tributario (Secretaría del Senado text held
`americas/co/law/et/`, read 2026-11-30):
* art. 9: a non-resident is taxed only on Colombian-source income;
* art. 406 num. 2: whoever pays income taxable in Colombia to "Personas naturales extranjeras sin residencia en
  Colombia" must withhold; art. 408: "intereses, comisiones, honorarios, regalías, arrendamientos, compensaciones por
  servicios personales ... la tarifa de retención será del veinte por ciento (20%) del valor nominal del pago o abono en
  cuenta" (pay is a compensation for personal services, art. 103); art. 245: dividends paid to non-resident individuals
  20 %, withheld on the gross (par. 2);
* art. 592 num. 2: a foreign non-resident is not obliged to file "cuando la totalidad de sus ingresos hubieren estado
  sometidos a la retención en la fuente de que tratan los artículos 407 a 411"; art. 6: the tax of one not obliged to
  file "es el que resulte de sumar las retenciones en la fuente por todo concepto que deban aplicarse". So the tax is
  20 % of the gross pay, rent, interest and dividends (the art. 247 35 % on the net applies only to one who files).

Scope (anything else is computed as before): one adult stated non-resident and not stated a Colombian national
(`nationality: "CO"`: art. 592 num. 2 is for foreigners; such a person files under art. 247, not modelled), wages and
the household's dividends, interest and rent (aggregates or `incomes` records of those kinds, all paid from Colombia),
no self-employment, pension, capital gains, disposals, charitable or pension contributions. The resident income tax
lines (1100) are reversed in one line and the four withholdings charged; social security and payroll levies are
unchanged.
-/

namespace CoGlobal.Residence
open TaxKernel TaxKernel.Global Lean

def adult0 (hh : Json) : Json := (TaxKernel.K.«adults».arr hh).toList.getD 0 Json.null

/-- One adult, stated non-resident (`resident: false`, or `taxResident: false` as the CXX concept layer names it),
not stated a Colombian national. -/
def nonResForeign (hh : Json) : Bool :=
  (TaxKernel.K.«adults».arr hh).size == 1 &&
    (!(TaxKernel.K.«resident».bool (adult0 hh) true) || !(TaxKernel.K.«taxResident».bool (adult0 hh) true)) &&
    TaxKernel.K.«nationality».str (adult0 hh) != "CO"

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
  g.entity == .household && nonResForeign h &&
    TaxKernel.K.«selfEmployment».int a == 0 && TaxKernel.K.«pension».int a == 0 && g.household.capitalGains == 0 &&
    TaxKernel.K.«charitable».int h == 0 && TaxKernel.K.«pensionContributions».int h == 0 && g.disposals.isEmpty &&
    (incomeRecs g).all (fun j => ["dividend", "interest", "rent"].contains (kindOf j) && !foreignRec j)

def wht20 (tax : String) (x : Int) (statute : String) : Charge :=
  flatCharge .pit tax (divR .down (2000 * x) BP) (base := x) (statute := statute)

def family : TaxKernel.Global.Family :=
  { name := "foreign non-resident individual (ET arts. 6, 245, 406, 408, 592)", covers := [],
    run := fun _ g prev =>
      if !inScope g then [] else
      let w := pos (TaxKernel.K.«wages».int (adult0 g.household.raw))
      let r := pos g.household.rentalIncome + sumK g "rent"
      let i := pos g.household.interest + sumK g "interest"
      let d := pos g.household.dividends + sumK g "dividend"
      let resIT := isum ((prev.filter (·.oecd == .pit)).map (·.due))
      [flatCharge .pit "Impuesto de renta de residentes (arts. 241, 330-336), no aplicable a un extranjero sin residencia" (-resIT)
         (statute := "ET arts. 9, 592 num. 2, 6"),
       wht20 "Retención en la fuente a extranjero sin residencia: compensaciones por servicios personales (20 %)" w
         "ET arts. 6, 103, 406 num. 2, 408, 592 num. 2",
       wht20 "Retención en la fuente a extranjero sin residencia: arrendamientos (20 %)" r
         "ET arts. 6, 406 num. 2, 408, 592 num. 2",
       wht20 "Retención en la fuente a extranjero sin residencia: intereses (20 %)" i
         "ET arts. 6, 406 num. 2, 408, 592 num. 2",
       wht20 "Impuesto sobre dividendos de personas naturales sin residencia (20 %, retenido en la fuente)" d
         "ET arts. 245 (Ley 2277 de 2022 art. 4), 407, 592 num. 2, 6"] }

def withNR (m : GlobalModel) : GlobalModel := { m with families := m.families ++ [family] }

def dated (d : DatedModel) : DatedModel := { d with base := withNR d.base, years := d.years.map withNR }

end CoGlobal.Residence
