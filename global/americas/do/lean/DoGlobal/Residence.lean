import TaxKernel.Global
import TaxKernel.Global2

/-!
# DO: a non-resident adult (`resident: false` or `taxResident: false`), 2025 and 2026 keys (G-gfr2c-DO)

The model computed a non-resident's Dominican-source income as a resident's: the art. 296 scale with its exempt band
on wages and rent. `resident: false` changed nothing. The Código Tributario, Título II (held
read 2026-11-30):
* art. 296: the progressive scale is for "Las personas naturales residentes o domiciliadas en el país";
* art. 305 (Ley 253-12): "quienes paguen o acrediten en cuenta rentas gravadas de fuente dominicana a personas físicas,
  jurídicas o entidades no residentes o no domiciliadas en el país, deberán retener e ingresar a la Administración, con
  carácter de pago único y definitivo del impuesto, la misma tasa establecida en el artículo 297"; the gross is taken
  as the net subject to withholding; art. 297 Párrafo II ii): 27 % from fiscal 2015 (Ley 30-26 art. 20 keeps art. 305
  at the art. 297 rate, 27 %, for 2026: see Y2026/Corporate.lean);
* art. 306: interest of Dominican source paid to a non-resident: 10 %, pago único y definitivo;
* art. 308: dividends paid to residents or non-residents: 10 %, pago único y definitivo (unchanged).

Scope (anything else is computed as before): one adult stated non-resident, no children, wages and the household's
dividends, interest and rent (aggregates or `incomes` records of those kinds) only, no self-employment, pension,
capital gains, disposals, charitable or pension contributions; a record paid from abroad is not Dominican-source and is
not charged. The resident income tax lines (1100) are reversed in one line and the non-resident charges added; the
TSS contributions are unchanged.
-/

namespace DoGlobal.Residence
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
  isum (((incomeRecs g).toList.filter (fun j => kindOf j == k && !foreignRec j)).map (fun j => pos (intField j "amount")))

def inScope (g : CanonGlobal) : Bool :=
  let h := g.household.raw
  let a := adult0 h
  g.entity == .household && nonResAdult h && (arrField h "children").size == 0 &&
    intField a "selfEmployment" == 0 && intField a "pension" == 0 && g.household.capitalGains == 0 &&
    intField h "charitable" == 0 && intField h "pensionContributions" == 0 && g.disposals.isEmpty &&
    (incomeRecs g).all (fun j => ["dividend", "interest", "rent"].contains (kindOf j))

def nrCharges (g : CanonGlobal) : List Charge :=
  let w := pos (intField (adult0 g.household.raw) "wages")
  let r := pos g.household.rentalIncome + sumK g "rent"
  let i := pos g.household.interest + sumK g "interest"
  let d := pos g.household.dividends + sumK g "dividend"
  [flatCharge .pit "Impuesto sobre la renta de no residentes: salarios y alquileres (27 %, pago único y definitivo)"
     (divR .down (2700 * (w + r)) BP) (base := w + r)
     (statute := "Código Tributario arts. 296, 297 Párrafo II ii), 305 (Ley 253-12; 2026: Ley 30-26 art. 20, 27 %)"),
   flatCharge .pit "Retención sobre intereses pagados a no residentes (10 %, pago único y definitivo)"
     (divR .down (1000 * i) BP) (base := i) (statute := "Código Tributario art. 306 (Ley 253-12)"),
   flatCharge .pit "Retención sobre dividendos (10 %, pago único y definitivo)"
     (divR .down (1000 * d) BP) (base := d) (statute := "Código Tributario art. 308 (Ley 253-12)")]

def family : TaxKernel.Global.Family :=
  { name := "non-resident individual (Código Tributario arts. 305, 306, 308)", covers := [],
    run := fun _ g prev =>
      if !inScope g then [] else
      let resIT := isum ((prev.filter (·.oecd == .pit)).map (·.due))
      flatCharge .pit "Impuesto sobre la renta de residentes (art. 296), no aplicable a un no residente" (-resIT)
         (statute := "Código Tributario arts. 296, 305") :: nrCharges g }

def withNR (m : GlobalModel) : GlobalModel := { m with families := m.families ++ [family] }

def dated (d : DatedModel) : DatedModel := { d with base := withNR d.base, years := d.years.map withNR }

end DoGlobal.Residence
