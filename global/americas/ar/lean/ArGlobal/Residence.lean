import TaxKernel.Global
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# AR: a non-resident adult (`household.adults[0].resident = false`), 2025 and 2026 keys (G-gfr2b-AR)

The model computes every household as resident (personal deductions, the art. 94 scale, the art. 26 (h) exemption).
A non-resident individual is a "beneficiario del exterior" and the Ley de Impuesto a las Ganancias (texto ordenado
Decreto 824/2019, as amended to Ley 27.802 of 6 March 2026; held `americas/ar/law/lig_actualizado.txt`, read
2026-11-30) charges otherwise:
* Art. 102: "Cuando se paguen beneficios netos de cualquier categoría a sociedades, empresas o cualquier otro
  beneficiario del exterior —con excepción de los dividendos ...— corresponde que quien los pague retenga e ingrese ...
  con carácter de pago único y definitivo, el TREINTA Y CINCO POR CIENTO (35 %) de tales beneficios."
* Art. 104: the net income is presumed "sin admitirse prueba en contrario": (e) "El SETENTA POR CIENTO (70 %) de las
  sumas pagadas por sueldos, honorarios y otras retribuciones a personas que actúen transitoriamente en el país ...
  cuando para cumplir sus funciones no permanezcan en el país por un período superior a SEIS (6) meses en el año
  fiscal" (pay: 24.5 % of the gross, no deductions); (g) "El SESENTA POR CIENTO (60 %) de las sumas pagadas en concepto
  de alquileres o arrendamientos de inmuebles ubicados en el país" (rent: 21 % of the gross); (c) 2: 100 % of interest
  on loans from a creditor that is not a bank (35 %).
* Art. 26 (h): interest on deposits in institutions under Ley 21.526 is exempt, with no exclusion of beneficiarios del
  exterior (the exclusion of art. 26 (j), "Esta exención no será de aplicación para beneficiarios del exterior", is
  not repeated there): bank interest stays untaxed.
* Art. 97: dividends of "personas humanas y sucesiones indivisas" at 7 %, withheld, for non-residents as for residents
  (art. 102 excludes dividends from the 35 %).

Scope (anything else is computed as before): one adult stated non-resident (`resident` or `taxResident` false), no children, wages and the household's
dividends, interest and rent (aggregates or `incomes` records of those kinds) only, no self-employment, pension,
capital gains, disposals, charitable or pension contributions; a record paid from abroad (`foreign`, or
`payerResident: false`) is not Argentine-source and is not charged. The stay is taken as at most six months in the
fiscal year (art. 104 (e)); a longer stay without residence would fall under art. 104 (i) (90 %), not entered. Interest
is deposit interest when the payer is a bank or not named. The resident income tax lines (1100) are reversed in one
line and the non-resident charges added; social security is unchanged.
-/

namespace ArGlobal.Residence
open TaxKernel TaxKernel.Global Lean

def adult0 (hh : Json) : Json := (TaxKernel.K.«adults».arr hh).toList.getD 0 Json.null

def nonResAdult (hh : Json) : Bool :=
  (TaxKernel.K.«adults».arr hh).size == 1 &&
    (!(TaxKernel.K.«resident».bool (adult0 hh) true) || !(TaxKernel.K.«taxResident».bool (adult0 hh) true))

def incomeRecs (g : CanonGlobal) : Array Json :=
  if (TaxKernel.K.«incomes».arr g.raw).size > 0 then TaxKernel.K.«incomes».arr g.raw else TaxKernel.K.«incomes».arr g.household.raw

def kindOf (j : Json) : String :=
  match TaxKernel.K.«kind».str j with
  | "dividends" => "dividend" | "rentalIncome" => "rent" | s => s

def foreignRec (j : Json) : Bool := TaxKernel.K.«foreign».bool j false || !(TaxKernel.K.«payerResident».bool j true)

def payerFacts (g : CanonGlobal) (k : String) : Json :=
  match g.raw.getObjVal? TaxKernel.K.«incomePayers».name with
  | .ok o => (match o.getObjVal? k with | .ok f => f | _ => Json.null)
  | _ => Json.null

def inScope (g : CanonGlobal) : Bool :=
  let h := g.household.raw
  let a := adult0 h
  g.entity == .household && nonResAdult h && (TaxKernel.K.«children».arr h).size == 0 &&
    TaxKernel.K.«selfEmployment».int a == 0 && TaxKernel.K.«pension».int a == 0 && g.household.capitalGains == 0 &&
    TaxKernel.K.«charitable».int h == 0 && TaxKernel.K.«pensionContributions».int h == 0 && g.disposals.isEmpty &&
    (incomeRecs g).all (fun j => ["dividend", "interest", "rent"].contains (kindOf j))

/-- Argentine-source (dividends, interest other than deposit interest, rent). -/
def amounts (g : CanonGlobal) : Int × Int × Int :=
  let h := g.household
  let ip := payerFacts g "interest"
  let pIA := TaxKernel.K.«payer».str ip
  let rs := (incomeRecs g).toList.filter (fun j => !foreignRec j)
  let sumK := fun (k : String) (keep : Json → Bool) =>
    isum ((rs.filter (fun j => kindOf j == k && keep j)).map (fun j => pos (TaxKernel.K.«amount».int j)))
  ((if foreignRec (payerFacts g "dividends") then 0 else pos h.dividends) + sumK "dividend" (fun _ => true),
   (if foreignRec ip || pIA == "" || pIA == "bank" then 0 else pos h.interest) +
     sumK "interest" (fun j => let p := TaxKernel.K.«payer».str j; !(p == "" || p == "bank")),
   pos h.rentalIncome + sumK "rent" (fun _ => true))

def pct (bp x : Int) : Int := divR .halfUp (bp * x) BP

def nrCharges (g : CanonGlobal) : List Charge :=
  let w := pos (TaxKernel.K.«wages».int (adult0 g.household.raw))
  let (d, i, r) := amounts g
  [flatCharge .pit "Retención beneficiario del exterior: sueldos (35 % sobre el 70 % presumido)" (pct 3500 (pct 7000 w))
     (base := w) (statute := "Ley de Impuesto a las Ganancias arts. 102, 104 inc. e)"),
   flatCharge .pit "Retención beneficiario del exterior: alquileres de inmuebles (35 % sobre el 60 % presumido)" (pct 3500 (pct 6000 r))
     (base := r) (statute := "Ley de Impuesto a las Ganancias arts. 102, 104 inc. g)"),
   flatCharge .pit "Retención beneficiario del exterior: intereses no bancarios (35 % sobre el 100 %)" (pct 3500 i)
     (base := i) (statute := "Ley de Impuesto a las Ganancias arts. 102, 104 inc. c) ap. 2; art. 26 inc. h) (depósitos exentos)"),
   flatCharge .pit "Impuesto cedular sobre dividendos (7 %), beneficiario del exterior" (pct 700 d)
     (base := d) (statute := "Ley de Impuesto a las Ganancias art. 97; art. 102 (dividendos excluidos)")]

def family : TaxKernel.Global.Family :=
  { name := "beneficiario del exterior (Ley de Impuesto a las Ganancias arts. 97, 102, 104)", covers := [],
    run := fun _ g prev =>
      if !inScope g then [] else
      let resIT := isum ((prev.filter (·.oecd == .pit)).map (·.due))
      [flatCharge .pit "Impuesto calculado como residente, no aplicable a un beneficiario del exterior" (-resIT)
         (statute := "Ley de Impuesto a las Ganancias arts. 102, 104")] ++ nrCharges g }

def withNR (m : GlobalModel) : GlobalModel := { m with families := m.families ++ [family] }

def dated (d : DatedModel) : DatedModel := { d with base := withNR d.base, years := d.years.map withNR }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard pct 3500 (pct 7000 1000) == 245

end ArGlobal.Residence
