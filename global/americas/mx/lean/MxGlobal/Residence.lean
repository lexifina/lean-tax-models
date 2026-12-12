import TaxKernel.Global
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# MX: a non-resident adult (`household.adults[0].resident = false`), tax years from 2025 (G-gfr2-MX)

The model computes every household under Título IV (residents). A residente en el extranjero without a permanent
establishment is taxed under Título V of the Ley del Impuesto sobre la Renta (Cámara de Diputados text, última
reforma DOF 01-04-2024, held as `exchange/law/MX/LISR.pdf`; later amendments to these articles not checked),
on the gross amount, with no deductions, by final withholding or declaration:
* art. 154 (salarios, servicio prestado en el país): "I. Se estará exento por los primeros $125,900.00 obtenidos en el
  año de calendario ... II. Se aplicará la tasa del 15% ... que no sean superiores a $1,000,000.00. III. Se aplicará la
  tasa del 30% a los ingresos percibidos en el año de calendario de que se trate que excedan de $1,000,000.00."
* art. 158 (inmuebles ubicados en el país): "el impuesto se determinará aplicando la tasa del 25% sobre el ingreso
  obtenido, sin deducción alguna".
* art. 164, fracción I (dividendos de personas morales residentes): "deberán retener el impuesto que se obtenga de
  aplicar la tasa del 10% sobre dichos dividendos o utilidades ... El impuesto pagado tendrá el carácter de definitivo."
* art. 166, fracción IV, a): 21 % on interest "pagados por instituciones de crédito a residentes en el extranjero"
  (interest paid by a bank, or with no payer named: the aggregate's default); fracción V: other interest at the
  maximum rate of the art. 152 tarifa (35 %).
* Rounding: Código Fiscal de la Federación art. 20 (up to 50 centavos down, 51 to 99 up).

Scope (anything else is computed as before): one adult stated non-resident, no children, wages and the household's
dividends, interest and rent (aggregates or `incomes` records of those kinds) only, no self-employment, pension,
capital gains, disposals, charitable or pension contributions; income paid from abroad (`foreign`, or
`payerResident: false`) has no Mexican source and is not charged. The resident income tax lines (1100) the model
computed are reversed in one line and the Título V charges added; IMSS contributions and the state payroll tax are
unchanged (they follow the employment in Mexico, not residence).
-/

namespace MxGlobal.Residence
open TaxKernel TaxKernel.Global Lean

def adult0 (hh : Json) : Json := (TaxKernel.K.«adults».arr hh).toList.getD 0 Json.null

def nonResAdult (hh : Json) : Bool :=
  (TaxKernel.K.«adults».arr hh).size == 1 && !(TaxKernel.K.«resident».bool (adult0 hh) true)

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

def bankPayer (p : String) : Bool := p == "" || p == "bank"

/-- (dividends, bank interest, other interest, rent) with a Mexican source. -/
def amounts (g : CanonGlobal) : Int × Int × Int × Int :=
  let h := g.household
  let rs := (incomeRecs g).toList.filter (fun j => !foreignRec j)
  let sumK := fun (k : String) (keep : Json → Bool) =>
    isum ((rs.filter (fun j => kindOf j == k && keep j)).map (fun j => pos (TaxKernel.K.«amount».int j)))
  let ip := payerFacts g "interest"
  let iA := if foreignRec ip then 0 else pos h.interest
  ((if foreignRec (payerFacts g "dividends") then 0 else pos h.dividends) + sumK "dividend" (fun _ => true),
   (if bankPayer (TaxKernel.K.«payer».str ip) then iA else 0) + sumK "interest" (fun j => bankPayer (TaxKernel.K.«payer».str j)),
   (if bankPayer (TaxKernel.K.«payer».str ip) then 0 else iA) + sumK "interest" (fun j => !bankPayer (TaxKernel.K.«payer».str j)),
   pos h.rentalIncome + sumK "rent" (fun _ => true))

/-- `bp` basis points of `x`, rounded as CFF art. 20 (up to 50 centavos down, from 51 up). -/
def rate (bp x : Int) : Int :=
  let n := bp * pos x
  let q := n / 10000
  if (n - q * 10000) * 100 > 50 * 10000 then q + 1 else q

/-- art. 154: exempt to 125,900; 15 % to 1,000,000; 30 % above. -/
def wageTax (w : Int) : Int :=
  rate 1500 (min (pos w) 1000000 - 125900) + rate 3000 (pos w - 1000000)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard wageTax 219608 = 14056 ∧ wageTax 100000 = 0 ∧ wageTax 1100000 = 131115 + 30000

def nrCharges (g : CanonGlobal) : List Charge :=
  let w := pos (TaxKernel.K.«wages».int (adult0 g.household.raw))
  let (d, ib, io, r) := amounts g
  [flatCharge .pit "ISR residentes en el extranjero: salarios (art. 154)" (wageTax w) (base := w)
     (statute := "LISR art. 154 fracciones I-III"),
   flatCharge .pit "ISR residentes en el extranjero: dividendos 10 % (art. 164, fracción I)" (rate 1000 d) (base := d)
     (statute := "LISR art. 164 fracción I"),
   flatCharge .pit "ISR residentes en el extranjero: intereses (art. 166, fracciones IV a) 21 %, V 35 %)"
     (rate 2100 ib + rate 3500 io) (base := ib + io) (statute := "LISR art. 166 fracciones IV inciso a), V; art. 152"),
   flatCharge .pit "ISR residentes en el extranjero: arrendamiento de inmuebles 25 % (art. 158)" (rate 2500 r) (base := r)
     (statute := "LISR art. 158 tercer párrafo")]

def family (y : Nat) : Family :=
  { name := "residente en el extranjero (LISR Título V)", covers := [],
    run := fun _ g prev =>
      if y < 2025 || !inScope g then [] else
      let resIT := isum ((prev.filter (·.oecd == .pit)).map (·.due))
      [flatCharge .pit "ISR calculado como residente (Título IV), no aplicable a un residente en el extranjero" (-resIT)
         (statute := "LISR arts. 1 fracción III, 153")] ++ nrCharges g }

def withNR (m : GlobalModel) : GlobalModel :=
  { m with families := m.families ++ [family (m.year.toNat?.getD 2025)] }

def dated (d : DatedModel) : DatedModel := { d with base := withNR d.base, years := d.years.map withNR }

end MxGlobal.Residence
