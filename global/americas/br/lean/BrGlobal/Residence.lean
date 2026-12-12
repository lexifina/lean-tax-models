import TaxKernel.Global
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# BR: a non-resident adult (`household.adults[0].resident = false`), 2025 and 2026 keys (G-gfr2-BR)

The model computes every household under the resident rules (tabela progressiva, 2026 reduction). A person resident
or domiciled abroad is taxed at source, on the gross amount, by final withholding (Planalto texts read 2026-11-30):
* Lei nº 9.779/1999 art. 7º (RIR/2018, Decreto nº 9.580/2018, art. 746): "Os rendimentos do trabalho, com ou sem
  vínculo empregatício, de aposentadoria, de pensão e os da prestação de serviços, pagos, creditados, entregues,
  empregados ou remetidos a residentes ou domiciliados no exterior, sujeitam-se à incidência do imposto de renda na
  fonte à alíquota de 25%".
* RIR/2018 art. 763 (Decreto-Lei nº 5.844/1943 art. 100; Lei nº 9.249/1995 art. 28): rents from real property in Brazil
  "à alíquota de quinze por cento".
* Lei nº 9.249/1995 art. 10 § 4º, as inserted by Lei nº 15.270/2025 (from 2026): "Os lucros ou dividendos pagos,
  creditados, entregues, empregados ou remetidos ao exterior ficarão sujeitos à incidência do imposto de renda na fonte
  à alíquota de 10%". The § 5º exception for results up to 2025 and the art. 10-A credit (an option needing the
  company's effective rate) are not applied: the line names neither. 2025 key: 0 %.
* RIR/2018 art. 873 (Lei nº 8.981/1995 art. 78): fixed-income interest of a non-resident follows "as mesmas normas de
  tributação ... previstas para os residentes" (exclusive taxation at source by term, Lei nº 11.033/2004 art. 1º),
  which this model does not compute for residents either: interest stays out, as for a resident.

Scope (anything else is computed as before): one adult stated non-resident, no children, wages and the household's
dividends, interest and rent (aggregates or `incomes` records of those kinds) only, no self-employment, pension,
capital gains, disposals, charitable or pension contributions; income paid from abroad (`foreign`, or
`payerResident: false`) is not Brazilian-source and is not charged. The resident income tax lines (1100) the model
computed are reversed in one line and the withholding charges added; INSS and employer charges are unchanged.
-/

namespace BrGlobal.Residence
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

/-- (dividends, rent) with a Brazilian source. -/
def amounts (g : CanonGlobal) : Int × Int :=
  let h := g.household
  let rs := (incomeRecs g).toList.filter (fun j => !foreignRec j)
  let sumK := fun (k : String) => isum ((rs.filter (fun j => kindOf j == k)).map (fun j => pos (TaxKernel.K.«amount».int j)))
  ((if foreignRec (payerFacts g "dividends") then 0 else pos h.dividends) + sumK "dividend",
   pos h.rentalIncome + sumK "rent")

def nrCharges (y : Nat) (g : CanonGlobal) : List Charge :=
  let w := pos (TaxKernel.K.«wages».int (adult0 g.household.raw))
  let (d, r) := amounts g
  let dRate : Int := if y ≥ 2026 then 10 else 0
  [flatCharge .pit "IRRF residente no exterior: rendimentos do trabalho 25 %" (w * 25 / 100) (base := w)
     (statute := "Lei nº 9.779/1999 art. 7º; RIR/2018 art. 746"),
   flatCharge .pit "IRRF residente no exterior: aluguéis de imóveis no País 15 %" (r * 15 / 100) (base := r)
     (statute := "RIR/2018 art. 763; Decreto-Lei nº 5.844/1943 art. 100; Lei nº 9.249/1995 art. 28"),
   flatCharge .pit s!"IRRF residente no exterior: lucros ou dividendos {dRate} %" (d * dRate / 100) (base := d)
     (statute := "Lei nº 9.249/1995 art. 10 § 4º (Lei nº 15.270/2025, from 2026)")]

def family (y : Nat) : Family :=
  { name := "residente ou domiciliado no exterior (IRRF)", covers := [],
    run := fun _ g prev =>
      if y < 2025 || !inScope g then [] else
      let resIT := isum ((prev.filter (·.oecd == .pit)).map (·.due))
      [flatCharge .pit "IRPF calculado como residente, não devido por residente no exterior" (-resIT)
         (statute := "Lei nº 9.779/1999 art. 7º; RIR/2018 arts. 746, 763, 873")] ++ nrCharges y g }

def withNR (m : GlobalModel) : GlobalModel :=
  { m with families := m.families ++ [family (m.year.toNat?.getD 2025)] }

def dated (d : DatedModel) : DatedModel := { d with base := withNR d.base, years := d.years.map withNR }

end BrGlobal.Residence
