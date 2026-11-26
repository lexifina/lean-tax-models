import BoGlobal.Pit
import TaxKernel.Global2

/-!
# Bolivia 2025: IVA (5111) and ICE / IEHD (5121)

Source: Ley N° 843, Texto Ordenado, Complementado y Actualizado al 30 de septiembre de 2023 (SIN,
the newest consolidation reached; 2024-2025 amendments not checked:
).
* **art. 15**: "La alícuota general única del impuesto será del 13% (trece por ciento)". **art. 5**: the base is the
  price "consignado en la factura"; the tax is inside the invoiced price ("cuya carga tributaria es trasladada al
  comprador dentro del precio de venta", Disposiciones Relacionadas to the IVA title): the IVA in a consumer amount is
  13 % of it, and on a supply invoiced at `net` before tax it is 13/87 of `net`.
* **art. 14**: exemptions are only imports by diplomats and travellers' bona fide goods: every basket good is taxed.
* **ICE, art. 79 and Anexo**: Tabla 1 "Los demás tabacos … 50%"; the specific rates (cigarettes Bs139 per 1.000 and
  the beverage table) "se actualizarán por la Administración Tributaria para cada gestión en base a la variación de la
  UFV" (RND, not read): unsupported. **IEHD** (Título IX): "una tasa máxima de Bs3.50 por litro", the rates set by
  decree: unsupported.
-/

namespace BoGlobal.Consumption
open TaxKernel TaxKernel.Global AmerCommon BoGlobal

def lines : List ExLine :=
  [{ good := .tobaccoOther, name := "Impuesto a los Consumos Específicos (demás tabacos)", advBp := 5000, vatBp := 1494, statute := "Ley 843 art. 79, Anexo Tabla 1 (50 %)" }]

/-- SIN RND102400000037, artUnico and2025table, issued19Dec2024;
https://www.impuestos.gob.bo/wp-content/uploads/2025/10/RND-102400000037.pdf .
Ley843 arts79,84,85: declared domestic net producer base excludes IVA and ICE;
specific and percentage components are added. Canonical quantities are mL or milli-sticks.
The explicit product types identify the tariff classifications in the published table. -/
def classifiedIce2025 (s : Spend) (x : SpendX) : Option Int :=
  if x.imported || s.amount < 0 then none else
  if s.good == .cigarettes && ["blackTobacco", "blondTobacco"].contains x.sub then
    some (divR .down (pos s.quantity * (if x.sub == "blackTobacco" then 8530 else 16022)) 100000000)
  else
    let rates : Option (Int × Int) :=
      if s.good == .beer && x.sub == "maltBeerStatutoryValue" && s.abvBp >= 50 then some (430, 100)
      else if s.good == .wine && x.sub == "stillGrapeWine" then some (394, 0)
      else if s.good == .wine && x.sub == "sparklingStatutoryValue" then some (394, 500)
      else if s.good == .spirits && x.sub == "whiskyStatutoryValue" then some (1649, 1000)
      else if s.good == .spirits && x.sub == "singaniStatutoryValue" then some (394, 500)
      else if s.good == .spirits && x.sub == "vodkaStatutoryValue" then some (394, 1000)
      else none
    rates.map fun (specificCents, percentBp) =>
      divR .down (pos s.quantity * specificCents + s.amount * percentBp * 10) 100000

def exciseF : Family :=
  { name := "5121 excises", covers := [.excise],
    run := fun _ g _ => (consumptionX g).flatMap fun (s, x) =>
      match (if g.year == 2025 then classifiedIce2025 s x else none) with
      | some due => [charge .excise "ICE (clasificacion y base declaradas)" s.amount id
          (fun _ => due) (bearer := .consumer)
          (statute := "Ley843arts79,84,85; SINRND102400000037artUnico2025table; https://www.impuestos.gob.bo/wp-content/uploads/2025/10/RND-102400000037.pdf")]
      | none => exciseCharges lines [s] }

/-- 13 % of the tax-inclusive price (art. 5, 15). -/
def ivaIn (amount : Int) : Int := divR .down (1300 * pos amount) BP
/-- 13 % of a price whose net-of-tax part is `net`: 13/87 of `net`. -/
def ivaOnNet (net : Int) : Int := divR .down (1300 * pos net) 8700

def vatF : Family :=
  { name := "5111 IVA", covers := [.vat],
    run := fun _ g _ =>
      (if g.consumption.isEmpty then [] else
        [charge .vat "Impuesto al Valor Agregado" (isum (g.consumption.map (·.amount))) id
          (fun _ => isum (g.consumption.map fun s => ivaIn s.amount)) (event := "basket") (bearer := .consumer)
          (statute := "Ley 843 art. 5, 15 (13 % inside the price), art. 14")])
      ++ (if g.entity == .company && !g.company.sales.isEmpty then
        [charge .vat "Impuesto al Valor Agregado" (isum (g.company.sales.map (·.net))) id
          (fun _ => isum (g.company.sales.map fun s => if s.exported then 0 else ivaOnNet s.net)
                    - isum (g.company.inputs.map fun s => ivaOnNet s.net))
          (event := "supplies") (bearer := .consumer) (statute := "Ley 843 art. 7, 8 (débito − crédito fiscal), 15")] else []) }

def families : List Family := [vatF, exciseF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when ((consumptionX g).any fun (s, x) => [Good.cigarettes, .beer, .wine, .spirits, .nonAlcoholic].contains s.good && !(g.year == 2025 && (classifiedIce2025 s x).isSome)) "ICE: the2025 RND102400000037 tariff is read; this line lacks a supported2025 domestic product class and statutory base, or is outside the verified year"
  ++ when (g.consumption.any fun s => s.good == .petrol || s.good == .diesel) "IEHD (Ley 843 Título IX): rates set by supreme decree up to Bs3.50/l; not read; not charged"
  ++ when (g.consumption.any (·.good == .tobaccoOther)) "ICE 50 % base taken as the consumer price net of IVA and of the ICE itself (ICE base: the producer's sale price)"

#guard ivaIn 1000 == 130
#guard ivaOnNet 870 == 130
#guard (lines.head!).duty { good := .tobaccoOther, amount := 1725 } == 500

end BoGlobal.Consumption
