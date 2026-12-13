import BoGlobal.Sub
import BoGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Bolivia 2025: IVA (5111) and ICE / IEHD (5121)

Source: Ley N° 843, Texto Ordenado, Complementado y Actualizado al 30 de septiembre de 2023 (SIN,
`world/B12-latin-america/bo/src/l843_0923.txt`; the newest consolidation reached; 2024-2025 amendments not checked:
grade B).
* **art. 15**: "La alícuota general única del impuesto será del 13% (trece por ciento)". **art. 5**: the base is the
  price "consignado en la factura"; the tax is inside the invoiced price ("cuya carga tributaria es trasladada al
  comprador dentro del precio de venta", Disposiciones Relacionadas to the IVA title): the IVA in a consumer amount is
  13 % of it, and on a supply invoiced at `net` before tax it is 13/87 of `net`.
* **art. 14**: diplomatic/traveller exemptions in the original family; other statutory exemptions need their own conditions. The owner 2026 hydrocarbon-import correction below does not certify full exemption coverage.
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
  if s.good == .cigarettes && [BoGlobal.BoSub.«blackTobacco», BoGlobal.BoSub.«blondTobacco»].contains (BoGlobal.BoSub.ofText x.sub) then
    some (divR .down (pos s.quantity * (if BoGlobal.BoSub.ofText x.sub == BoGlobal.BoSub.«blackTobacco» then 8530 else 16022)) 100000000)
  else
    let rates : Option (Int × Int) :=
      if s.good == .beer && BoGlobal.BoSub.ofText x.sub == BoGlobal.BoSub.«maltBeerStatutoryValue» && s.abvBp >= 50 then some (430, 100)
      else if s.good == .wine && BoGlobal.BoSub.ofText x.sub == BoGlobal.BoSub.«stillGrapeWine» then some (394, 0)
      else if s.good == .wine && BoGlobal.BoSub.ofText x.sub == BoGlobal.BoSub.«sparklingStatutoryValue» then some (394, 500)
      else if s.good == .spirits && BoGlobal.BoSub.ofText x.sub == BoGlobal.BoSub.«whiskyStatutoryValue» then some (1649, 1000)
      else if s.good == .spirits && BoGlobal.BoSub.ofText x.sub == BoGlobal.BoSub.«singaniStatutoryValue» then some (394, 500)
      else if s.good == .spirits && BoGlobal.BoSub.ofText x.sub == BoGlobal.BoSub.«vodkaStatutoryValue» then some (394, 1000)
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

/- Owner BO, generated from HYDRO_INPUTS.json.
2026: Ley1613art9, carried by Ley1705additional3; DS5533art2 and Annex,
Gaceta1998 dated30January2026, official Aduana PDF SHA256
63d83a0f3278927d85db87205c896e2fb008b337f53ffac6da05ff474db0a6c9.
"Esta exenta del pago del IVA, la importacion ... para las subpartidas
arancelarias establecidas en el Anexo". Codes and original descriptions are
in HYDRO_IVA_FIX_LAW.md. An import-origin flag is not a customs transaction.
boAtImportation is the specific exception event; hs is the declared complete
NANDINA code, not a guessed tariff classification. 2025 Annex unread: unchanged. -/
/-- Reuse the canonical tariff-code field and normalizer, requiring complete Annex codes. -/
def hydroHs (g : CanonGlobal) (i : Nat) : Option String :=
  let raw := (TaxKernel.K.«consumption».arr g.raw).getD i Lean.Json.null
  match raw.getObjVal? TaxKernel.K.«hs».name with
  | .ok (.str code) => hsNormalize code
  | _ => none

def hydroCode (s : Spend) (code : Option String) : Bool :=
  match code with
  | some h =>
    (s.good == .other && h == "2709000000") ||
    ((s.good == .petrol || s.good == .other) &&
      ["2710121310", "2710121320", "2710121330", "2710121340"].contains h) ||
    ((s.good == .diesel || s.good == .other) && h == "2710192100")
  | none => false

def hydroCandidate (s : Spend) (x : SpendX) (code : Option String) : Bool :=
  s.good == .petrol || s.good == .diesel ||
    (code.any fun h => h.startsWith "2709" || h.startsWith "27101213" || h.startsWith "27101921") ||
    (s.good == .other && BoGlobal.BoSub.ofText x.sub == BoGlobal.BoSub.«crudePetroleum»)

/-- A full valid 2026 date; the source publication boundary is 30 January. -/
def hydroDateKnown (date : String) : Bool :=
  match date.splitOn "-" with
  | [ys, ms, ds] =>
    match ms.toNat?, ds.toNat? with
    | some mon, some day =>
      ys == "2026" && ms.length == 2 && ds.length == 2 &&
        mon >= 1 && mon <= 12 && day >= 1 &&
        day <= ([31,28,31,30,31,30,31,31,30,31,30,31].getD (mon-1) 0) &&
        (mon > 1 || day >= 30)
    | _, _ => false
  | _ => false

/-- Origin identifies goods, not whether the current transaction is at customs. -/
def hydroForeignOrigin (raw : Lean.Json) : Bool :=
  match raw.getObjVal? TaxKernel.K.«origin».name with
  | .error _ | .ok .null => false
  | .ok (.str o) => !(["", "domestic", "BO", "BOL", "bo", "bol"].contains o)
  | _ => true

/-- some true is the specific BO customs import event; origin alone leaves it unknown. -/
def hydroImportEvent (g : CanonGlobal) (x : SpendX) (i : Nat) : Option Bool :=
  let raw := (TaxKernel.K.«consumption».arr g.raw).getD i Lean.Json.null
  match raw.getObjVal? TaxKernel.K.«boAtImportation».name with
  | .ok (.bool b) => some b
  | .error _ | .ok .null =>
    if hydroForeignOrigin raw then none else
      match raw.getObjVal? TaxKernel.K.«imported».name with
      | .error _ | .ok .null => if x.imported then none else some false
      | .ok (.bool b) => if b then none else some false
      | _ => none
  | _ => none

/-- An explicit false or malformed import marker contradicts the declared import event. -/
def hydroOriginReadable (g : CanonGlobal) (i : Nat) : Bool :=
  let raw := (TaxKernel.K.«consumption».arr g.raw).getD i Lean.Json.null
  match raw.getObjVal? TaxKernel.K.«imported».name with
  | .error _ | .ok .null | .ok (.bool true) => true
  | _ => false

/-- Known taxable basket amount, including zero for the particular statutory exemption. -/
def vatBasketAmount (g : CanonGlobal) (s : Spend) (x : SpendX) (i : Nat) : Option Int :=
  let code := hydroHs g i
  if g.year != 2026 || (lineWhen none g).eventYear != 2026 || !hydroCandidate s x code then some s.amount
  else match hydroImportEvent g x i with
    | some false => some s.amount
    | some true =>
      if hydroCode s code && hydroDateKnown x.date.text && hydroOriginReadable g i then some 0 else none
    | none => none

def hydroNotes (g : CanonGlobal) : List String :=
  if g.year != 2026 || (lineWhen none g).eventYear != 2026 then [] else
    let rows := (consumptionX g).zipIdx.filterMap fun ((s, x), i) =>
      if (vatBasketAmount g s x i).isNone then
        some s!"5111 IVA: hydrocarbon basket line {i+1}: customs import event, complete DS5533 Annex hs code, import-marker consistency or valid date from 30 January 2026 not established; not computed (HYDRO_IVA_FIX_LAW.md)"
      else none
    let company := if g.companyOnly && g.consumption.isEmpty &&
        ((TaxKernel.K.«consumption».arr g.raw).toList.zipIdx.any fun (raw, i) =>
          hydroCandidate (parseSpend raw) (SpendX.ofJson raw) (hydroHs g i)) then
      ["5111 IVA: company-only hydrocarbon basket is not parsed by the shared input path; import IVA treatment not computed (HYDRO_IVA_FIX_LAW.md)"]
      else []
    rows ++ company

/-- Existing explicit producer-value categories declare a price before IVA and ICE.
Generic product classifications alone do not establish that price basis. -/
def producerValueRequested (x : SpendX) : Bool :=
  [BoGlobal.BoSub.«maltBeerStatutoryValue», BoGlobal.BoSub.«sparklingStatutoryValue», BoGlobal.BoSub.«whiskyStatutoryValue», BoGlobal.BoSub.«singaniStatutoryValue», BoGlobal.BoSub.«vodkaStatutoryValue»].contains (BoGlobal.BoSub.ofText x.sub)

def producerClassMatches (s : Spend) (x : SpendX) : Bool :=
  (s.good == .beer && BoGlobal.BoSub.ofText x.sub == BoGlobal.BoSub.«maltBeerStatutoryValue») ||
  (s.good == .wine && BoGlobal.BoSub.ofText x.sub == BoGlobal.BoSub.«sparklingStatutoryValue») ||
  (s.good == .spirits && [BoGlobal.BoSub.«whiskyStatutoryValue», BoGlobal.BoSub.«singaniStatutoryValue», BoGlobal.BoSub.«vodkaStatutoryValue»].contains (BoGlobal.BoSub.ofText x.sub))

/-- A declared local producer value cannot have a contradictory import/origin field. -/
def producerDomesticKnown (g : CanonGlobal) (x : SpendX) (i : Nat) : Bool :=
  let raw := (TaxKernel.K.«consumption».arr g.raw).getD i Lean.Json.null
  !x.imported && !hydroForeignOrigin raw &&
    match raw.getObjVal? TaxKernel.K.«imported».name with
    | .error _ | .ok .null | .ok (.bool false) => true
    | _ => false

/-- Ley843 arts5/15/84 and DS21530art5: separately invoiced ICE is outside IVA.
Only the existing declared 2025 domestic producer-value scope is priced.
2026 net-price reform commencement is unread; no 2025 gross-up is carried there. -/
def vatBasketLine (g : CanonGlobal) (s : Spend) (x : SpendX) (i : Nat) : Option (Int × Int) :=
  (vatBasketAmount g s x i).bind fun amount =>
    if producerValueRequested x then
      if g.year == 2025 && producerDomesticKnown g x i && producerClassMatches s x then
        some (amount, ivaOnNet amount)
      else none
    else some (amount, ivaIn amount)

def producerVatNotes (g : CanonGlobal) : List String :=
  if g.year != (lineWhen none g).eventYear then [] else
    let rows := (consumptionX g).zipIdx.filterMap fun ((s, x), i) =>
      if producerValueRequested x && (vatBasketLine g s x i).isNone then
        some s!"5111 IVA: declared net producer basket line {i+1}: domestic matching product class and verified 2025 price basis required; 2026 reform commencement/import valuation unresolved, not computed (PRODUCER_VAT_BASE_LAW.md)"
      else none
    let company := if g.companyOnly && g.consumption.isEmpty &&
        ((TaxKernel.K.«consumption».arr g.raw).toList.any fun raw => producerValueRequested (SpendX.ofJson raw)) then
      ["5111 IVA: company-only declared producer-value basket is not parsed by the shared input path; not computed (PRODUCER_VAT_BASE_LAW.md)"]
      else []
    rows ++ company

def vatF : Family :=
  { name := "5111 IVA", covers := [.vat],
    run := fun _ g _ =>
      (let known := (consumptionX g).zipIdx.filterMap fun ((s, x), i) => vatBasketLine g s x i
       if known.isEmpty then [] else
        [charge .vat "Impuesto al Valor Agregado" (isum (known.map (·.1))) id
          (fun _ => isum (known.map (·.2))) (eventTag := some .basket) (bearer := .consumer)
          (statute := "Ley 843 art. 5, 15 (13 % inside the price), art. 14" ++
            (if (consumptionX g).any fun (_, x) => producerValueRequested x then
              "; Ley843art84 and DS21530art5: separately invoiced ICE excluded; declared 2025 domestic net producer value uses 13/87, 2026/import/contradictory scope uncomputed (PRODUCER_VAT_BASE_LAW.md)" else "") ++
            (if g.year == 2026 && ((consumptionX g).zipIdx.any fun ((s, x), i) =>
              hydroCandidate s x (hydroHs g i) && hydroImportEvent g x i != some false) then
                "; 2026 Ley1613art9/Ley1705additional3; DS5533art2 and Annex, Gaceta1998 30Jan2026: declared customs hydrocarbon imports exempt; unknown lines uncomputed (HYDRO_IVA_FIX_LAW.md)"
             else ""))])
      ++ (if g.entity == .company && !g.company.sales.isEmpty then
        [charge .vat "Impuesto al Valor Agregado" (isum (g.company.sales.map (·.net))) id
          (fun _ => isum (g.company.sales.map fun s => if s.exported then 0 else ivaOnNet s.net)
                    - isum (g.company.inputs.map fun s => ivaOnNet s.net))
          (eventTag := some .supplies) (bearer := .consumer) (statute := "Ley 843 art. 7, 8 (débito − crédito fiscal), 15")] else []) }

def families : List Family := [vatF, exciseF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when ((consumptionX g).any fun (s, x) => [Good.cigarettes, .beer, .wine, .spirits, .nonAlcoholic].contains s.good && !(g.year == 2025 && (classifiedIce2025 s x).isSome)) "ICE: the2025 RND102400000037 tariff is read; this line lacks a supported2025 domestic product class and statutory base, or is outside the verified year"
  ++ when (g.consumption.any fun s => s.good == .petrol || s.good == .diesel) "IEHD (Ley 843 Título IX): rates set by supreme decree up to Bs3.50/l; not read; not charged"
  ++ when (g.consumption.any (·.good == .tobaccoOther)) "ICE 50 % base taken as the consumer price net of IVA and of the ICE itself (ICE base: the producer's sale price)"
  ++ hydroNotes g
  ++ producerVatNotes g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ivaIn 1000 == 130
#guard ivaOnNet 870 == 130
#guard (lines.head!).duty { good := .tobaccoOther, amount := 1725 } == 500

-- provenance: statute (Ley 843 art. 15 "13% (trece por ciento)"; 123457*1300/10000 = 16049.41 -> 16049 floor)
#guard ivaIn 123457 == 16049
-- provenance: statute (Ley 843 art. 15, 13 % on the price net of IVA: 123457*1300/8700 = 18447.6 -> 18447 floor)
#guard ivaOnNet 123457 == 18447
-- provenance: statute (Ley 843 Anexo Tabla 1 demás tabacos "Alícuota porcentual 50%": net of IVA 123457*10000/11494 = 107409; net of ICE 107409*10000/15000 = 71606; 50 % = 35803)
#guard (lines.head!).duty { good := .tobaccoOther, amount := 123457 } == 35803

end BoGlobal.Consumption
