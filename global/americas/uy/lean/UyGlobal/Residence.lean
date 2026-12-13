import TaxKernel.Global
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# UY: a non-resident adult (`resident: false` or `taxResident: false`), 2025 and 2026 keys (G-gfr2c-UY)

The model taxed a non-resident's Uruguayan wages under the IRPF (Título 7: progressive scale, deductions, for
residents); `resident: false` changed nothing. A non-resident is liable to the IRNR instead (Texto Ordenado DGI 2024,
Título 8, held `americas/uy/law/todgi_t8_2024.txt`, read 2026-11-30):
* art. 1: the IRNR "gravará las rentas de fuente uruguaya, obtenidas por personas físicas y otras entidades, no
  residentes en la República"; art. 6 B): rendimientos del trabajo;
* art. 13 A): for rendimientos del trabajo the taxable amount is "el total de los ingresos de fuente uruguaya";
* art. 18 B): "Restantes Rentas 12%".
Capital income (rent, interest, dividends) is computed under the IRNR on the IRPF base (art. 13 B)) at the same rates
(art. 18: dividends 7 %, other interest 12 %, rest 12 %) as the IRPF Category I lines the model already charges, so
those lines are left as they are.

Scope (anything else is computed as before): one adult stated non-resident, no children, wages, no
self-employment or pension. The IRPF Category II lines (`incomeTax`, `localIncomeTax`) are reversed in one line and
12 % of the gross wages charged; the BPS and FONASA contributions are unchanged.
-/

namespace UyGlobal.Residence
open TaxKernel TaxKernel.Global Lean

def adult0 (hh : Json) : Json := (TaxKernel.K.«adults».arr hh).toList.getD 0 Json.null

/-- One adult, stated non-resident (`resident: false`, or `taxResident: false` as the CXX concept layer names it). -/
def nonResAdult (hh : Json) : Bool :=
  (TaxKernel.K.«adults».arr hh).size == 1 &&
    (!(TaxKernel.K.«resident».bool (adult0 hh) true) || !(TaxKernel.K.«taxResident».bool (adult0 hh) true))

def inScope (g : CanonGlobal) : Bool :=
  let h := g.household.raw
  let a := adult0 h
  g.entity == .household && nonResAdult h && (TaxKernel.K.«children».arr h).size == 0 &&
    TaxKernel.K.«selfEmployment».int a == 0 && TaxKernel.K.«pension».int a == 0 && TaxKernel.K.«wages».int a > 0

def family : TaxKernel.Global.Family :=
  { name := "non-resident individual: IRNR on wages (Texto Ordenado Título 8 arts. 1, 6, 13, 18)", covers := [],
    run := fun _ g prev =>
      if !inScope g then [] else
      let w := pos (TaxKernel.K.«wages».int (adult0 g.household.raw))
      let irpf2 := isum ((prev.filter (fun c => c.oecd == .pit && (c.isId legacyIncomeTaxId || c.isId legacyLocalIncomeTaxId))).map (·.due))
      [flatCharge .pit "IRPF Categoría II (residentes), no aplicable a un no residente" (-irpf2)
         (statute := "Texto Ordenado Título 7 (IRPF, residentes); Título 8 art. 1"),
       flatCharge .pit "IRNR: rendimientos del trabajo de fuente uruguaya (12 % del total de los ingresos)"
         (divR .down (1200 * w) BP) (base := w)
         (statute := "Texto Ordenado DGI 2024 Título 8 arts. 1, 6 B), 13 A), 18 B) (Ley 18.083; Ley 20.075 art. 487)")] }

def withNR (m : GlobalModel) : GlobalModel := { m with families := m.families ++ [family] }

def dated (d : DatedModel) : DatedModel := { d with base := withNR d.base, years := d.years.map withNR }

-- O6C pins (13 Dec 2026). T.O. 2024 Título 8 art. 18 (law/todgi_t8_2024.txt): «Restantes Rentas 12%».
-- provenance: statute (art. 18 B: 12 % of wages 1 234 567 = 148 148.04 -> 148 148; no IRPF to reverse when prev = [])
#guard ((family.run [] { id := "s", household := { id := "s", year := 2026, adults := [{ wages := 1234567 }], raw := Json.mkObj [("adults", Json.arr #[Json.mkObj [("wages", toJson (1234567:Int)), ("resident", Json.bool false)]])] } } []).map (·.due)) == [0, 148148]

end UyGlobal.Residence
