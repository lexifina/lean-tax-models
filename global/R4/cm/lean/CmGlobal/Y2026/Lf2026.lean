import CmGlobal.Model

/-!
# Cameroon 2026: taxe environnementale (CGI art. 228 septies-decies) and the TSR rate tiers (art. 225 ter)

Model fixes by opusA (30 Nov 2026) for the tax-code search's CM rows. Tax year
2026 only (wired into `CmGlobal.Y2026.plan`).

Source: Code Général des Impôts, édition 2026 (DGI, French text; impots.cm/sites/default/files/documents/
code general des impots 2026 site dgi version francaise.pdf; copy, text
read 30 Nov 2026). The French text is followed; the English edition's figures for this tax are wrong (2 000 F/t
cement, "10 000 (ten) thousand" F/t tiles, "15 (fifteen) thousand" and "5 (five) thousand" F per packaging unit).
* **Taxe environnementale (5120)**, art. 228 septies-decies (chapitre V, "taxe environnementale sur certains produits à
  forte empreinte écologique"), on products "importés ou fabriqués localement" (art. 228 octies), due by "les
  importateurs et producteurs" (art. 228 decies): art. 228 nonies "deux mille cinq cents (2 500) francs CFA par tonne de
  ciment ; cinq mille (5 000) francs CFA par tonne de fer ; dix mille (10 000) francs CFA par tonne de carreaux et de
  céramiques. Ce tarif est porté à quinze mille (15 000) francs CFA en cas d'importation ; quinze (15) francs CFA par
  unité d'emballage non retournable pour les boissons alcooliques et gazeuses ; cinq (5) francs CFA par unité
  d'emballage non retournable, plafonné à cinq pour cent (5 %) de la valeur du produit, pour tous les autres
  emballages ; cinq pour cent (5 %) de la valeur, plafonné à mille (1 000) francs CFA par unité, pour tous les produits
  en plastique, à l'exception des emballages".
* **TSR tiers**, art. 225 ter (1)-(2): "taux général : 15% ; taux moyen : 10% ; taux réduit : 3%"; the general rate for
  all remunerations; the average rate for "prestations matérielles ponctuelles versées aux entreprises non domiciliées
  ayant renoncé à l'imposition d'après la déclaration"; the reduced rate for public-procurement awardees not domiciled
  in Cameroon, access to digital audiovisual content paid abroad, services of any kind to oil companies in the
  research and development phases, ship hire and charter and port-agent commissions paid by Cameroonian shipping
  companies, and commissions to foreign money-transfer firms. The communal addition (5 % of the TSR principal) follows
  the principal.

## Inputs (company object)
* `cmEnvTaxItems`: [{`product`: "cement" | "rebar" | "tiles" | "drinkPackaging" | "otherPackaging" | "plastic",
  `kg` (or `tonnes`) for cement, rebar and tiles, `imported` (tiles), `units` and `value` (FCFA, for the caps)}].
* `paymentsAbroad[i].tsrTier`: "average" (10 %) or "reduced" (3 %); absent: the general 15 %.
-/

namespace CmGlobal.Y2026.Lf2026
open TaxKernel TaxKernel.Global

def cj (g : CanonGlobal) : Lean.Json :=
  match g.raw.getObjVal? "company" with
  | .ok j => j
  | .error _ => Lean.Json.mkObj []

def has (j : Lean.Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok _ => true
  | .error _ => false

/-! ## Taxe environnementale -/

def envItems (g : CanonGlobal) : List Lean.Json :=
  if g.entity != .company then [] else (arrField (cj g) "cmEnvTaxItems").toList

def kgOf (j : Lean.Json) : Int := if has j "kg" then pos (intField j "kg") else 1000 * pos (intField j "tonnes")

/-- art. 228 nonies: the tax of one item (FCFA), or none for an unknown product. -/
def envTax (j : Lean.Json) : Option Int :=
  let units := pos (intField j "units")
  let value := pos (intField j "value")
  match strField j "product" with
  | "cement" => some (divR .down (2500 * kgOf j) 1000)
  | "rebar" => some (divR .down (5000 * kgOf j) 1000)
  | "tiles" => some (divR .down ((if boolField j "imported" then 15000 else 10000) * kgOf j) 1000)
  | "drinkPackaging" => some (15 * units)
  | "otherPackaging" => some (min (5 * units) (divR .down (500 * value) BP))
  | "plastic" => some (min (divR .down (500 * value) BP) (1000 * units))
  | _ => none

def envName : String := "Taxe environnementale (produits à forte empreinte écologique)"

def envCharges (g : CanonGlobal) : List Charge :=
  (envItems g).filterMap fun j =>
    (envTax j).map fun t =>
      flatCharge .goodsOther envName t (event := strField j "product")
        (statute := "CGI 2026 art. 228 septies, octies, nonies (2 500 F/t ciment, 5 000 F/t fer, 10 000 F/t carreaux et céramiques (15 000 à l'importation), 15 F par emballage de boissons alcooliques et gazeuses, 5 F par autre emballage plafonné à 5 % de la valeur, 5 % de la valeur des produits en plastique plafonné à 1 000 F par unité), 228 decies (importateurs et producteurs)")

def envTaxFamily : Family :=
  { name := "5120 taxe environnementale (2026)", covers := [],
    run := fun _ g _ => envCharges g }

/-! ## TSR tiers (art. 225 ter) on the reused 2025 corporate family -/

def tierBp (j : Lean.Json) : Int :=
  match strField j "tsrTier" with
  | "average" => 1000
  | "reduced" => 300
  | _ => 1500

/-- (event, payment, rate) of each TSR payment taking the average or reduced rate. -/
def tiered (g : CanonGlobal) : List (String × Payment × Int) :=
  let raws := (arrField (cj g) "paymentsAbroad").toList
  (g.company.paymentsAbroad.zip raws).zipIdx.filterMap fun ((p, j), i) =>
    if (p.kind == .royalty || p.kind == .services) && tierBp j != 1500 then
      some (s!"payment {i + 1} ({p.kind.name})", p, tierBp j)
    else none

def tierStatute (bp : Int) : String :=
  if bp == 1000 then "; CGI 2026 art. 225 ter (1)-(2): taux moyen 10 % (prestations matérielles ponctuelles, non-domiciliés ayant renoncé à l'imposition d'après la déclaration)"
  else "; CGI 2026 art. 225 ter (1)-(2): taux réduit 3 %"

def tierAdjust (g : CanonGlobal) (c : Charge) : Charge :=
  match (tiered g).find? (fun (ev, _, _) => ev == c.event) with
  | none => c
  | some (_, p, bp) =>
    let principal := CmGlobal.tsr.round.ofTicks (bp * pos p.amount)
    if c.tax == CmGlobal.tsr.name then
      { c with gross := principal, due := principal - c.credit, statute := c.statute ++ tierStatute bp }
    else if c.tax == "Centimes additionnels communaux (TSR)" then
      let cac := divR .down (500 * principal) BP
      { c with base := principal, relieved := principal, gross := cac, due := cac - c.credit, statute := c.statute ++ tierStatute bp }
    else c

/-- The evidence `Y2026/Model.lean` gives the 2025 corporate family (kept, so that lines without a tier are unchanged). -/
def corpEvidence : String :=
  "LF 2026 (DGI circular): IS 30 % + CAC and the 3 % minimum restated; IRCM and taxe speciale sur les revenus rates not among the changes"

def corporate26 : List Family :=
  (CmGlobal.model.families.filter (·.name == "1200 impôt sur les sociétés")).map fun f =>
    let r := f.reuse 2026 corpEvidence
    { r with run := fun args g prev => (r.run args g prev).map (tierAdjust g) }

def unsupported (g : CanonGlobal) : List String :=
  ((envItems g).filter (fun j => (envTax j).isNone)).map (fun j =>
    s!"5120 taxe environnementale: product {strField j "product"} not read (cement, rebar, tiles, drinkPackaging, otherPackaging, plastic)")
  ++ (if (tiered g).isEmpty then [] else
    ["1200 TSR: the average (10 %) and reduced (3 %) rates of art. 225 ter (2) are the input's tsrTier; their conditions are not checked"])

-- 1 000 t of cement 2 500 000 F; 100 t of imported tiles 1 500 000 F; 10 000 other packages worth 500 000 F: 25 000 F
#guard envTax (Lean.Json.mkObj [("product", Lean.toJson "cement"), ("tonnes", Lean.toJson (1000 : Int))]) == some 2500000
#guard envTax (Lean.Json.mkObj [("product", Lean.toJson "tiles"), ("tonnes", Lean.toJson (100 : Int)), ("imported", Lean.toJson true)]) == some 1500000
#guard envTax (Lean.Json.mkObj [("product", Lean.toJson "otherPackaging"), ("units", Lean.toJson (10000 : Int)), ("value", Lean.toJson (500000 : Int))]) == some 25000
#guard envTax (Lean.Json.mkObj [("product", Lean.toJson "plastic"), ("units", Lean.toJson (10 : Int)), ("value", Lean.toJson (1000000 : Int))]) == some 10000

end CmGlobal.Y2026.Lf2026
