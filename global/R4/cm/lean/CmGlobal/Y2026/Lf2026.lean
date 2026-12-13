import CmGlobal.Model
import TaxKernel.Keys
import TaxKernel.KeyRead
import CmGlobal.FamilyIds
import CmGlobal.ChargeIds

/-!
# Cameroon 2026: taxe environnementale (CGI art. 228 septies-decies) and the TSR rate tiers (art. 225 ter)

Model fixes by (30 Nov 2026) for the tax-code search's CM rows (`modelfix/REQUESTS.tsv`). Tax year
2026 only (wired into `CmGlobal.Y2026.plan`).

Source: Code Général des Impôts, édition 2026 (DGI, French text; impots.cm/sites/default/files/documents/
code general des impots 2026 site dgi version francaise.pdf; held copy `exchange/law/CM/CM_CGI_2026.pdf`, text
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

* **Minimum de perception of administered-margin distributors (1200)**, art. 21 (1) c., 22 (2), 23: distributors of
  administered-margin products ("produits pétroliers et gaz domestique ; produits de la minoterie ; produits
  pharmaceutiques ; produits de la presse ; engrais") pay "un acompte représentant 14 % de la marge brute ... majoré de
  10 % au titre des centimes additionnels communaux" (art. 21 (1) c.); the tax due "ne peut être inférieur à celui qui
  résulterait de l'application du taux de 2 % ou 14 % à la base de référence" (art. 22 (2)), and for administered-margin
  activities the base "est constituée par la marge brute, les gratifications et les commissions de toute nature
  reçues", rounded down to the thousand francs (art. 23); they may opt for the ordinary regime ("l'acompte est calculé au
  taux de 2,2 % appliqué au chiffre d'affaires", art. 21 (1) c., last paragraph). The English edition omits this
  option (the search's fault); the French text is followed.

## Inputs (company object)
* `cmEnvTaxItems`: [{`product`: "cement" | "rebar" | "tiles" | "drinkPackaging" | "otherPackaging" | "plastic",
  `kg` (or `tonnes`) for cement, rebar and tiles, `imported` (tiles), `units` and `value` (FCFA, for the caps)}].
* `paymentsAbroad[i].tsrTier`: "average" (10 %) or "reduced" (3 %); absent: the general 15 %.
* `administeredMarginDistributor` (bool), `grossMargin` (FCFA: gross margin, gratuities and commissions received),
  `ordinaryRegimeOption` (bool, the art. 21 (1) c. option for the 2.2 % turnover minimum).
-/

namespace CmGlobal.Y2026.Lf2026
open TaxKernel TaxKernel.Global

def cj (g : CanonGlobal) : Lean.Json :=
  match g.raw.getObjVal? TaxKernel.K.«company».name with
  | .ok j => j
  | .error _ => Lean.Json.mkObj []

def has (j : Lean.Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok _ => true
  | .error _ => false

/-! ## Taxe environnementale -/

def envItems (g : CanonGlobal) : List Lean.Json :=
  if g.entity != .company then [] else (TaxKernel.K.«cmEnvTaxItems».arr (cj g)).toList

def kgOf (j : Lean.Json) : Int := if TaxKernel.K.«kg».hasEntry j then pos (TaxKernel.K.«kg».int j) else 1000 * pos (TaxKernel.K.«tonnes».int j)

/-- art. 228 nonies: the tax of one item (FCFA), or none for an unknown product. -/
def envTax (j : Lean.Json) : Option Int :=
  let units := pos (TaxKernel.K.«units».int j)
  let value := pos (TaxKernel.K.«value».int j)
  match TaxKernel.K.«product».str j with
  | "cement" => some (divR .down (2500 * kgOf j) 1000)
  | "rebar" => some (divR .down (5000 * kgOf j) 1000)
  | "tiles" => some (divR .down ((if TaxKernel.K.«imported».bool j then 15000 else 10000) * kgOf j) 1000)
  | "drinkPackaging" => some (15 * units)
  | "otherPackaging" => some (min (5 * units) (divR .down (500 * value) BP))
  | "plastic" => some (min (divR .down (500 * value) BP) (1000 * units))
  | _ => none

def envName : String := "Taxe environnementale (produits à forte empreinte écologique)"

def envCharges (g : CanonGlobal) : List Charge :=
  (envItems g).filterMap fun j =>
    (envTax j).map fun t =>
      flatCharge .goodsOther envName t (event := TaxKernel.K.«product».str j)
        (statute := "CGI 2026 art. 228 septies, octies, nonies (2 500 F/t ciment, 5 000 F/t fer, 10 000 F/t carreaux et céramiques (15 000 à l'importation), 15 F par emballage de boissons alcooliques et gazeuses, 5 F par autre emballage plafonné à 5 % de la valeur, 5 % de la valeur des produits en plastique plafonné à 1 000 F par unité), 228 decies (importateurs et producteurs)")

def envTaxFamily : Family :=
  { name := "5120 taxe environnementale (2026)", covers := [],
    run := fun _ g _ => envCharges g }

/-! ## TSR tiers (art. 225 ter) on the reused 2025 corporate family -/

def tierBp (j : Lean.Json) : Int :=
  match TaxKernel.K.«tsrTier».str j with
  | "average" => 1000
  | "reduced" => 300
  | _ => 1500

/-- (event, payment, rate) of each TSR payment taking the average or reduced rate. -/
def tiered (g : CanonGlobal) : List (String × Payment × Int) :=
  let raws := (TaxKernel.K.«paymentsAbroad».arr (cj g)).toList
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
    if c.isId CmGlobal.ChargeIds.Tsr then
      { c with gross := principal, due := principal - c.credit, statute := c.statute ++ tierStatute bp }
    else if c.isId CmGlobal.ChargeIds.CacTsr then
      let cac := divR .down (500 * principal) BP
      { c with base := principal, relieved := principal, gross := cac, due := cac - c.credit, statute := c.statute ++ tierStatute bp }
    else c

/-! ## Administered-margin distributors: minimum 14 % of the gross margin + 10 % CAC (art. 21 (1) c., 22 (2), 23) -/

def amd (g : CanonGlobal) : Bool :=
  g.entity == .company && TaxKernel.K.«administeredMarginDistributor».bool (cj g) && !TaxKernel.K.«ordinaryRegimeOption».bool (cj g)

/-- art. 22 (2), 23: 14 % of the gross margin rounded down to 1 000 F, plus 10 % CAC: 15.4 %. -/
def amdMinimum (g : CanonGlobal) : Int :=
  let base := (pos (TaxKernel.K.«grossMargin».int (cj g)) / 1000) * 1000
  divR .down (1540 * base) BP

def amdStatute : String :=
  "; CGI 2026 art. 21 (1) c., 22 (2), 23: administered-margin distributor, minimum 14 % of the gross margin (gratuities and commissions included) + 10 % CAC instead of 2,2 % of turnover"

/-- Recompute the IS principal and its CAC with the administered-margin minimum in place of the turnover minimum. -/
def amdAdjust (g : CanonGlobal) (cs : List Charge) : List Charge :=
  if !amd g then cs else
  let co := g.company
  let regime := CmGlobal.isFor g
  let regular := R4.regularStep regime 1000 co
  let regularCac := divR .down (1000 * regular) BP
  let m := amdMinimum g
  let binds := m > regular + regularCac
  let isDue := if binds then m else regular
  cs.map fun c =>
    -- L057 (reviewer D13): `regime` is `isFor g`, i.e. `is` or a variant of it (same name, same chargeId); every maker of the
    -- regime's IS charge (Corporate.lean family, R4 citCharge) sets the id and leaves the event at its default "year", and no CM
    -- rule relabels a CIT charge's event: the id alone picks the annual IS charge, as name + event did
    if c.isId CmGlobal.ChargeIds.ImpotSurLesSocietes then
      { c with gross := isDue, due := isDue - c.credit, statute := c.statute ++ amdStatute }
    -- its one maker (Corporate.lean) leaves the event at "year"
    else if c.isId CmGlobal.ChargeIds.CentimesAdditionnelsCommunauxIs then
      let cac := if binds then 0 else regularCac
      { c with base := isDue, relieved := isDue, gross := cac, due := cac - c.credit }
    else c

/-- The evidence `Y2026/Model.lean` gives the 2025 corporate family (kept, so that lines without a tier are unchanged). -/
def corpEvidence : String :=
  "LF 2026 (DGI circular, B): IS 30 % + CAC and the 3 % minimum restated; IRCM and taxe speciale sur les revenus rates not among the changes"

def corporate26 : List Family :=
  (CmGlobal.model.families.filter ((·.id == some CmGlobal.FamilyIds.fam1200ImpotSurLesSocietes))).map fun f =>
    let r := f.reuse 2026 corpEvidence
    { r with run := fun args g prev => amdAdjust g ((r.run args g prev).map (tierAdjust g)) }

def unsupported (g : CanonGlobal) : List String :=
  ((envItems g).filter (fun j => (envTax j).isNone)).map (fun j =>
    s!"5120 taxe environnementale: product {TaxKernel.K.«product».str j} not read (cement, rebar, tiles, drinkPackaging, otherPackaging, plastic)")
  ++ (if amd g && !TaxKernel.K.«grossMargin».hasEntry (cj g) then
    ["1200 IS: administeredMarginDistributor without grossMargin: the art. 22 (2) minimum is taken on a margin of 0"] else [])
  ++ (if (tiered g).isEmpty then [] else
    ["1200 TSR: the average (10 %) and reduced (3 %) rates of art. 225 ter (2) are the input's tsrTier; their conditions are not checked"])

-- 1 000 t of cement 2 500 000 F; 100 t of imported tiles 1 500 000 F; 10 000 other packages worth 500 000 F: 25 000 F
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard envTax (Lean.Json.mkObj [("product", Lean.toJson "cement"), ("tonnes", Lean.toJson (1000 : Int))]) == some 2500000
#guard envTax (Lean.Json.mkObj [("product", Lean.toJson "tiles"), ("tonnes", Lean.toJson (100 : Int)), ("imported", Lean.toJson true)]) == some 1500000
#guard envTax (Lean.Json.mkObj [("product", Lean.toJson "otherPackaging"), ("units", Lean.toJson (10000 : Int)), ("value", Lean.toJson (500000 : Int))]) == some 25000
#guard envTax (Lean.Json.mkObj [("product", Lean.toJson "plastic"), ("units", Lean.toJson (10 : Int)), ("value", Lean.toJson (1000000 : Int))]) == some 10000

-- administered-margin minimum: a gross margin of 100 000 500 F -> base 100 000 000 -> 15 400 000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard divR .down (1540 * ((100000500 / 1000) * 1000)) BP == 15400000

end CmGlobal.Y2026.Lf2026
