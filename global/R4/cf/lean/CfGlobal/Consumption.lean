import R4Common
import TaxKernel.WellFormed

/-!
# Central African Republic 2025: VAT (5111) and excises (5121) (generated from `R4/specs/cf.json` by `owners/CF/generators/gen_vat_scope.py` over the targeted generator and VAT scope config)

Sources: Code général des impôts, édition officielle mise à jour 2023 (`world/B08-central-africa-fr/cf/law/cgi2023.txt`); LF 2025 OCR pages 1-60 (`lf2025.ocr1-60.txt`).

LF 2025 art. 10, CGI art. 249: "Les opérations de composition, d’impression, d’importation, de ventes de journaux et périodiques y compris les recettes de publicité" and "30 Produits pharmaceutiques" are exempt. LF 2024 art. 10, CGI art. 257: "Taux général : 19%" and "Taux réduit de 5%" for specified goods; the food category cannot distinguish the statutory list. LF 2026 art. 3 continues existing taxes subject to its provisions; other amendments have not been exhausted. Generic medicines lack a tariff classification and are uncomputed.


-/

namespace CfGlobal
open TaxKernel TaxKernel.Global

def vatX : Vat :=
  { name := "Taxe sur la valeur ajoutée", standard := 1900, reduced := 500, reduced2 := 0,
    threshold := 0,
    classOf := fun gd => match gd with
      | .newspapers => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vatX_valid : TaxKernel.Global.Vat.wf vatX = true := by decide

/-- Aggregate categories lack facts needed to distinguish applicable VAT treatment. -/
def vatUnclassified (good : Good) : Bool :=
  [.food, .water, .electricity, .books, .medicines, .health, .rent, .education, .financial, .insurance].contains good

def vatScopeCompany (g : CanonGlobal) : Bool :=
  g.entity == .company &&
    (g.company.sales.any (fun s => vatUnclassified s.good) ||
      g.company.inputs.any (fun s => vatUnclassified s.good))

def vatScopeNotes (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => vatUnclassified s.good) then
    ["5111 VAT: some basket categories need product, supplier or usage facts; not computed (CGI arts. 249, 257)"] else []) ++
  (if vatScopeCompany g then
    ["5111 VAT on company supplies and inputs: category classification and related credit not computed (CGI arts. 249, 257)"] else [])

/-- Broad input goods that may carry excise; actual classification and rates are unread. -/
def exciseRelevant (good : Good) : Bool :=
  [.beer, .wine, .spirits, .cigarettes, .tobaccoOther, .nonAlcoholic, .communication].contains good

def exciseScopeNotes (g : CanonGlobal) : List String :=
  if g.consumption.any (fun s => exciseRelevant s.good) ||
      (g.entity == .company && (g.company.sales.any (fun s => exciseRelevant s.good) ||
        g.company.inputs.any (fun s => exciseRelevant s.good))) then
    ["5121 excise: product or service classification and current-year amount not computed (CGI arts. 289-293)"]
  else []

def vat : Family :=
  { name := s!"5111 {vatX.name}", covers := [.vat],
    run := fun _ g _ =>
      (let basket := g.consumption.filter (fun s => !vatUnclassified s.good)
       if basket.isEmpty then [] else [vatX.basketCharge basket "CGI art. 249 (LF 2025 art. 10) and art. 257 (LF 2024 art. 10)"])
      ++ (if g.entity == .company && !g.company.sales.isEmpty && !vatScopeCompany g then
        [vatX.businessCharge g.company "CGI art. 249 (LF 2025 art. 10) and art. 257 (LF 2024 art. 10)"] else []) }


-- the standard rate as printed: 19 % inside a tax-inclusive 11900
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vatX.embedded { good := .other, amount := 11900 } == 1900
#guard vatX.embedded { good := .newspapers, amount := 10000 } == 0

def consumptionNotes (g : CanonGlobal) : List String :=
  vatScopeNotes g ++ (if g.consumption.isEmpty then exciseScopeNotes g else
  ["CGI art. 257: the 5 % list of staples is inside the food line; other VAT exemptions are not fully modelled", "excises not modelled: CGI art. 292: \"Les montants et taux des droits d'accises sont fixés par la loi de finances\"; the LF 2025 pages available (1-60 OCR) do not hold the table"])

end CfGlobal
