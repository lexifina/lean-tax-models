import R4Common
import TaxKernel.WellFormed

/-!
# Djibouti 2025: VAT (5111) and excises (5121) (generated from `R4/specs/dj.json` by `R4/tools/gen_country.py`)

LF2025 (Loi150/AN/24) and historic CGI2008 are held; the general rate's 2025/2026 consolidated status remains unresolved. Pass 9: the Code général des impôts as recast by Loi n° 42/AN/08/6ème L, full text on the Journal officiel site (https://www.journalofficiel.dj/texte-juridique/loi-n42-an-08-6emel-portant-refonte-du-code-generale-des-impots/, found with the site's WordPress search `/wp-json/wp/v2/search?search=impôts`), saved with SHA256SUMS in `R4/fetch/dj9/` (cgi2008.html / .txt). The finance laws 2017-2025 held were searched for amendments of art. 56, 57-61, 70-75 (LF 2024, Loi n° 64/AN/23: art. 58 al. 2 added, art. 62 al. 3 repealed, new art. 90F-90L IRVM 5 %); the complete intervening amendment chain is not certified; the current-year rate remains unread.

LF 2025: "Il est perçu au profit du budget de l'État, une taxe intérieure de consommation de 10% et une taxe sur la valeur ajoutée de 10% sur les véhicules électriques importés ou produits sur le territoire national"; Loi n°111/AN/20 art. 28: "une taxe intérieure de consommation (TIC) de 10% et une taxe sur la valeur ajoutée de 10% sur les couches et lange pour bébés"; Loi n°142/AN/21: "en plus de la taxe intérieure de consommation de 23% une taxe sur la valeur ajoutée de 10%". The LF2015 general rate is historical; the current CGI187 text remains unresolved after the 2022 rewrite.


-/

namespace DjGlobal
open TaxKernel TaxKernel.Global

def vatX : Vat :=
  { name := "Taxe sur la valeur ajoutée", standard := 1000, reduced := 0, reduced2 := 0,
    threshold := 0,
    classOf := fun gd => match gd with
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vatX_valid : TaxKernel.Global.Vat.wf vatX = true := by decide

def vat : Family := R4.vatFamily vatX "LF2015 art.26: «Le taux normal de 10 % est applicable à toutes les opérations taxables»; LF2022 art.19 rewrite and LF2024 art.21 leave current CGI187 unresolved; rate carried unread"

-- the standard rate as printed: 10 % inside a tax-inclusive 11000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vatX.embedded { good := .other, amount := 11000 } == 1000

def consumptionNotes (g : CanonGlobal) : List String :=
  if g.consumption.isEmpty then [] else
  ["VAT 10% carried; current general CGI187 rate unresolved", "Excises not modelled; product and transaction facts required"]

end DjGlobal
