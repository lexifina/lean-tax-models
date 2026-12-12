import TaxKernel.Global
import R5Common

/-!
# Algeria 2025: employer social security contribution (2200)

Décret exécutif n° 06-339 du 25 septembre 2006 (JORADP n° 60 of 27 Sep 2006, `law/dz_jo_F2006060.pdf`) amending
décret 94-187, art. 1: of the 34,5 % rate (décret législatif 94-12 art. 1), from 1 October 2006 "25% de l'assiette de
cotisation de sécurité sociale à la charge de l'employeur" (assurances sociales 12,5 %, accidents du travail 1,25 %,
retraite 10 %, assurance-chômage 1 %, retraite anticipée 0,25 %) and "0,5% … au titre de la quote-part du Fonds des
œuvres sociales" (paid out of the employer's social-works funding, décret 82-179): 25,5 % charged. No ceiling in the
decree (base: ordonnance 95-01, not read).

f33 (2026-11-26), amendment history read: **Décret exécutif n° 15-236 du 3 septembre 2015** (JORADP n° 49 of 16 September
2015, p. 7, https://www.joradp.dz/FTP/JO-FRANCAIS/2015/F2015049.pdf, held `audit/FLEET/law/dz_jo_F2015049.pdf`,
sha256 eb764c79fa837098…) rewrites the table of art. 2 of décret 94-187: "Quote part à la charge de l'employeur":
assurances sociales 11.50 %, accidents du travail et maladies professionnelles 1.25 %, retraite 11 %, assurance
chômage 1 %, retraite anticipée 0.25 %, "Total 25%"; "Quote part à la charge du salarié … 9%"; "Quote part à la charge
du fonds des œuvres sociales … 0.50%"; "Total … 34.50%". The branch split moved; the employer's 25 % and the fund's
0,5 % are the same as in 2006. No later amendment of décret 94-187 is known to this seat (the JORADP was not searched
year by year after 2015: grade B). Conditions: a salaried worker's contribution base (ordonnance 95-01); no ceiling.
-/

namespace DzGlobal
open TaxKernel TaxKernel.Global R5Common

def social : Family :=
  { name := "2200 CNAS employer contribution", covers := [.sscEmployer],
    run := fun _ g _ =>
      employerOn "Cotisation de sécurité sociale (employeur)"
        "Décret exécutif 94-187 art. 1-2, as amended by décret exécutif 06-339 art. 1 and décret exécutif 15-236 art. 1 (JO n° 49 du 16.9.2015): 25 % employer + 0,5 % fonds des œuvres sociales" 2550 (-1) g }

def socialUnsupported (g : CanonGlobal) : List String :=
  if g.entity == .company || !(g.household.adults.any (·.wages > 0)) then [] else
  ["employer CNAS: base rules (ordonnance 95-01) not read; amendments of décret 94-187 read to décret 15-236 (2015), later ones not searched; employment-support rate reductions not applied"]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard divR .down (2550 * 100000) BP == 25500


-- Pass 3q (21 November) took this family out of the model as grade C because only the 2006 decree had been read.
-- f33 (26 November) read the 2015 amendment and put it back: see the header.

end DzGlobal
