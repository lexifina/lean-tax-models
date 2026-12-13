import R4Common
import TaxKernel.WellFormed

/-!
# DR Congo 2025: VAT (5111) and excises (5121) (generated from `R4/specs/cd.json` by `R4/tools/gen_country.py`)

Sources: Code des impôts 2023 (`world/B08-central-africa-fr/cd/law/CODE-DES-IMPOTS-2023.txt`). Pass 11: Code des accises (Ordonnance-loi n° 18/002 du 8 mars 2018) from droitcongolais.info (file 621.03.18-Code-des-accises.pdf, R4/fetch/cd11, SHA256SUMS); finance laws 2019-2025 not read for later changes.

TVA art. 35: "les taux de la taxe sur la valeur ajoutée sont les suivants : taux normal : 16% applicable à toutes les opérations imposables à l'exclusion des opérations soumises au taux" réduit / zéro (lists not read). Exemptions not read.

art. 28: '17) bières de malt: i. d'un titre alcoométrique volumique excédant 0,5 % vol titrant moins de 6° 24 %; ii. ... titrant 6° et plus 28 %; 18) boissons à base de jus de fruits ou de légumes, limonades et autres boissons sucrées, aromatisées ou non: 10 %; 22) cigares ... cigarillos et cigarettes ...: 60 %; 31) eaux de vie, liqueurs et autres boissons spiritueuses: 80 %; 33) essences ... gasoils ...: i. essences et gasoils et autres produits: 25 %; 75) vins de raisins frais, y compris les vins enrichis en alcool: 45 %'.
-/

namespace CdGlobal
open TaxKernel TaxKernel.Global

def vatX : Vat :=
  { name := "Taxe sur la valeur ajoutée", standard := 1600, reduced := 0, reduced2 := 0,
    threshold := 0,
    classOf := fun gd => match gd with
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vatX_valid : TaxKernel.Global.Vat.wf vatX = true := by decide

def vat : Family := R4.vatFamily vatX "Ordonnance-loi TVA art. 35 (taux normal 16 %) [text version: Ordonnance-loi TVA as printed in the DGI Code des impôts, édition 2023 (texts in force to 2023); the finance laws for 2024 and 2025 not held (flag)]"

-- the standard rate as printed: 16 % inside a tax-inclusive 11600
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vatX.embedded { good := .other, amount := 11600 } == 1600
def accises : List R4.Exc :=
  [ { good := .beer, name := "Droits d'accises bières de malt (< 6°)", advBp := 3000, vatBp := 1600, maxAbvBp := 599, statute := "LF 2025 n 24/011 art. 13, annexe XVIII: 30 % (Code des accises 2018 art. 28 17) i.: 24 %)" },
    { good := .beer, name := "Droits d'accises bières de malt (6° et plus)", advBp := 3500, vatBp := 1600, minAbvBp := 599, statute := "LF 2025 n 24/011 art. 13, annexe XVIII: 35 % (Code des accises 2018 art. 28 17) ii.: 28 %)" },
    { good := .wine, name := "Droits d'accises vins", advBp := 4500, vatBp := 1600, statute := "art. 28 75): 45 %" },
    { good := .spirits, name := "Droits d'accises boissons spiritueuses", advBp := 8000, vatBp := 1600, statute := "art. 28 31): 80 %" },
    { good := .nonAlcoholic, name := "Droits d'accises boissons sucrées", advBp := 1000, vatBp := 1600, statute := "art. 28 18): 10 %" },
    { good := .cigarettes, name := "Droits d'accises cigarettes", advBp := 6000, vatBp := 1600, statute := "art. 28 22): 60 %" },
    { good := .petrol, name := "Droits d'accises essences", advBp := 2500, vatBp := 1600, statute := "art. 28 33) i.: 25 %" },
    { good := .diesel, name := "Droits d'accises gasoils", advBp := 2500, vatBp := 1600, statute := "art. 28 33) i.: 25 %" } ]
def excise : Family := R4.exciseFamily "Droits d'accises" accises
-- LF 2025 art. 13 annexe XVIII: 30 %: 10000 paid for 1 unit(s) at 5 % vol → 1989
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (R4.exciseCharges [{ good := .beer, name := "Droits d'accises bières de malt (< 6°)", advBp := 3000, vatBp := 1600, maxAbvBp := 599, statute := "LF 2025 n 24/011 art. 13, annexe XVIII: 30 % (Code des accises 2018 art. 28 17) i.: 24 %)" }] [{ good := .beer, amount := 10000, quantity := 1000, abvBp := 500 }] []).map (·.due) == [1989]
-- LF 2025 art. 13 annexe XVIII: 35 %: 10000 paid for 1 unit(s) at 6.99 % vol → 2234
#guard (R4.exciseCharges [{ good := .beer, name := "Droits d'accises bières de malt (6° et plus)", advBp := 3500, vatBp := 1600, minAbvBp := 599, statute := "LF 2025 n 24/011 art. 13, annexe XVIII: 35 % (Code des accises 2018 art. 28 17) ii.: 28 %)" }] [{ good := .beer, amount := 10000, quantity := 1000, abvBp := 699 }] []).map (·.due) == [2234]
-- art. 28 75): 45 %: 10000 paid for 1 unit(s) at 12 % vol → 2674
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (R4.exciseCharges [{ good := .wine, name := "Droits d'accises vins", advBp := 4500, vatBp := 1600, statute := "art. 28 75): 45 %" }] [{ good := .wine, amount := 10000, quantity := 1000, abvBp := 1200 }] []).map (·.due) == [2674]
-- art. 28 31): 80 %: 10000 paid for 1 unit(s) at 40 % vol → 3830
#guard (R4.exciseCharges [{ good := .spirits, name := "Droits d'accises boissons spiritueuses", advBp := 8000, vatBp := 1600, statute := "art. 28 31): 80 %" }] [{ good := .spirits, amount := 10000, quantity := 1000, abvBp := 4000 }] []).map (·.due) == [3830]
-- art. 28 18): 10 %: 10000 paid for 1 unit(s) at 0 % vol → 783
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (R4.exciseCharges [{ good := .nonAlcoholic, name := "Droits d'accises boissons sucrées", advBp := 1000, vatBp := 1600, statute := "art. 28 18): 10 %" }] [{ good := .nonAlcoholic, amount := 10000, quantity := 1000, abvBp := 0 }] []).map (·.due) == [783]
-- art. 28 22): 60 %: 10000 paid for 1 unit(s) at 0 % vol → 3232
#guard (R4.exciseCharges [{ good := .cigarettes, name := "Droits d'accises cigarettes", advBp := 6000, vatBp := 1600, statute := "art. 28 22): 60 %" }] [{ good := .cigarettes, amount := 10000, quantity := 1000, abvBp := 0 }] []).map (·.due) == [3232]
-- art. 28 33) i.: 25 %: 10000 paid for 1 unit(s) at 0 % vol → 1724
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (R4.exciseCharges [{ good := .petrol, name := "Droits d'accises essences", advBp := 2500, vatBp := 1600, statute := "art. 28 33) i.: 25 %" }] [{ good := .petrol, amount := 10000, quantity := 1000, abvBp := 0 }] []).map (·.due) == [1724]
-- art. 28 33) i.: 25 %: 10000 paid for 1 unit(s) at 0 % vol → 1724
#guard (R4.exciseCharges [{ good := .diesel, name := "Droits d'accises gasoils", advBp := 2500, vatBp := 1600, statute := "art. 28 33) i.: 25 %" }] [{ good := .diesel, amount := 10000, quantity := 1000, abvBp := 0 }] []).map (·.due) == [1724]

def consumptionNotes (g : CanonGlobal) : List String :=
  if g.consumption.isEmpty then [] else
  ["DR Congo: Code des impôts 2023; reduced 8 % list and exemptions not read", "fuel prices in the DRC are administered (structure des prix): the region's ad valorem convention (value before excise and VAT) is applied", "the 'titrant 6°' threshold is read as 6 % vol", "mineral waters 5 %, other non-alcoholic drinks 15 % not separated"]

-- provenance: statute (Ordonnance-loi TVA art. 35: « taux normal : 16% »; LF 2025 n 24/011 art. 13 annexe XVIII bières 30 % / 35 %; Code des accises 2018 art. 28 17) 18) 22) 31) 33) 75): 10/60/80/25/45 %)
-- arithmetic: VAT embedded in 1234567 = floor(1234567*1600/11600) = 170285
-- arithmetic: excise base: net of VAT floor(1234567*10000/11600) = 1064281; base = floor(1064281*10000/(10000+adv)); due = floor(adv*base/10000)
-- beer 30 %: base 818677 -> 245603; beer 35 %: 788356 -> 275924; wine 45 %: 733986 -> 330293; spirits 80 %: 591267 -> 473013;
-- sugared drinks 10 %: 967528 -> 96752; cigarettes 60 %: 665175 -> 399105; petrol and diesel 25 %: 851424 -> 212856
-- boundary: « titrant moins de 6° » up to 599 bp (5.99 % vol), « 6° et plus » from 600 bp
#guard vatX.embedded { good := .other, amount := 1234567 } == 170285
#guard (R4.exciseCharges accises [{ good := .beer, amount := 1234567, quantity := 1000, abvBp := 500 }] []).map (·.due) == [245603]
#guard (R4.exciseCharges accises [{ good := .beer, amount := 1234567, quantity := 1000, abvBp := 599 }] []).map (·.due) == [245603]
#guard (R4.exciseCharges accises [{ good := .beer, amount := 1234567, quantity := 1000, abvBp := 600 }] []).map (·.due) == [275924]
#guard (R4.exciseCharges accises [{ good := .wine, amount := 1234567, quantity := 1000, abvBp := 1200 }] []).map (·.due) == [330293]
#guard (R4.exciseCharges accises [{ good := .spirits, amount := 1234567, quantity := 1000, abvBp := 4000 }] []).map (·.due) == [473013]
#guard (R4.exciseCharges accises [{ good := .nonAlcoholic, amount := 1234567, quantity := 1000, abvBp := 0 }] []).map (·.due) == [96752]
#guard (R4.exciseCharges accises [{ good := .cigarettes, amount := 1234567, quantity := 1000, abvBp := 0 }] []).map (·.due) == [399105]
#guard (R4.exciseCharges accises [{ good := .petrol, amount := 1234567, quantity := 1000, abvBp := 0 }] []).map (·.due) == [212856]
#guard (R4.exciseCharges accises [{ good := .diesel, amount := 1234567, quantity := 1000, abvBp := 0 }] []).map (·.due) == [212856]

end CdGlobal
