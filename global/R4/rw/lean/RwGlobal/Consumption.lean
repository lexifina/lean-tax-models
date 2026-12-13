import TaxKernel.Global2
import R4Common
import RwGlobal.MedicalVat
import RwGlobal.DeclaredExcise
import TaxKernel.WellFormed
import RwGlobal.FamilyIds

/-!
# Rwanda 2025: VAT (5111) and excises (5121) (generated from `R4/specs/rw.json` by `R4/tools/gen_country.py`)

Sources: Official Gazette texts (trilingual) in `world/B10-anglophone-africa/rw/law/` (law027_2022.txt, law051_2023.txt, law014_2025.txt). Third pass: VAT Law 049/2023 and Excise Law 011/2025 fetched from apis.amategeko.gov.rw (documents-files/4497, /10055).

Law 049/2023 art. 4: "... (b) or 18% for other goods and services supplied in Rwanda" (zero-rated and exempt supplies under the Law). Official gazette PDFs fetched from the amategeko.gov.rw API (`R4/rw/law/fetch/`, SHA256SUMS). Article 8(1)(d), before and after Law 009/2025 art. 1: “ibitabo, ibinyamakuru n’amagazeti” / “books, newspapers and journals”. Article 8(1)(b)(i): “serivisi zerekeye ubuzima n’ubuvuzi” (Law 009/2025 art. 1); the earlier text also exempts health and medical services. Art. 8(1)(k), both versions: “ibigori, umuceri” (maize, rice); identified grain includes hulled, milled and broken rice.

Law 011/2025 annex: "Beer whose local raw material content, excluding water, is at least 70% ... 40% ... Other beers 65% ... Wine whose local raw material content ... 40% ... Other wines 70% of the value of a litre not exceeding FRW 40,000 ... Lemonade, soda ... 39%"; art. 6 (b): "the tax base for a product manufactured in Rwanda ... is the selling price of the product" (taken as the value before excise and VAT). Grade B: in force from its publication (mid-2025; Law 050/2023 applied before) and the selling-price base read as the pre-tax value.
-/

namespace RwGlobal
open TaxKernel TaxKernel.Global

def vatX : Vat :=
  { name := "Value Added Tax", standard := 1800, reduced := 0, reduced2 := 0,
    threshold := 0,
    classOf := fun gd => match gd with
      | .books | .newspapers => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vatX_valid : TaxKernel.Global.Vat.wf vatX = true := by decide

def vat : Family := Family.withFamilyId ( MedicalVat.family vatX "Law 049/2023 arts. 4(b) (18%) and 8(1)(d) (books and newspapers exempt); Law 009/2025 art. 1 retains art. 8(1)(d)") RwGlobal.FamilyIds.fam5111ValueAddedTax

-- the standard rate as printed: 18 % inside a tax-inclusive 11800
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vatX.embedded { good := .other, amount := 11800 } == 1800
#guard vatX.embedded { good := .books, amount := 10000 } == 0
#guard vatX.embedded { good := .newspapers, amount := 10000 } == 0
def accises : List R4.Exc :=
  [ { good := .beer, name := "Excise duty (other beers)", advBp := 6500, vatBp := 1800, statute := "Law 011/2025 annex item 6 (65 %)" },
    { good := .wine, name := "Excise duty (other wines)", advBp := 7000, vatBp := 1800, statute := "Law 011/2025 annex item 8 (70 %)" },
    { good := .nonAlcoholic, name := "Excise duty (lemonade, soda)", advBp := 3900, vatBp := 1800, statute := "Law 011/2025 annex (39 %)" } ]
-- provenance: statute (Law 049/2023 art. 4(b): "or 18% for other goods and services supplied in Rwanda or imported"; law/fetch/vat2023.txt)
-- arithmetic: tax inside a tax-inclusive 1,180,000,000 at 18 % = 1,180,000,000 x 18 / 118 = 180,000,000
#guard vatX.standard == 1800
#guard vatX.embedded { good := .other, amount := 1180000000 } == 180000000
-- provenance: statute (Law 011/2025 annex items 6, 8, 3: "Other beers 65%", "Other wines 70%", "Lemonades, sodas and other juices 39%"; VAT 18 % by Law 049/2023 art. 4(b))
#guard accises.map (fun e => (e.advBp, e.vatBp)) == [(6500, 1800), (7000, 1800), (3900, 1800)]
def excise : Family := DeclaredExcise.family accises
-- Law 011/2025 annex item 6 (65 %): 10000 paid for 1 unit(s) at 5 % vol → 3337
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (R4.exciseCharges [{ good := .beer, name := "Excise duty (other beers)", advBp := 6500, vatBp := 1800, statute := "Law 011/2025 annex item 6 (65 %)" }] [{ good := .beer, amount := 10000, quantity := 1000, abvBp := 500 }] []).map (·.due) == [3337]
-- Law 011/2025 annex item 8 (70 %): 10000 paid for 1 unit(s) at 12 % vol → 3488
#guard (R4.exciseCharges [{ good := .wine, name := "Excise duty (other wines)", advBp := 7000, vatBp := 1800, statute := "Law 011/2025 annex item 8 (70 %)" }] [{ good := .wine, amount := 10000, quantity := 1000, abvBp := 1200 }] []).map (·.due) == [3488]
-- Law 011/2025 annex (39 %): 10000 paid for 1 unit(s) at 0 % vol → 2377
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (R4.exciseCharges [{ good := .nonAlcoholic, name := "Excise duty (lemonade, soda)", advBp := 3900, vatBp := 1800, statute := "Law 011/2025 annex (39 %)" }] [{ good := .nonAlcoholic, amount := 10000, quantity := 1000, abvBp := 0 }] []).map (·.due) == [2377]

def consumptionNotes (g : CanonGlobal) : List String :=
  if g.consumption.isEmpty then [] else
  [MedicalVat.basketNote g "VAT: books and newspapers are exempt; other zero-rated and exempt supplies are not separately classified", "Excise: unclassified retail baskets do not establish a domestic producer price or a qualifying local-content category"] ++ DeclaredExcise.notes g

end RwGlobal
