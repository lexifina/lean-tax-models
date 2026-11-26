import TaxKernel.Global2
import R4Common

/-!
# Rwanda 2025: VAT (5111) and excises (5121) (generated from `R4/specs/rw.json`)

Sources: Official Gazette texts (trilingual) (law027_2022.txt, law051_2023.txt, law014_2025.txt). VAT Law 049/2023 and Excise Law 011/2025 fetched from apis.amategeko.gov.rw (documents-files/4497, /10055).

Law 049/2023 art. 4: "... (b) or 18% for other goods and services supplied in Rwanda" (zero-rated and exempt supplies under the Law). Official gazette PDFs fetched from the amategeko.gov.rw API.

Law 011/2025 annex: "Beer whose local raw material content, excluding water, is at least 70% ... 40% ... Other beers 65% ... Wine whose local raw material content ... 40% ... Other wines 70% of the value of a litre not exceeding FRW 40,000 ... Lemonade, soda ... 39%"; art. 6 (b): "the tax base for a product manufactured in Rwanda ... is the selling price of the product" (taken as the value before excise and VAT). in force from its publication (mid-2025; Law 050/2023 applied before) and the selling-price base read as the pre-tax value.
-/

namespace RwGlobal
open TaxKernel TaxKernel.Global

def vatX : Vat :=
  { name := "Value Added Tax", standard := 1800, reduced := 0, reduced2 := 0,
    threshold := 0,
    classOf := fun gd => match gd with
      | _ => .standard }

def vat : Family := R4.vatFamily vatX "Law Nº 049/2023 of 05/09/2023 art. 4 (b) (18 %); Law Nº 009/2025 of 27/05/2025 does not change the rate"

-- the standard rate as printed: 18 % inside a tax-inclusive 11800
#guard vatX.embedded { good := .other, amount := 11800 } == 1800
def accises : List R4.Exc :=
  [ { good := .beer, name := "Excise duty (other beers)", advBp := 6500, vatBp := 1800, statute := "Law 011/2025 annex item 6 (65 %)" },
    { good := .wine, name := "Excise duty (other wines)", advBp := 7000, vatBp := 1800, statute := "Law 011/2025 annex item 8 (70 %)" },
    { good := .nonAlcoholic, name := "Excise duty (lemonade, soda)", advBp := 3900, vatBp := 1800, statute := "Law 011/2025 annex (39 %)" } ]
/-- OfficialLaw011/2025arts4/6/19annex: qualifieddomesticproducerpriceexcludingVAT, localrawmaterials>=70%beer/wine40%,whisky60%; othersbeer65%,wine/whisky70%below40000/150000FRWperL. Cigarettes36%retailtaxinclusive+230FRW/20pack; petrol183/diesel150FRW/L. NewdeclaredpathsDecember2025only; initialpublicationday andhigherpricecap interpretationnotextended. https://apis.amategeko.gov.rw/documents-files/10055 Caller supplies the complete legal base and stated classification. -/
def declaredDuty2025 (g : CanonGlobal) (s : Spend) (x : SpendX) : Option Int :=
  if g.year != 2025 || s.amount < 0 || s.quantity < 0 then none else
  if x.imported || x.date < "2025-12-01" || x.date > "2025-12-31" then none else
  if (s.good == .beer || s.good == .wine || s.good == .spirits) &&
     (x.sub == "statutoryExciseValue" || x.sub == "local70StatutoryValue") then
    let localRaw := x.sub == "local70StatutoryValue"
    let bp := if localRaw then (if s.good == .spirits then 60 else 40) else (if s.good == .beer then 65 else 70)
    if !localRaw && ((s.good == .wine && s.amount * 1000 > s.quantity * 40000) ||
       (s.good == .spirits && s.amount * 1000 > s.quantity * 150000)) then none
    else some (divR .down (s.amount * bp) 100)
  else if s.good == .cigarettes && x.sub == "retailPrice20Pack" then
    some (divR .down (s.amount * 36 * 200 + s.quantity * 230) 20000)
  else if (s.good == .petrol || s.good == .diesel) && x.sub == "statutoryExciseValue" then
    some (divR .down (s.quantity * (if s.good == .petrol then 183 else 150)) 1000)
  else none

def declaredCharges2025 (g : CanonGlobal) : List Charge :=
  (consumptionX g).flatMap fun (s,x) =>
    match declaredDuty2025 g s x with
    | some due => [charge .excise "Excise: declared statutory facts" s.amount id (fun _ => due)
        (event := "taxable release") (bearer := .consumer)
        (statute := "OfficialLaw011/2025arts4/6/19annex: qualifieddomesticproducerpriceexcludingVAT, localrawmaterials>=70%beer/wine40%,whisky60%; othersbeer65%,wine/whisky70%below40000/150000FRWperL. Cigarettes36%retailtaxinclusive+230FRW/20pack; petrol183/diesel150FRW/L. NewdeclaredpathsDecember2025only; initialpublicationday andhigherpricecap interpretationnotextended. https://apis.amategeko.gov.rw/documents-files/10055")]
    | none => R4.exciseCharges accises [s] (strList g.raw "importedGoods")

def excise : Family :=
  { (R4.exciseFamily "Excise duty" accises) with run := fun _ g _ => declaredCharges2025 g }
-- Law 011/2025 annex item 6 (65 %): 10000 paid for 1 unit(s) at 5 % vol → 3337
#guard (R4.exciseCharges [{ good := .beer, name := "Excise duty (other beers)", advBp := 6500, vatBp := 1800, statute := "Law 011/2025 annex item 6 (65 %)" }] [{ good := .beer, amount := 10000, quantity := 1000, abvBp := 500 }] []).map (·.due) == [3337]
-- Law 011/2025 annex item 8 (70 %): 10000 paid for 1 unit(s) at 12 % vol → 3488
#guard (R4.exciseCharges [{ good := .wine, name := "Excise duty (other wines)", advBp := 7000, vatBp := 1800, statute := "Law 011/2025 annex item 8 (70 %)" }] [{ good := .wine, amount := 10000, quantity := 1000, abvBp := 1200 }] []).map (·.due) == [3488]
-- Law 011/2025 annex (39 %): 10000 paid for 1 unit(s) at 0 % vol → 2377
#guard (R4.exciseCharges [{ good := .nonAlcoholic, name := "Excise duty (lemonade, soda)", advBp := 3900, vatBp := 1800, statute := "Law 011/2025 annex (39 %)" }] [{ good := .nonAlcoholic, amount := 10000, quantity := 1000, abvBp := 0 }] []).map (·.due) == [2377]

def consumptionNotes (g : CanonGlobal) : List String :=
  if g.consumption.isEmpty then [] else
  ["VAT 18 %; zero-rated and exempt supplies (Law 049/2023 annexes) not separated from the basket lines", "Law 011/2025: beer and wine with at least 70 % local raw material are at 40 % (not separable); spirits, tobacco, fuel and the pre-publication Law 050/2023 rates not modelled"]

end RwGlobal
