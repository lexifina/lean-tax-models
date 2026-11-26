namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Finland (tuloverolaki 1535/1992; finlex.fi) -/

def rules25 : List Rule := [
  { key := "employeeShareBenefit", who := .adult, name := "Työsuhdeoptioiden etu",
    statute := "TVL 66 § (työsuhdeoptiosta saatu etu on ansiotuloa sitä käytettäessä)",
    taxable := fun a _ => let x := num a "employeeShareBenefit"; x, acts := [.add "wages" .pit] },
  { key := "terminationPayment", who := .adult, name := "Tulovero erorahasta",
    statute := "TVL 61 § (palkka ja muu etuus työsuhteesta, myös erokorvaus); ei TyEL-maksua (TyEL 71 §)",
    taxable := fun a _ => num a "terminationPayment", acts := [.add "wages" .pit] },
  { key := "homeLoanInterest", who := .household, name := "Asuntolainan korot",
    statute := "TVL 58 § 1 mom. (asuntolainan korot eivät ole vähennyskelpoisia verovuodesta 2023)",
    taxable := fun h _ => num h "homeLoanInterest", acts := [] },
  { key := "investmentLoanInterest", who := .household, name := "Tulonhankintalainan korot: alijäämähyvitys",
    statute := "TVL 58 § (tulonhankintavelan korot vähennetään pääomatuloista), 131 § (alijäämähyvitys 30 % ansiotulojen verosta, enintään 1 400 euroa, lisäksi 400 euroa yhdestä ja 800 euroa kahdesta tai useammasta alaikäisestä lapsesta)",
    taxable := fun h _ => min (num h "investmentLoanInterest") ((1400 + 400 * min 2 (arr h "children").length) * 10 / 3),
    acts := [.credit "Alijäämähyvitys" 3000 (-1) false] },
  { key := "childEarnings", who := .child, name := "Lapsen oma tulovero",
    statute := "TVL 9 § (yleisesti verovelvollinen), 61 §",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] } ]

def rules26 : List Rule := rules25

def disp25 : List DispRule := [
  { key := "acquiredBy", name := "Perintönä tai lahjana saadun omaisuuden hankintameno",
    statute := "TVL 47 § 4 mom. (hankintamenona perintö- tai lahjaverotuksessa käytetty arvo)",
    rw := basisRw true true true } ]

def disp26 : List DispRule := disp25

end __NS__
