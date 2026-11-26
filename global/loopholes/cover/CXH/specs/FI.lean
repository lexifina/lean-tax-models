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
    taxable := fun h _ => -num h "investmentLoanInterest",
    acts := [.add "interest" .income] },
  { key := "childEarnings", who := .child, name := "Lapsen oma tulovero",
    statute := "TVL 9 § (yleisesti verovelvollinen), 61 §",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] },
  { key := "taxFavouredAccountIncome", who := .household, name := "Dividends retained in a share savings account",
    statute := "Tuloverolaki 1535/1992 33 a § and 53 b § (dividends on shares held in an osakesäästötili form account returns; returns are taxable capital income when withdrawn)",
    taxable := fun h _ => 0 - min (pos (num h "taxFavouredAccountIncome")) (pos (num h "dividends")), acts := [.add "dividends" .income] } ]

def rules26 : List Rule := rules25

def disp25 : List DispRule := [
  { key := "acquiredBy", name := "Perintönä tai lahjana saadun omaisuuden hankintameno",
    statute := "TVL 47 § 1 mom. (perintö- tai lahjaverotusarvo; alle vuoden kuluessa myyty lahja: lahjoittajan hankintameno)",
    rw := fun d => basisRw (!(str d "acquiredBy" == "gift" && has d "heldMonths" && num d "heldMonths" < 12)) true true d } ]

def disp26 : List DispRule := disp25

end __NS__
