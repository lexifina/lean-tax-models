namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Hungary (1995. évi CXVII. törvény (Szja tv.); 2012. évi CXLVII. törvény (Katv.); njt.hu) -/

def rules25 : List Rule := [
  { key := "terminationPayment", who := .adult, name := "Végkielégítés adója és járuléka",
    statute := "Szja tv. 24. § (1) a) (nem önálló tevékenységből származó jövedelem, a végkielégítés is); Tbj. 27. § (1) (járulékalap); Szja tv. 29/F. § (2) b) (a törvényes végkielégítést meghaladó rész nem jogosult a fiatalok kedvezményére)",
    taxable := fun a _ => num a "terminationPayment", acts := [.add "wages" .income] },
  { key := "businessRevenue", who := .adult, name := "Kisadózó vállalkozók tételes adója",
    statute := "2022. évi XIII. törvény 2-3. § (kisadózó), 8. § (1), (4) (havi 50 000 Ft; 18 millió Ft feletti bevétel 40 %-a)",
    taxable := fun a _ => if flag a "simplifiedRegime" then num a "businessRevenue" else 0, acts := [.alias "kataRevenue"] },
  { key := "businessRevenue", who := .adult, name := "Egyéni vállalkozói jövedelem (vállalkozói kivét)",
    statute := "Szja tv. 49/A-49/C. § (vállalkozói kivét, 9%-os vállalkozói jövedelemadó és vállalkozói osztalékalap külön kezelendő; a native selfEmployment átalányadózást használ)",
    taxable := fun a _ => if flag a "simplifiedRegime" then 0 else pos (num a "businessRevenue" - num a "businessCosts"),
    acts := [.add "selfEmployment" .income] },
  { key := "childInvestmentIncome", who := .child, name := "A gyermek kamatjövedelmének adója",
    statute := "Szja tv. 1. §, 65. § (kamatjövedelem 15 %); Szocho tv. (13 %)",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "A gyermek bérjövedelmének adója és járuléka",
    statute := "Szja tv. 1. §, 24. §; 29/F. § (25 év alattiak kedvezménye)",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] },
  { key := "taxFavouredAccountIncome", who := .household, name := "Income from a long-term investment contract held for the five-year period (interest)",
    statute := "Szja tv. 67/B. § (tartós befektetésből származó jövedelem: az ötéves lekötési időszak utolsó napján megállapított lekötési hozam után az adó mértéke nulla százalék)",
    taxable := fun h _ => 0 - min (pos (num h "taxFavouredAccountIncome")) (pos (num h "interest")), acts := [.add "interest" .income] },
  { key := "taxFavouredAccountIncome", who := .household, name := "Income from a long-term investment contract held for the five-year period (dividends)",
    statute := "Szja tv. 67/B. § (tartós befektetésből származó jövedelem: az ötéves lekötési időszak utolsó napján megállapított lekötési hozam után az adó mértéke nulla százalék)",
    taxable := fun h _ => 0 - min (pos (num h "taxFavouredAccountIncome" - pos (num h "interest"))) (pos (num h "dividends")), acts := [.add "dividends" .income] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__
