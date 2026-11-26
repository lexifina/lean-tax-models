namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Morocco (Code Général des Impôts; tax.gov.ma) -/

def maAe (a : Json) : Bool :=
  flag a "simplifiedRegime" &&
    (if str a "businessActivity" == "goods" then num a "businessRevenue" ≤ 500000 else num a "businessRevenue" ≤ 200000)

def rules25 : List Rule := [
  { key := "businessRevenue", who := .adult, name := "IR sur revenus professionnels (résultat net réel)",
    statute := "CGI art. 30, 32-33 (revenus professionnels: résultat net)",
    taxable := fun a _ => if maAe a then 0 else pos (num a "businessRevenue" - num a "businessCosts"), acts := [.add "selfEmployment" .pit] },
  { key := "businessRevenue", who := .adult, name := "IR de l'auto-entrepreneur",
    statute := "CGI art. 42 ter (auto-entrepreneur: chiffre d'affaires jusqu'à 500 000 DH pour les activités commerciales, industrielles et artisanales, 200 000 DH pour les prestations de services), art. 73 III (0,5 % et 1 % du chiffre d'affaires)",
    taxable := fun a _ => if maAe a then bp (num a "businessRevenue") (if str a "businessActivity" == "goods" then 50 else 100) else 0,
    acts := [.flat "IR auto-entrepreneur" 10000] },
  { key := "childEarnings", who := .child, name := "IR de l'enfant sur ses salaires",
    statute := "CGI art. 22, 56",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__
