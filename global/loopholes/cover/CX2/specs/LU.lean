namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Luxembourg (L.I.R., loi modifiée du 4 décembre 1967 concernant l'impôt sur le revenu; texte coordonné au 1er janvier 2025) -/

def rules25 : List Rule := [
  { key := "assessmentUnit", who := .household, name := "Imposition individuelle des conjoints",
    statute := "L.I.R. art. 3 (imposition collective des époux) et art. 3ter (1)-(2) (sur demande conjointe, les conjoints sont imposés individuellement sur leur revenu imposable ajusté; imposition pure, the reallocation option not modelled); the children are attached to the first adult",
    taxable := fun h _ => if str h "assessmentUnit" == "separate" && flag h "married" then 1 else 0,
    acts := [.separate] },
  { key := "childInvestmentIncome", who := .child, name := "Revenus d'un enfant mineur imposés collectivement avec le contribuable",
    statute := "L.I.R. art. 4 (1) (le contribuable et ses enfants mineurs pour lesquels il obtient une modération d'impôt pour enfant et qui font partie de son ménage sont imposés collectivement)",
    taxable := fun c _ => if num c "age" < 18 then num c "childInvestmentIncome" else 0, acts := [.add "interest" .pit] },
  { key := "childInvestmentIncome", who := .child, name := "Impôt propre d'un enfant majeur sur ses revenus de capitaux",
    statute := "L.I.R. art. 4 (1) (seuls les enfants mineurs sont imposés collectivement); art. 2 (chaque personne physique résidente est contribuable)",
    taxable := fun c _ => if num c "age" ≥ 18 then num c "childInvestmentIncome" else 0, acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "Impôt propre de l'enfant sur sa rémunération",
    statute := "L.I.R. art. 4 (2) (les revenus que les enfants tirent d'une occupation salariée ne tombent pas sous l'imposition collective, même dans l'entreprise du contribuable, art. 46 n° 3)",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__
