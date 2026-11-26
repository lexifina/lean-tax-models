namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Egypt (Income Tax Law 91/2005; Law 6/2025 on incentives for enterprises with turnover up to EGP 20 million) -/

/-- Law 6/2025: tax on annual turnover by its size (from 1 March 2025). -/
def egRate (r : Int) : Int :=
  if r < 500000 then 40 else if r < 2000000 then 50 else if r < 3000000 then 75 else if r < 10000000 then 100 else 150

def egSimple (a : Json) : Bool := flag a "simplifiedRegime" && num a "businessRevenue" ≤ 20000000

def rules25 : List Rule := [
  { key := "businessRevenue", who := .adult, name := "Income tax on commercial and industrial activity",
    statute := "Income Tax Law 91/2005 arts. 17-21 (net profit of commercial and industrial activity), art. 8",
    taxable := fun a _ => if egSimple a then 0 else pos (num a "businessRevenue" - num a "businessCosts"), acts := [.add "selfEmployment" .pit] },
  { key := "businessRevenue", who := .adult, name := "Simplified tax on turnover of a small enterprise",
    statute := "Law 6/2025 arts. 1, 10, 16 (in force 1 March 2025; turnover up to EGP 20 million: 0.4 % below 500,000, 0.5 % to 2 million, 0.75 % to 3 million, 1 % to 10 million, 1.5 % to 20 million)",
    taxable := fun a _ => if egSimple a then bp (num a "businessRevenue") (egRate (num a "businessRevenue")) else 0,
    acts := [.flat "Simplified turnover tax" 10000] },
  { key := "childEarnings", who := .child, name := "The child's own salary tax",
    statute := "Income Tax Law 91/2005 arts. 1, 6, 8",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

-- statutory values checked against the printed tables
#guard egRate 2500000 == 75

end __NS__
