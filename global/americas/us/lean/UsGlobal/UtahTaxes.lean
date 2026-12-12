import UsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Utah: corporate franchise and income tax, state sales and use tax on household purchases, tax year 2026


Official text read (Utah Code on le.utah.gov, versioned files read 4 Dec 2026 from the laptop route; tax.utah.gov refuses):
- § 59-7-104 (C59-7-S104_2026050620260506.html, sha256 f58128fcd1afc86c): "(1) Each domestic and foreign corporation
  ... shall pay an annual tax to the state based on the corporation's Utah taxable income ... (2) The tax shall be 4.45%
  of a corporation's Utah taxable income. (3) The minimum tax a corporation shall pay under this chapter is $100."
  Amended by 2026 General Session Chapter 250, S.B. 60 (enrolled copy le.utah.gov/~2026/bills/sbillenr/SB0060.pdf, sha256
  fb07140ca79b8f19): "The tax shall be [4.5] 4.45%"; "Section 5. Retrospective operation. This bill has retrospective
  operation for a taxable year beginning on or after January 1, 2026."
- § 59-12-103 (C59-12-S103_2026050620260701.html, sha256 b0b7aad060f4bacf): (2)(a) on a taxable transaction "a state
  tax imposed on the transaction at a tax rate equal to the sum of: (A) 4.70%; (B) the rate specified in Subsection
  (6)(a)" plus the Part 20 supplemental state tax where the state imposes it, "and (ii) a local tax equal to the sum of
  the tax rates a county, city, or town imposes"; (6)(a) "The rate specified in this Subsection (6) is 0.15%"; (2)(c)
  food and food ingredients: "a state tax ... at a tax rate of 1.75%" plus the local taxes.

Optional inputs; a line without them is unchanged.

| Key | Provision |
|---|---|
| company `usState` "UT" with `utTaxableIncome` (or `corporateIncome`) | § 59-7-104 (4.45 %, minimum $100) |
| household or line `utPurchases` {`general`, `food`, `localRatePct` (the county/city/town rates where bought, general), `foodLocalRatePct`, `supplementalStateRatePct` (Part 20, where imposed)} | § 59-12-103 (2)(a), (2)(c), (6)(a) |
-/
namespace UsGlobal.UtahTaxes
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

/-- The object under `k`: household first, then the line's top level, then the company record. -/
def inputByName (g : CanonGlobal) (k : String) : Option Json :=
  if has g.household.raw k then some (g.household.raw.getObjValD k)
  else if has g.raw k then some (g.raw.getObjValD k)
  else
    let c := g.raw.getObjValD TaxKernel.K.«company».name
    if has c k then some (c.getObjValD k) else none

/-- `inputByName` on a declared key of kind `object` (kind-checked; `inputByName` is for keys computed at run time). -/
def input (g : CanonGlobal) (key : TaxKernel.InputKey) (_h : key.kind ∈ TaxKernel.objKinds := by decide) :
    Option Json :=
  inputByName g key.name

/-- A JSON number scaled by 10^4 (a percent given as e.g. 2.35 becomes 23500), half up. -/
def scaled4 (j : Json) (k : String) : Int :=
  match (j.getObjVal? k).toOption with
  | some (.num n) =>
    if n.exponent ≤ 4 then n.mantissa * ((10 : Int) ^ (4 - n.exponent))
    else divR .halfUp n.mantissa ((10 : Int) ^ (n.exponent - 4))
  | _ => 0

/-- § 59-7-104 (2026): 4.45 % of Utah taxable income, at least $100. -/
def corpTax (ti : Int) : Int := max 100 (divR .halfUp (pos ti * 445) 10000)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard corpTax 100000 == 4450
#guard corpTax 0 == 100
#guard corpTax 2000 == 100

def corporateCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.year != 2026 then [] else
  let c := g.raw.getObjValD TaxKernel.K.«company».name
  if TaxKernel.K.«usState».str c != "UT" || !(TaxKernel.K.«utTaxableIncome».has c || TaxKernel.K.«corporateIncome».has c) then [] else
  let ti := if TaxKernel.K.«utTaxableIncome».has c then TaxKernel.K.«utTaxableIncome».int c else TaxKernel.K.«corporateIncome».int c
  [charge .cit "Utah corporate franchise and income tax" (pos ti) id (fun x => corpTax x) (level := .state)
    (statute := s!"Utah Code § 59-7-104 as amended by 2026 S.B. 60 (taxable years from 1 January 2026): 4.45 % of Utah taxable income {ti}, minimum $100")]

def salesCharges (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«utPurchases» with
  | none => []
  | some o =>
    if g.year != 2026 then [] else
    let gen := pos (TaxKernel.K.«general».int o)
    let food := pos (TaxKernel.K.«food».int o)
    -- rates in 1e-6 (percent x 10^4)
    let supp := pos (scaled4 o "supplementalStateRatePct")
    let locGen := pos (scaled4 o "localRatePct")
    let locFood := pos (scaled4 o "foodLocalRatePct")
    let stateTax := divR .halfUp (gen * (47000 + 1500 + supp) + food * 17500) 1000000
    let localTax := divR .halfUp (gen * locGen + food * locFood) 1000000
    if gen + food == 0 then [] else
    [charge .salesTax "Utah sales and use tax on household purchases (state)" (gen + food) id (fun _ => stateTax) (level := .state)
      (statute := s!"Utah Code § 59-12-103 (2)(a)(i), (2)(c)(i), (6)(a) (2026): 4.70 % + 0.15 % (+ stated Part 20 supplemental {supp} millionths) on general purchases {gen} and 1.75 % on food and food ingredients {food}")] ++
    (if localTax == 0 then [] else
    [charge .salesTax "Utah sales and use tax on household purchases (local)" (gen + food) id (fun _ => localTax) (level := .local)
      (statute := s!"Utah Code § 59-12-103 (2)(a)(ii), (2)(c)(ii) (2026): the county, city and town rates where bought, as stated: general {locGen}, food {locFood} millionths")])

def family : Family :=
  { name := "1325 Utah corporate franchise tax and household sales and use tax",
    covers := [],
    run := fun _ g _ => corporateCharges g ++ salesCharges g }

def families : List Family := [family]

end UsGlobal.UtahTaxes
