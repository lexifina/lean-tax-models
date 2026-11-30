import UsGlobal.Pit
/-!
# Iowa school district income surtax and county EMS income surtax (usbaws1, 30 Nov 2026)

Official text read (legis.iowa.gov Iowa Code 2026, fetched 2026-11-30 with lawget; § 257.21 sha256 first 8 hex ba98f6b4):
- § 257.21: the instructional support income surtax is imposed "on the state individual income tax" of each
  individual "residing in the school district on December 31 of the year"; "state individual income tax" means the
  tax computed under § 422.5 less the nonrefundable credits (Form IA 1040 line 18; the surtax is line 19).
- § 257.29: educational improvement income surtax, same base, where the voters approve it.
- § 298.2: physical plant and equipment levy, which may include an income surtax component on the same base.
- § 298.14: the income surtaxes of a school district together "shall not exceed twenty percent".
- § 422D.1, § 422D.2: a county may impose, on voter approval, an emergency medical services income surtax on the
  same state income tax base "not to exceed one percent".
The rates are set by each district and county; they are not in the statute and the Department's rate table
(tax.iowa.gov), so the rate is an input. Years in force: 2025 and 2026 (the same text).

| Key (household) | Meaning |
|---|---|
| `usState` = "IA" | Iowa resident on December 31 |
| `iaSchoolSurtaxPct` | combined percentage of all school district surtaxes of the district of residence on 31 Dec (capped at 20, § 298.14) |
| `iaEmsSurtaxPct` | county EMS surtax percentage (capped at 1, § 422D.2) |
| `iaStateTaxAfterCredits` | IA 1040 line 18; else recomputed for a full-year single wage-only filer as UsGlobal/States.lean iaCharges |
-/
namespace UsGlobal.IaSurtaxes
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def hr (g : CanonGlobal) : Json := g.household.raw
def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

/-- § 422.5(1)(a) 3.8 %, (2)(a) single 9,000 floor, § 422.12(2)(a)(1) 40 credit; federal standard deduction 15,750
(2025) / 16,100 (2026) as in UsGlobal/States.lean iaCharges. -/
def iaSingleTax (year agi : Int) : Int :=
  let ded : Int := if year == 2026 then 16100 else 15750
  let taxable := pos (agi - ded)
  let grossTax := if agi <= 9000 then 0 else min (divR .down (taxable * 380) 10000) (agi - 9000)
  pos (grossTax - min grossTax 40)

def base (g : CanonGlobal) : Option Int :=
  let h := hr g
  if has h "iaStateTaxAfterCredits" then some (pos (intField h "iaStateTaxAfterCredits"))
  else if !g.household.married && g.household.children.isEmpty && g.incomes.isEmpty then
    some (iaSingleTax g.year g.household.gross)
  else none

/-- percentage given as a JSON number (e.g. 3.5) in hundredths of a per cent -/
def pctH (h : Json) (k : String) : Int :=
  match h.getObjVal? k with
  | .ok (.num n) => (n.mantissa * 100) / (10 ^ n.exponent : Int)
  | _ => 0

def charges (g : CanonGlobal) : List Charge :=
  let h := hr g
  if (g.year != 2025 && g.year != 2026) || strField h "usState" != "IA" || !boolField h "resident" true then [] else
  match base g with
  | none => []
  | some b =>
    let sch := min 2000 (pos (pctH h "iaSchoolSurtaxPct"))
    let ems := min 100 (pos (pctH h "iaEmsSurtaxPct"))
    (if has h "iaSchoolSurtaxPct" then
      [charge .pit "Iowa school district income surtax" b id (fun x => divR .down (x * sch) 10000) (level := .local)
        (statute := s!"Iowa Code §§ 257.21, 257.29, 298.2 (surtax on the state income tax after nonrefundable credits, district of residence on 31 Dec), § 298.14 (20 % cap); rate {sch} hundredths of a per cent (input); {g.year}")]
     else []) ++
    (if has h "iaEmsSurtaxPct" then
      [charge .pit "Iowa county emergency medical services income surtax" b id (fun x => divR .down (x * ems) 10000) (level := .local)
        (statute := s!"Iowa Code §§ 422D.1, 422D.2 (EMS income surtax, at most 1 %); rate {ems} hundredths of a per cent (input); {g.year}")]
     else [])

def family : Family :=
  { name := "1320 Iowa local income surtaxes",
    covers := [.pit],
    run := fun _ g _ => charges g }

def families : List Family := [family]

-- hand figure: single wages 80,000, 2025: (80,000 - 15,750) x 3.8 % = 2,441.50 -> 2,441; less 40 = 2,401
#guard iaSingleTax 2025 80000 == 2401
end UsGlobal.IaSurtaxes
