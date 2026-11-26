import UyGlobal.Pit

/-!
# Uruguay: optional inputs read by the 2025 model and the 2026 key (absent by default)

| Key | Provision |
|---|---|
| household `foreignCapitalIncome`; adult 1 `residentSinceYear`, `foreignIncomeRegime` ("exempt" / "rate7") | Ley 18.083 (IRPF) as amended by Ley 18.718 (foreign capital income of residents, 12 %); Ley 19.904 (2020) and Decreto 163/020: a new resident may opt for no IRPF on foreign capital income in the year of arrival and the ten following years, or for 7 % on it permanently |

A line without these keys gives the same output as before (`cover/WA/compat/UY.txt`).
-/

namespace UyGlobal.Cover
open TaxKernel TaxKernel.Global UyGlobal Lean

def arr (j : Json) : List Json := match j with | .arr a => a.toList | _ => []
def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok .null => false | .ok _ => true | .error _ => false

def keyed (g : CanonGlobal) : Bool := has g.household.raw "foreignCapitalIncome"

def rateBp (y : Nat) (a : Json) : Int :=
  let r := strField a "foreignIncomeRegime"
  if r == "exempt" && has a "residentSinceYear" && (y : Int) ≤ intField a "residentSinceYear" + 10 then 0
  else if r == "rate7" then 700 else 1200

def foreignF (y : Nat) : Family :=
  { name := "1100 IRPF on foreign capital income (optional input)", covers := [],
    run := fun _ g _ =>
      if g.entity == .company || !keyed g then [] else
      let x := pos (intField g.household.raw "foreignCapitalIncome")
      let a := (arr (g.household.raw.getObjValD "adults")).headD Json.null
      let r := rateBp y a
      [charge .pit "IRPF: rendimientos de capital del exterior" x id (fun b => divR .down (b * r) BP)
        (statute := s!"Ley 18.083 (IRPF) as amended by Ley 18.718: foreign capital income of residents at 12 %; Ley 19.904 (2020), Decreto 163/020: new residents' option (no IRPF for the arrival year and ten more, or 7 %); rate applied {r} bp")] }

def wrapModel (y : Nat) (m : GlobalModel) : GlobalModel :=
  { m with families := m.families ++ [foreignF y],
           unsupported := fun a g => m.unsupported a g ++ (if keyed g then ["foreign capital income: changes for arrivals from 2026 not read; the foreign tax credit and the dividends of companies taxed in Uruguay not applied"] else []) }

end UyGlobal.Cover
