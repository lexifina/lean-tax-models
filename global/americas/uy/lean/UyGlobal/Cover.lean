import UyGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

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

def keyed (g : CanonGlobal) : Bool := TaxKernel.K.«foreignCapitalIncome».has g.household.raw

-- T.O. 2023 Titulo 7 arts. 6 num. 2, 24, 24-BIS, 37 lit. B (Ley 20.446 arts. 648, 649, 653, effective 1.1.2026):
-- Art. 24 closed on 31.12.2025; from 1.1.2026 Art. 24-BIS grants 0% (IRNR) for arrival year + 10 years only if
-- eligible (2-yr non-residence and >183 days/yr, >UI 12.5M real estate, or >=UI 625k/yr productive fund), then
-- optional 50% rate (600 bp) for 5 following years; otherwise 1200 bp (Art. 37 lit. B).
def rateBp (y : Nat) (a : Json) : Int :=
  let r := TaxKernel.K.«foreignIncomeRegime».str a
  if TaxKernel.K.«uyArt24BisEligible».has a then
    let arrY := TaxKernel.K.«residentSinceYear».int a
    let elig := TaxKernel.K.«uyArt24BisEligible».bool a
    if y ≥ 2026 && TaxKernel.K.«residentSinceYear».has a && arrY ≥ 2026 then
      if r == "exempt" && elig && (y : Int) ≤ arrY + 10 then 0
      else if r == "halfRate" && elig && (y : Int) > arrY + 10 && (y : Int) ≤ arrY + 15 then 600
      else 1200
    else
      if r == "exempt" && TaxKernel.K.«residentSinceYear».has a && (y : Int) ≤ arrY + 10 then 0
      else if r == "rate7" then 700
      else if r == "halfRate" && elig && TaxKernel.K.«residentSinceYear».has a && (y : Int) > arrY + 10 && (y : Int) ≤ arrY + 15 then 600
      else 1200
  else
    if r == "exempt" && TaxKernel.K.«residentSinceYear».has a && (y : Int) ≤ TaxKernel.K.«residentSinceYear».int a + 10 then 0
    else if r == "rate7" then 700 else 1200

def foreignF (y : Nat) : Family :=
  { name := "1100 IRPF on foreign capital income (optional input)", covers := [],
    run := fun _ g _ =>
      if g.entity == .company || !keyed g then [] else
      let x := pos (TaxKernel.K.«foreignCapitalIncome».int g.household.raw)
      let a := (arr (g.household.raw.getObjValD TaxKernel.K.«adults».name)).headD Json.null
      let r := rateBp y a
      let st := if TaxKernel.K.«uyArt24BisEligible».has a then
          s!"T.O. 2023 Titulo 7 arts. 6 num. 2, 24, 24-BIS, 37 lit. B (Ley 20.446 arts. 648, 649, 653, effective 1.1.2026): foreign capital income at 12 %; Art. 24-BIS new residents from 2026 (0 % for arrival year + 10 yrs if eligible; 6 % for 5 following yrs; Art. 24 closed 31.12.2025); rate applied {r} bp"
        else
          s!"Ley 18.083 (IRPF) as amended by Ley 18.718: foreign capital income of residents at 12 %; Ley 19.904 (2020), Decreto 163/020: new residents' option (no IRPF for the arrival year and ten more, or 7 %); rate applied {r} bp"
      [charge .pit "IRPF: rendimientos de capital del exterior" x id (fun b => divR .down (b * r) BP) (statute := st)] }

def wrapModel (y : Nat) (m : GlobalModel) : GlobalModel :=
  { m with families := m.families ++ [foreignF y],
           unsupported := fun a g => m.unsupported a g ++ (if keyed g then
             let a1 := (arr (g.household.raw.getObjValD TaxKernel.K.«adults».name)).headD Json.null
             if TaxKernel.K.«uyArt24BisEligible».has a1 then
               ["foreign capital income: foreign tax credit, dividends of Uruguayan-taxed entities, and Art. 24-BIS fixed annual tax option not applied"]
             else
               ["foreign capital income: changes for arrivals from 2026 not read; the foreign tax credit and the dividends of companies taxed in Uruguay not applied"]
           else []) }

-- O6C pins (13 Dec 2026). T.O. 2023 Título 7 art. 24-BIS (law/impo_todgi2023_t7_art37_24bis_o6.txt): «durante los
-- diez ejercicios fiscales siguientes»; «IRPF al 50 % ... durante los cinco ejercicios fiscales siguientes»; art. 37 B
-- «Restantes Rentas 12%»; art. 24 (law/todgi_t7_2024.txt) lit. b) 7 % and ten years for arrivals before 2026.
def pinA (r : String) (y0 : Int) (bis : Bool) : Json :=
  if bis then Json.mkObj [("uyArt24BisEligible", Json.bool true), ("residentSinceYear", toJson y0), ("foreignIncomeRegime", Json.str r)]
  else Json.mkObj [("residentSinceYear", toJson y0), ("foreignIncomeRegime", Json.str r)]
-- provenance: statute (art. 24-BIS: arrival 2026 + diez ejercicios = 2036 at 0 %; 2037 at the art. 37 B rate 12 %)
#guard rateBp 2036 (pinA "exempt" 2026 true) == 0
#guard rateBp 2037 (pinA "exempt" 2026 true) == 1200
-- provenance: statute (art. 24-BIS: 50 % of 12 % = 6 % for the cinco ejercicios 2037-2041; 2042 and 2036 at 12 %)
#guard rateBp 2037 (pinA "halfRate" 2026 true) == 600
#guard rateBp 2041 (pinA "halfRate" 2026 true) == 600
#guard rateBp 2042 (pinA "halfRate" 2026 true) == 1200
#guard rateBp 2036 (pinA "halfRate" 2026 true) == 1200
-- provenance: statute (art. 24: arrival 2020 + ten years = 2030 at 0 %, 2031 at 12 %; option lit. b) 7 %)
#guard rateBp 2030 (pinA "exempt" 2020 false) == 0
#guard rateBp 2031 (pinA "exempt" 2020 false) == 1200
#guard rateBp 2031 (pinA "rate7" 2020 false) == 700
#guard rateBp 2031 (pinA "other" 2020 false) == 1200
-- provenance: statute (arrival 2020 with the 24-BIS key present: same art. 24 years; 6 % for 2031-2035)
#guard rateBp 2031 (pinA "rate7" 2020 true) == 700
#guard rateBp 2030 (pinA "exempt" 2020 true) == 0
#guard rateBp 2031 (pinA "exempt" 2020 true) == 1200
#guard rateBp 2031 (pinA "halfRate" 2020 true) == 600
#guard rateBp 2035 (pinA "halfRate" 2020 true) == 600
#guard rateBp 2036 (pinA "halfRate" 2020 true) == 1200

end UyGlobal.Cover
