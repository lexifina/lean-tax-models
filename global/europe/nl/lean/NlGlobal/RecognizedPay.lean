import TaxKernel.Global2

namespace NlGlobal.RecognizedPay
open Lean TaxKernel TaxKernel.Global

/-- WetLB10(1): "Loon is al hetgeen uit een dienstbetrekking ... wordt genoten";
art13(1): "de waarde die daaraan in het economische verkeer kan worden toegekend";
art10a(1) supplies the option taxable event. WetIB3.81 incorporates this wage;
art8.1 includes current-employment wage in earned income; Wfsv8/16 use the wage
and work-and-home bases. Netherlands national,2025/2026 official dated texts,
original words, full hashes and conditions: ownnlb/X815c438d_law.json.
The existing employeeShareBenefit input already declares recognised ordinary
current-employment wage at that event, after applicable valuation/employee cost.
Put positive recognised share pay in wages before the annual assessment so its
income detail and all contribution bases describe the same remuneration. -/
def cents (j : Json) (key : String) : Int :=
  match j.getObjValD key with
  | .num n => n.mantissa * 100 / (10 : Int) ^ n.exponent
  | _ => 0

def adult (a : Json) : Json :=
  let share := cents a "employeeShareBenefit"
  if share <= 0 then a else
  let wages := match a.getObjValD "wagesExact" with
    | .num _ => cents a "wagesExact"
    | _ => intField a "wages" * 100
  let total := wages + share
  -- Consume only this recognised input; later concept layers must not book it
  -- again. Exact cents and the existing rounded contribution wage are retained.
  (((a.setObjVal! "wages" (toJson (numToInt ⟨total, 2⟩))).setObjVal!
    "wagesExact" (.num ⟨total, 2⟩)).setObjVal! "employeeShareBenefit" (toJson (0 : Int)))

def normalizeLine (line : String) : String :=
  match Json.parse line with
  | .error _ => line
  | .ok j =>
    match parseGlobal j with
    | .error _ => line
    | .ok g =>
      if g.entity != .household || !(g.year == 2025 || g.year == 2026) then line else
      let h := j.getObjValD "household"
      let people := arrField h "adults"
      if !(people.any (fun a => cents a "employeeShareBenefit" > 0)) then line else
      (j.setObjVal! "household" (h.setObjVal! "adults" (.arr (people.map adult)))).compress

end NlGlobal.RecognizedPay
