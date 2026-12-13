import ArGlobal.Capital
import ArGlobal.Y2026.PitLine
import TaxKernel.Global2
import TaxKernel.Keys

/-!
# Argentina 2026: capital income stacked on the 2026 PIT, builder B16 (research ar 0, reviewer R1, A)

The 2025 family (`ArGlobal.Capital.capF`, AmerCommon `stackFamily`) routes a line's additional interest, dividends, rent
and long-held listed-share gains into the 1.x household and charges the 1.x income tax on them (`stackedTax`). The 1.x
model taxes only rent (art. 94 scale); interest, dividends and gains are excluded by it in both years.

Ley 27.802 (B.O. 6.3.2026; y2026/research/src/ar/r1/ley27802.htm, sha256 0757bbc5...):
* art. 192 substitutes LIG (t.o. 2019) art. 26 n): "con efectos para los ejercicios o años fiscales que se inicien a
  partir del 1° de enero de 2026, las ganancias derivadas del alquiler de inmuebles con destino a casa habitación" are
  exempt. Whether the let property is a dwelling is read from the line's `"property"."use"` (kernel 2.15.0, API.md
  §4e.17): `"residential"`: the rent is exempt; another use: the rent is stacked on the 2026 PIT as in 2025; absent or
  unreadable: the rent is not computed and listed (never charged as if exempt or taxed).
* art. 191 widens art. 26 h) from "plazo fijo en moneda nacional" to any "plazo fijo": no effect on the model, whose
  1.x line taxes no interest in either year.
The 2026 rates are the PIT's: the routed items are stacked on `pitLine26` (Ley 20.628 art. 30 amounts for 2026).
-/

namespace ArGlobal.Y2026.Capital
open TaxKernel TaxKernel.Global AmerCommon ArGlobal

-- The 2026 income tax of a household (the 2026 PIT line), for stacking.
/-- The line with the key that makes the copy tax the household's rentalIncome (stacking only: the PIT line itself leaves rent out, art. 26 n)). -/
def flagRent (j : Lean.Json) : Lean.Json :=
  match j with
  | .obj _ => j.setObjVal! TaxKernel.K.«arRentStacked».name (Lean.Json.bool true)
  | _ => j
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard flagRent Lean.Json.null == Lean.Json.null

def pitOf26 (args : List String) (c : HouseholdLine) : Int := jsonIncomeTax (ArGlobal.Y2026.pitLine26 args (flagRent c.raw))

/-- The household without its own rentalIncome (that rent is stacked, when it is taxed at all). -/
def noRent (c : HouseholdLine) : HouseholdLine :=
  { c with rentalIncome := 0, raw := match c.raw with | .obj _ => c.raw.setObjVal! TaxKernel.K.«rentalIncome».name (Lean.toJson (0 : Int)) | _ => c.raw }

/-- The use of the let property as the line gives it: `some true` a dwelling (residential), `some false` another use,
`none` absent or unreadable. -/
def rentResidential (g : CanonGlobal) : Option Bool :=
  match readPropUse g.raw with
  | .text s => some (s == "residential")
  | _ => none

def rentOf (g : CanonGlobal) : Int := isum ((g.incomes.filter (·.kind == .rent)).map (·.amount)) + g.household.rentalIncome

/-- The items routed in 2026: as in 2025, rent only when the line says the let property is not a dwelling. -/
def routed26 (g : CanonGlobal) : HouseholdAdd :=
  let a := routedAdd g
  { a with rentalIncome := if rentResidential g == some false then a.rentalIncome + g.household.rentalIncome else 0 }

def st26 : String :=
  "LIG (t.o. 2019) art. 94 scale on the 2026 PIT line (pitLine26: Ley 20.628 art. 30 amounts for 2026, stackedTax); art. 26 n) as substituted by Ley 27.802 art. 192 (B.O. 6.3.2026): rent of property let as casa habitación exempt for fiscal years from 1.1.2026, so rent is stacked only when \"property\".\"use\" is not residential; art. 26 h) (Ley 27.802 art. 191): interest on any plazo fijo exempt (the 1.x line taxes no interest in either year) (research ar 0, reviewer R1, A; builder B16)"

def capF26 : Family :=
  { name := "1100 capital income and gains stacked on the 1.x model", covers := [],
    run := fun args g _ =>
      if g.entity == .company then [] else
      let a := routed26 g
      let tot := a.capitalGains + a.interest + a.dividends + a.rentalIncome
      if tot == 0 then [] else
      [charge .pit "Income tax on additional capital income and gains (1.x model, stacked)" tot id
        (fun _ => stackedTax (pitOf26 args) (noRent g.household) a) (event := "capital income") (statute := st26)] }

def families : List Family := [capF26]

/-- 2026 notes on additional rent: exempt (a dwelling), or not computed when the line does not give the use. -/
def notes26 (g : CanonGlobal) : List String :=
  if g.entity == .company || rentOf g == 0 then [] else
  match readPropUse g.raw with
  | .text s => if s == "residential" then ["1100 rent: the let property is residential (\"property\".\"use\"): rent of a dwelling let as casa habitación is exempt from 1.1.2026 (LIG art. 26 n), Ley 27.802 art. 192)"] else []
  | .bad v => ["1100 rent: not computed: input unreadable (\"property\".\"use\": " ++ v ++ "): from 1.1.2026 rent of a dwelling let as casa habitación is exempt (LIG art. 26 n), Ley 27.802 art. 192), other rent is taxed"]
  | _ => ["1100 rent: not computed: input absent (\"property\".\"use\"): from 1.1.2026 rent of a dwelling let as casa habitación is exempt (LIG art. 26 n), Ley 27.802 art. 192), other rent is taxed"]

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
/-- An employee with `w` of wages and `r` of additional rent; `use` the let property's use ("" = not given). -/
def hhR (w r : Int) (use : String) : CanonGlobal :=
  gl ("{\"id\":\"r\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"r\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":" ++ toString w ++
      "}]},\"incomes\":[{\"kind\":\"rent\",\"amount\":" ++ toString r ++ "}]" ++
      (if use == "" then "" else ",\"property\":{\"use\":\"" ++ use ++ "\"}") ++ "}")
def dues (fs : List Family) (g : CanonGlobal) : List Int := (fs.flatMap fun f => f.run [] g []).map (·.due)

-- Commercial rent on wages: employee contributions use the same ceiling for all three components.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues families (hhR 60000000 12000000 "commercial") == [2445546]
#guard dues ArGlobal.Capital.families (hhR 60000000 12000000 "commercial") == [3298071]
-- on wages of 30 000 000: 212 854 in 2026 (the 2026 deductions), 982 326 in 2025
#guard dues families (hhR 30000000 12000000 "commercial") == [212854]
#guard dues ArGlobal.Capital.families (hhR 30000000 12000000 "commercial") == [982326]
-- the same rent from a dwelling: exempt from 2026 (art. 26 n)), taxed in 2025
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues families (hhR 60000000 12000000 "residential") == []
#guard dues ArGlobal.Capital.families (hhR 60000000 12000000 "residential") == [3298071]
#guard (notes26 (hhR 60000000 12000000 "residential")).length == 1
-- the use not given: nothing charged, listed not computed; an unreadable use: listed with its value
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues families (hhR 60000000 12000000 "") == []
#guard (notes26 (hhR 60000000 12000000 "")).all (·.startsWith "1100 rent: not computed: input absent")
#guard (notes26 (hhR 60000000 12000000 "castle")).all (·.startsWith "1100 rent: not computed: input unreadable")
#guard notes26 (hhR 60000000 12000000 "commercial") == []
-- the household's own rentalIncome (builder B17): the PIT line leaves it out; the stacked family taxes it only for a property that is not a dwelling
def hhOwn (w r : Int) (use : String) : CanonGlobal :=
  gl ("{\"id\":\"r\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"r\",\"year\":2026,\"rentalIncome\":" ++ toString r ++ ",\"adults\":[{\"age\":40,\"wages\":" ++ toString w ++
      "}]}" ++ (if use == "" then "" else ",\"property\":{\"use\":\"" ++ use ++ "\"}") ++ "}")
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues families (hhOwn 60000000 12000000 "commercial") == [2445546]
#guard dues families (hhOwn 60000000 12000000 "residential") == []
#guard dues families (hhOwn 60000000 12000000 "") == []
#guard (notes26 (hhOwn 60000000 12000000 "residential")).length == 1
#guard jsonIncomeTax (ArGlobal.Y2026.pitLine26 [] (hhOwn 60000000 12000000 "commercial").household.raw) == jsonIncomeTax (ArGlobal.Y2026.pitLine26 [] (hhOwn 60000000 0 "commercial").household.raw)

-- a company line: nothing
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (capF26.run [] { id := "k", household := { id := "k" }, entity := .company } []).length == 0

end ArGlobal.Y2026.Capital
