import UsGlobal.Pit
import UsGlobal.CapitalX
import UsGlobal.FamilyIds

/-!
# United States 2025: capital income and gains of households (1100), all disposals, stacked on the 1.x model

Sources: 26 U.S.C. § 1 (h), § 121, § 1222 (Cornell LII, fetched 2026-11-21; `us/law/`). § 1222: a "short-term capital
gain" is gain "from the sale or exchange of a capital asset held for not more than 1 year"; long-term above 1 year.
§ 1 (h) taxes net long-term gains at the preferential rates (the 1.x model's `capitalGains`, which holds long-term
gains); short-term gains are ordinary income: routed into the 1.x model's `interest` (taxed at the ordinary rates as
interest is: an accounting convention with the same tax). § 121 (b) (1): the gain on a principal residence "shall not
exceed $250,000" of exclusion ($500,000 on certain joint returns): $250,000 is excluded per main-home sale, and
$500,000 for a married couple (§ 121 (b) (2) (A): a joint return, either spouse meeting the ownership test and both the
use test, taken as met; the federal model files married couples jointly). Grade B.
-/

namespace UsGlobal.Capital
open TaxKernel TaxKernel.Global AmerCommon UsGlobal

def homeExcl : Int := 250000
/-- § 121 (a): the exclusion requires ownership and use as the principal residence for periods aggregating 2 years or
more during the 5 years ending on the sale: ownership from `heldMonths` (at least 24); use taken as met for a disposal
flagged `mainHome` that meets the ownership test -/
def homeTestsMet (d : Disposal) : Bool := d.mainHome && d.kind == .home && decide (d.heldMonths ≥ 24)
def gainAfterHome (d : Disposal) (excl : Int := homeExcl) : Int := if homeTestsMet d then pos (d.gain - excl) else d.gain
/-- § 121 (b) (2) (A): $500,000 on a joint return -/
def jointExcl (g : CanonGlobal) : Int := if g.household.married then 500000 else homeExcl
-- 26 U.S.C. §§ 61(a)(8), 72(e)(2)(B)(i), 1411(c)(1)(A)(i): nonqualified annuity income in top-level incomes[] is ordinary investment income stacked alongside interest (2025 & 2026).
-- 26 U.S.C. § 61 (a) (G-gfr2b-US, 2026-11-30): top-level records also stated in the household's own `incomes` (which the 1.x line already includes) are stacked once only (`CapitalX.routedOnce`, `CapitalX.annuityOnce`).
def addAll (g : CanonGlobal) : HouseholdAdd :=
  { CapitalX.routedOnce g with
    capitalGains := pos (isum ((g.disposals.filter fun d => decide (d.heldMonths > 12)).map (gainAfterHome · (jointExcl g)))),
    interest := (CapitalX.routedOnce g).interest + pos (isum ((g.disposals.filter fun d => decide (d.heldMonths ≤ 12)).map (gainAfterHome · (jointExcl g)))) + CapitalX.annuityOnce g }
def capF : Family :=
  { name := "1100 capital income and gains (all disposals) stacked on the 1.x model", id := some UsGlobal.FamilyIds.capitalGains, covers := [],
    run := fun args g _ =>
      if g.entity == .company then [] else
      if CapitalX.isExtended g then CapitalX.charges (pitOf args) g (CapitalX.xAdd 2025 g) "Income tax on additional capital income and gains (1.x model, stacked)" else
      let a := addAll g
      let tot := a.capitalGains + a.interest + a.dividends + a.rentalIncome
      if tot == 0 then [] else
      [charge .pit "Income tax on additional capital income and gains (1.x model, stacked)" tot id
        (fun _ => stackedTax (pitOf args) g.household a) (event := "capital income") (statute := "26 U.S.C. §§ 1 (h) (long-term rates), 1222 (1 year), 121 (b) ($250,000 home exclusion, $500,000 on a joint return); 1.x model (stackedTax)")] }

def families : List Family := [capF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String := when (g.entity != .company && !g.disposals.isEmpty) "long-term gains at the § 1 (h) rates of the 1.x model (unrecaptured § 1250 gain at 25 % and collectibles at 28 % not separated); short-term gains taxed as ordinary income via the 1.x interest field; long and short results netted separately at zero (no cross-netting, no carry-over); § 121 exclusion $250,000 per main-home sale, $500,000 for a married couple (§ 121 (b) (2) (A), joint return) (ownership test from heldMonths, 24 months; use test taken as met for a main home); California taxes gains as ordinary income in the 1.x model"
  ++ when (g.entity != .company && CapitalX.hasUntaxedIncome g) "additional income items other than interest, dividends and rent: not taxed by this family" ++ when (CapitalX.isExtended g) CapitalX.note

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (addAll { id := "x", household := { id := "x" }, disposals := [{ kind := .realEstate, proceeds := 500, cost := 200, heldMonths := 30 }, { kind := .unlistedShares, proceeds := 300, cost := 100, heldMonths := 6 }] }).capitalGains == 300
#guard (addAll { id := "x", household := { id := "x" }, disposals := [{ kind := .unlistedShares, proceeds := 300, cost := 100, heldMonths := 6 }] }).interest == 200
#guard gainAfterHome { kind := .home, proceeds := 900000, cost := 500000, mainHome := true, heldMonths := 36 } == 150000
#guard gainAfterHome { kind := .home, proceeds := 900000, cost := 500000, mainHome := true, heldMonths := 18 } == 400000
#guard gainAfterHome { kind := .home, proceeds := 1100000, cost := 500000, mainHome := true, heldMonths := 36 } 500000 == 100000
#guard (capF.run [] { id := "g", household := { id := "g" } } []).length == 0
#guard (addAll { id := "a", household := { id := "a" }, raw := Lean.Json.mkObj [("incomes", Lean.Json.arr #[Lean.Json.mkObj [("kind", Lean.Json.str "annuity"), ("amount", Lean.toJson (3676 : Int))]])] }).interest == 3676
#guard !CapitalX.hasUntaxedIncome { id := "a", household := { id := "a" }, incomes := [{ kind := .other, amount := 3676 }], raw := Lean.Json.mkObj [("incomes", Lean.Json.arr #[Lean.Json.mkObj [("kind", Lean.Json.str "annuity"), ("amount", Lean.toJson (3676 : Int))]])] }
#guard CapitalX.hasUntaxedIncome { id := "b", household := { id := "b" }, incomes := [{ kind := .other, amount := 100 }], raw := Lean.Json.mkObj [("incomes", Lean.Json.arr #[Lean.Json.mkObj [("kind", Lean.Json.str "other"), ("amount", Lean.toJson (100 : Int))]])] }

end UsGlobal.Capital
