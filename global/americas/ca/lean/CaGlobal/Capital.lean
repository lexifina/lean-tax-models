import CaGlobal.Pit
import CaGlobal.FamilyIds

/-!
# Canada 2025: capital income and gains of households (1100), all disposals, stacked on the 1.x model

Pass 1 routed only gains on listed shares held over 12 months into the 1.x model's `capitalGains`. Canadian law has no
holding-period or asset-class distinction: Income Tax Act s. 38 (a) (Justice Laws consolidation current to 2026-10-29,
`ca/law/I-3.3.txt`; s. 38 (a) unchanged in 2025): "a taxpayer's taxable capital gain for a taxation year from the
disposition of any property is ½ of the taxpayer's capital gain", and s. 40 (2) (b) exempts the gain on a principal
residence. So every disposal's gain (real estate, unlisted and listed shares, any holding period) except a main home
is routed into `capitalGains`, which the 1.x model includes at ½; interest, dividends and rent are routed as before.
Grade B (the 1.x model's conventions; losses netted within the year).
-/

namespace CaGlobal.Capital
open TaxKernel TaxKernel.Global AmerCommon CaGlobal

/-- Dividends from a non-resident corporation (an `incomes` record with `foreign: true`). -/
def foreignDividends (g : CanonGlobal) : Int :=
  isum ((g.incomes.filter fun i => i.kind == .dividend && i.foreign).map (·.amount))

/-- ITA s. 12 (1) (k) and s. 90 (1): a dividend from a non-resident corporation is income at its actual amount. The
gross-up (s. 82 (1) (b)) and the dividend tax credit (s. 121; Ontario Taxation Act, 2007 s. 19) apply only to taxable
dividends from taxable Canadian corporations, so a foreign dividend is routed as ordinary income (with interest), not
as a dividend of the 1.x model. -/
def addAll (g : CanonGlobal) : HouseholdAdd :=
  let r := routedAdd g
  let fd := foreignDividends g
  -- ITA s. 12 (1) (g): "any amount received by the taxpayer in the year that was dependent on the use of or production
  -- from property" (a royalty) is income of the year, taxed at the ordinary rates: routed with interest.
  let roy := isum ((g.incomes.filter fun i => i.kind == .royalty).map (·.amount))
  { r with dividends := r.dividends - fd, interest := r.interest + fd + roy,
           capitalGains := pos (isum ((g.disposals.filter fun d => !(d.mainHome && d.kind == .home)).map (·.gain))) }
def capF : Family :=
  { name := "1100 capital income and gains (all disposals) stacked on the 1.x model", id := some CaGlobal.FamilyIds.fam1100CapitalIncomeAndGainsAllDisposals, covers := [],
    run := fun args g _ =>
      if g.entity == .company then [] else
      let a := addAll g
      let tot := a.capitalGains + a.interest + a.dividends + a.rentalIncome
      if tot == 0 then [] else
      [charge .pit "Income tax on additional capital income and gains (1.x model, stacked)" tot id
        (fun _ => stackedTax (pitOf args) g.household a) (event := "capital income") (statute := "ITA s. 38 (a) (1/2 inclusion of the gain on any property), s. 40 (2) (b) (principal residence); 1.x model (stackedTax)")] }

def families : List Family := [capF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String := when (g.entity != .company && g.disposals.any fun d => d.mainHome && d.kind == .home) "principal residence: the whole gain read as exempt (s. 40 (2) (b) formula with the designated years not applied)"
  ++ when (g.entity != .company && !g.disposals.isEmpty) "gains of the year netted against losses (no carry-over); lifetime capital gains exemption (s. 110.6) and ABIL not applied; Ontario surtax as in the 1.x model"
  ++ when (g.entity != .company && g.incomes.any fun i => i.kind != .interest && i.kind != .dividend && i.kind != .rent && i.kind != .royalty) "additional income items other than interest, dividends and rent: not taxed by this family"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (addAll { id := "x", household := { id := "x" }, disposals := [{ kind := .realEstate, proceeds := 500, cost := 200, heldMonths := 3 }, { kind := .home, proceeds := 900, cost := 100, mainHome := true }] }).capitalGains == 300
#guard (capF.run [] { id := "g", household := { id := "g" } } []).length == 0
#guard (addAll { id := "x", household := { id := "x" }, incomes := [{ kind := .dividend, amount := 1000, foreign := true }, { kind := .dividend, amount := 300 }] }).interest == 1000
#guard (addAll { id := "x", household := { id := "x" }, incomes := [{ kind := .dividend, amount := 1000, foreign := true }, { kind := .dividend, amount := 300 }] }).dividends == 300

end CaGlobal.Capital
