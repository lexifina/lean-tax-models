import NoGlobal.Wealth
import TaxKernel.WellFormed

/-!
# NO 2026: formuesskatt (4200) (builder 2, y2026 S3)

Source: Stortingets skattevedtak 2026 (FOR-2025-12-18-2747, lovdata; `y2026/research/src/no/stv_2025-12-18-2747.html`):
* § 2-1: state tax on "den delen av skattyterens samlede antatte formue som overstiger 1 900 000 kroner"; "Satsen skal
  være 0,65 pst. for formue inntil 21 500 000 kroner og 0,75 pst." above (2025: 1 760 000; 0,475 / 0,575 %, 20 700 000);
* § 2-3: municipal "fradrag i formuen på 1 900 000 kroner", spouses taxed jointly "3 800 000 kroner"; "Satsen for
  formuesskatt til kommunene må ikke være høyere enn 0,35 pst." (2025: 0,525 %), the maximum applying.
Combined: 1,0 % on the net wealth above 1 900 000 kr, 1,1 % above 21 500 000 kr (net 19 600 000), as in the 2025 model's
form (`p6formue`).
-/

namespace NoGlobal.Y2026.Wealth
open TaxKernel TaxKernel.Global NoGlobal.Wealth

def formue26 : WealthTax :=
  { p6formue with name := "Formuesskatt (stat 0,65/0,75 %, kommune 0,35 %)", sched := Schedule.ofList [(0, 100), (19600000, 110)], allowance := 1900000 }

-- provenance: property (well-formedness of the parameter record)
theorem formue26_valid : TaxKernel.Global.WealthTax.wf formue26 = true := by decide
def formue26For (married : Bool) : WealthTax := if married then { formue26 with allowance := 3800000, sched := Schedule.ofList [(0, 100), (39200000, 110)] } else formue26

/-- Skatteloven § 4-10 (2) as amended by LOV-2026-06-23-66 II (from income year 2026, lovdata): «Verdien av primærbolig
settes til 25 prosent av en beregnet omsetningsverdi ... Prosentandelen skal likevel være 70 for den delen av den beregnede
eller dokumenterte omsetningsverdien som overstiger 14 000 000 kroner». An `assets[]` home given at its market value (no
`assessed`) is valued so; an `assessed` value is taken as the formuesverdi already. -/
def primaerbolig (v : Int) : Int := (min (pos v) 14000000) * 25 / 100 + pos (v - 14000000) * 70 / 100

def assets26 (g : CanonGlobal) : List Asset :=
  g.assets.map fun a => if a.kind == .home && a.assessed < 0 then { a with value := primaerbolig a.value } else a

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard primaerbolig 18000000 == 6300000

def charges26 (g : CanonGlobal) : List Charge :=
  if g.entity == .company || g.assets.isEmpty then [] else
  let w := formue26For g.household.married
  let as := assets26 g
  [charge .wealth w.name (w.netWealth as) (fun _ => w.base as) (fun _ => w.gross as)
     (event := "2026") (level := .central) (statute := "Stortingets skattevedtak 2026 (FOR-2025-12-18-2747) §§ 2-1, 2-3 (allowance 1 900 000 kr, 3 800 000 kr for spouses taxed jointly; state 0,65 % to 21 500 000 kr, 0,75 % above; municipal at most 0,35 %)")]

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "4200 Formuesskatt (stat 0,475/0,575 %, kommune 0,525 %)", covers := [.wealth],
     run := fun args g prev => charges26 g }]

def unsupported (g : CanonGlobal) : List String :=
  (if !g.assets.isEmpty then ["4200 asset values: the input's assessed value is taken as the formuesverdi; a home given at market value is valued under skatteloven § 4-10 (2) (25 % to 14 000 000 kr, 70 % above); other ch. 4 valuation discounts are not applied to market values"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard formue26.gross [{ kind := .deposits, value := 1900000 }] == 0
#guard p6formue.gross [{ kind := .deposits, value := 1900000 }] == 1400
#guard formue26.gross [{ kind := .deposits, value := 2900000 }] == 10000
#guard formue26.gross [{ kind := .deposits, value := 22600000 }] == 208100
#guard p6formue.gross [{ kind := .deposits, value := 22600000 }] == 210300
#guard (formue26For true).gross [{ kind := .deposits, value := 4800000 }] == 10000

end NoGlobal.Y2026.Wealth
