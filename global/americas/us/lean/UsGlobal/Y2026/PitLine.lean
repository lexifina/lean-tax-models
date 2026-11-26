import UsGlobal.Pit
import UsGlobal.Y2026.Pit.Compare.Us

/-! # United States 2026: the PIT line (the 1.x Form 1040 model into
under `TaxCode26`/`Compare26`, its 2025 proofs and guards dropped, 2026 parameters patched by
every patch marked `-- Y2026`).

`copyRaw` reads the year from the line (before patching it printed the 1.x line for every year: copy check);
`pitLine26` is the 2026 model's PIT: tax year 2026 whatever the line says. -/

namespace UsGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def copyRaw (_ : List String) (j : Json) : Json :=
  match Compare26.parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (Compare26.Us.out c).toJson

def pitLine26 (_ : List String) (j : Json) : Json :=
  match Compare26.parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (Compare26.Us.out { c with year := 2026 }).toJson

/-- The 2026 federal income tax of a household (for stacking). -/
def pitOf26 (args : List String) (c : Canon) : Int := jsonIncomeTax (pitLine26 args c.raw)

end UsGlobal.Y2026
