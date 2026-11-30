import AuGlobal.Model

/-! # Australia 2026: the PIT is the 1.x model's income year 2025-26

The 2025 model answers the 1.x default year 2025 = income year 2024-25 (the year ending in 2025, the OECD's "2025"); the
2026 model keeps that convention, so tax year 2026 = income year 2025-26 (`AuTax.p2026`, read for the 1.x model: ITRA
Sch 7 table "2024-25 or 2025-26 year of income", Medicare levy thresholds 28 011 / 35 013 / 47 238 + 4 338, MLS tiers
101 000 / 118 000 / 158 000, FTB rates of 1.7.2025, HELP 2025-26 bands). The 2026-27 changes in the research (first
rate 15 %) belong to income year 2026-27 = the model's 2027. `pitLine26` is the 1.x line with `year` 2026; the stacked
capital-gains family is rebuilt on it (`withStack`, PATTERN.md § 2). -/

namespace AuGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

/-- The line as of tax year 2026. A company line without a household has no PIT line (`Canon.raw` = `null`): it is
passed on unchanged (`setObjVal!` panicked on it; the panic's value was
that same `null`, so no output changes). -/
def at2026 (j : Json) : Json :=
  match j with
  | .obj _ => j.setObjVal! "year" (toJson (2026 : Nat))
  | _ => j
#guard at2026 Json.null == Json.null
#guard (at2026 (Json.mkObj [("id", "a")])).getObjValD "year" == toJson (2026 : Int)

def pitLine26 (args : List String) (j : Json) : Json := AuGlobal.pitLine args (at2026 j)

def evidence : String :=
  "income year 2025-26 = the 1.x AuTax.p2026 (ITRA 1986 Sch 7 Pt I cl 1 table '2024-25 or 2025-26 year of income' 16/30/37/45 %; Medicare Levy Act 1986 thresholds 2025-26; LITO; FTB and HELP 2025-26), the 2025 model's convention (year ending in the tax year)"

/-- The 2025 PIT model with the 2025-26 line, and its stacked family (capital gains on the 2025-26 PIT). -/
def model0_26 : GlobalModel := { AuGlobal.model0 with pit := fun args c => pitLine26 args c.raw }
def stacked26 : List Family :=
  (AuGlobal.Stack.withStackFrozen model0_26 AuGlobal.Stack.rules).families.filter (·.name == "1100 income stacked on the 1.x income tax")
#guard stacked26.length == 1

def j1 : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", (100000 : Nat))]])]
def taxOf (j : Json) : Int := jsonIncomeTax j
/- 100 000 of wages: 2025-26 and 2024-25 schedules are the same (16 / 30 / 37 / 45 %): equal income tax. -/
#guard taxOf (pitLine26 [] j1) == taxOf (AuGlobal.pitLine [] j1)

def ml (j : Json) : Json := (j.getObjValD "surtaxes").getObjValD "medicareLevy"
def j28 : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", (28000 : Nat))]])]
/- Year boundary: Medicare levy low-income threshold 28 011 in 2025-26 (27 222 in 2024-25): 28 000 of wages pays no levy
in 2026 and some in 2025. -/
#guard (ml (pitLine26 [] j28)).compress == "0"
#guard (ml (AuGlobal.pitLine [] j28)).compress == "77.8"

end AuGlobal.Y2026
