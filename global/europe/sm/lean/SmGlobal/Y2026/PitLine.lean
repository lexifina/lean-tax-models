import SmGlobal.Pit
import SmGlobal.Y2026.Pit.Legacy
import TaxKernel.Keys

-- input (L024, reviewer D2, 2026-12-11): global/europe/sm/lean/SmGlobal/Y2026/Pit/COPIED_FROM.sha256 (sha256 of every copied source module); the vendored 1.x modules. Hashes are of the files today: the generator did not record the version it read.
/-! # San Marino 2026: the PIT line (the 1.x model copied by y2026/tools/pit_copy.py; 2026 patched in `Y2026/Pit/`
by build/b2/sm_patch26.py from Legge 166/2013 as amended by Legge 141/2025, testo coordinato 22.12.2025)

`origLine` is the 1.x line (`SmTax.country`); `copyLine` the copy with the year the line gives (for every year but
2026 byte-identical to `origLine`); `pitLine26` the 2026 model's PIT (tax year 2026 whatever the line says). -/

namespace SmGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (SmTax.country.computeWith args c).toJson

def copyLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (SmTax26.country.computeWith args c).toJson

/-- The line as of tax year 2026. A company line without a household has no PIT line (`HouseholdLine.raw` = `null`): it is
passed on unchanged (fix reviewer 2026-11-22, y2026/build/at26fix: `setObjVal!` panicked on it; the panic's value was
that same `null`, so no output changes). -/
def at2026 (j : Json) : Json :=
  match j with
  | .obj _ => j.setObjVal! TaxKernel.K.«year».name (toJson (2026 : Int))
  | _ => j
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard at2026 Json.null == Json.null
#guard (at2026 (Json.mkObj [("id", "a")])).getObjValD TaxKernel.K.«year».name == toJson (2026 : Int)

def pitLine26 (args : List String) (j : Json) : Json := copyLine args (at2026 j)

/-! Guards (PATTERN.md § 7): employees aged 40 by annual wages (7 % abatement, max 2 800), 2026 against 2025. -/
def ad (w : Nat) : Json := Json.mkObj [("age", (40 : Nat)), ("wages", w)]
def hh (w : Nat) : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[ad w])]
def hhs (w s : Nat) : Json := Json.mkObj [("id", "s"), ("sm_smacSpending", s), ("adults", Json.arr #[ad w])]
-- 9000: taxable8370, E3(2)no-SMaC751.50;753.30-751.50=1.80,wholeEUR2; 2025: C1 c. 3 deduction 0 tax.
-- 15 000: 2026 no art. 16 c. 9 credit (2025: 100 EUR up to 15 000). 30 000: C1 c. 3 gone (2025: 3 512,70 deducted)
-- 2026 with statutory employee SSC (9.90 % for age 40: 6.90 % pension + 0.50 % unemployment + 2.50 % FONDISS) deducted under L. 166/2013 art. 15 c. 1 a) & art. 24 c. 4
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [8000, 9000, 12000, 15000, 30000].map (fun w => jsonIncomeTax (pitLine26 [] (hh w))) == [0, 0, 290, 838, 3118]
#guard [8000, 9000, 12000, 15000, 30000].map (fun w => jsonIncomeTax (origLine [] (hh w))) == [0, 0, 151, 475, 3026]
-- E3 at10000EUR:no-SMaC604.80read. ExistingdocumentedSMaCbandcomponent360.68retainedunverified;sum965.48, notanindependentlegalcontrol.
#guard SmTax26.e3Credit 1000000 112500 == 96548
-- Undocumentedquota iscontinuousat8360; existingdocumentedSMaCtopband retained.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (SmTax26.e3Credit 836000 0, SmTax26.e3Credit 836001 0, SmTax26.e3Credit 4250001 2000000) == (75240, 75240, 190000)
-- SMaC spending 10 000 at 50 000: 2026 credit 1 900 with 9.90 % employee SSC deducted (4 903); 2025 art. 14 deduction 9 000 (5 790)
#guard (jsonIncomeTax (pitLine26 [] (hhs 50000 10000)), jsonIncomeTax (origLine [] (hhs 50000 10000))) == (4903, 5790)
-- 60 000 without spending: 2026 deducts 9.90 % employee SSC (9 093) vs 2025 without SSC (10 756)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (jsonIncomeTax (pitLine26 [] (hh 60000)), jsonIncomeTax (origLine [] (hh 60000))) == (9093, 10756)
-- 2026 employee SSC at 40 000: 9.90 % (3 960) for age 40, 7.40 % (2 960) for age 65 (FONDISS exempt)
#guard (SmTax26.out { id := "sm", year := 2026, adults := [{ age := 40, wages := 40000 }] }).employeeSocial == 3960
#guard (SmTax26.out { id := "sm", year := 2026, adults := [{ age := 65, wages := 40000 }] }).employeeSocial == 2960
-- 2025 lines through the copy are the 1.x lines
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard copyLine [] (hh 12000) == origLine [] (hh 12000)

end SmGlobal.Y2026
