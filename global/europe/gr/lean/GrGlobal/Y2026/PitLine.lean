import GrGlobal.Model
import GrGlobal.Y2026.Pit.Country
import TaxKernel.Keys

/-! # Greece 2026: the PIT line. The 1.x model already holds tax year 2026 (KFE art. 15 par. 1 scale and art. 40 par. 4
rent scale as replaced by n. 5246/2025, from the official codification of 06.04.2026 the 1.x cites): `pitLine26` is the
1.x line with the year forced to 2026 (no copy). EFKA rates, art. 16 reduction and child benefit for 2026 not re-read
(the 1.x keeps its 2025 values for year >= 2025). -/

namespace GrGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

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

/-- The 1.x line (`GrGlobal.pitLine`). -/
def origLine (args : List String) (j : Json) : Json := GrGlobal.pitLine args j

/-- The copy (`Y2026/Pit`, namespace `GRTax26`, y2026/tools/pit_copy.py; builder B3): the 1.x with a `year = 2026` branch
for the EFKA ceiling (y2026/build/bB3/gr_patch26.py). -/
def copy26 (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => _root_.outJson (GRTax26.country.computeWith args c)

/-- 2026 lines to the copy, every other year to the 1.x. -/
def copyLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => if c.year == 2026 then copy26 args j else origLine args j

/-! ## Non-resident adult (gfr1c, 2026-11-30)
ΚΦΕ (ν. 4172/2013) art. 20, as in the administrative codification Ε7ΔΠΗ-Φ32 (diavgeia, 2025-12-19; same wording as
the 2013 text): "Οι φορολογούμενοι που δεν έχουν τη φορολογική κατοικία τους στην Ελλάδα δεν δικαιούνται τις μειώσεις
φόρου, σύμφωνα με τα προηγούμενα άρθρα του παρόντος Κεφαλαίου, εκτός εάν: διατηρούν τη φορολογική τους κατοικία σε
άλλο κράτος - μέλος της Ε.Ε. ή του Ε.Ο.Χ. και, α) τουλάχιστον το ενενήντα τοις εκατό (90%) του παγκόσμιου εισοδήματος
τους αποκτάται στην Ελλάδα ή β) ...". So a single adult declared non-resident (`resident` or `taxResident` false) whose
`residenceCountry` is not an EU/EEA state loses the art. 16 reduction the line allowed (detail `art16Reduction_cents`),
which is added back to incomeTax. An EU/EEA resident keeps it (all income the line reads is Greek, so the 90 % test of
(α) is met). Not computed: couples, the low-income test of (β). Dividends, interest and rent are taxed as for a
resident. -/

def adultNonresidentGr (a : Json) : Bool :=
  let nr := (a.getObjValAs? Bool "resident").toOption == some false ||
    (a.getObjValAs? Bool "taxResident").toOption == some false
  let rc := ((a.getObjValAs? String "residenceCountry").toOption.getD "").toUpper
  nr && !(["AT", "BE", "BG", "HR", "CY", "CZ", "DK", "FI", "FR", "DE", "GR", "EL", "HU", "IE", "IT", "LV", "LT", "LU",
    "MT", "NL", "PL", "PT", "RO", "SK", "SI", "ES", "SE", "IS", "LI", "NO"].contains rc)

def centsOfNumGr (j : Json) : Int :=
  match j with
  | .num n => if n.exponent ≤ 2 then n.mantissa * (10 : Int) ^ (2 - n.exponent)
              else n.mantissa / (10 : Int) ^ (n.exponent - 2)
  | _ => 0

def nrLineGr (j out : Json) : Json :=
  let adults := ((j.getObjValD TaxKernel.K.«adults».name).getArr?.toOption.getD #[]).toList
  if adults.length != 1 || !adults.all adultNonresidentGr then out else
  match out with
  | .obj _ =>
    -- the detail value is already in cents
    let red := max (centsOfNumGr ((out.getObjValD TaxKernel.K.«detail».name).getObjValD TaxKernel.K.«art16Reduction_cents».name) / 100) 0
    if red == 0 then out else
    let it := centsOfNumGr (out.getObjValD TaxKernel.K.«incomeTax».name)
    let notes := match out.getObjVal? TaxKernel.K.«unsupported».name with | .ok (.arr a) => a | _ => #[]
    (out.setObjVal! TaxKernel.K.«incomeTax».name (Json.num ⟨it + red, 2⟩)).setObjVal! TaxKernel.K.«unsupported».name (Json.arr (notes.push (Json.str
      s!"non-resident adult outside the EU/EEA (ΚΦΕ art. 20): no art. 16 reduction, tax + {red / 100}; detail lines show the resident's figures")))
  | _ => out

def pitLine26 (args : List String) (j : Json) : Json := nrLineGr (at2026 j) (copyLine args (at2026 j))

def hh (w : Nat) (r : Nat := 0) : Json := Json.mkObj [("id", "a"), ("rentalIncome", r), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", w)]])]

-- Guards: employee aged 40; 2026 scale 9/20/26/34/39/44 % (2025: 9/22/28/36/44 %). 30 000: EFKA 4 011, taxable 25 989:
-- 900 + 2 000 + 26 % x 5 989 = 4 457 less art. 16 reduction 497 = 3 960 (2025: 4 280)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [30000, 50000, 80000].map (fun w => jsonIncomeTax (pitLine26 [] (hh w))) == [3960, 10042, 20794]
#guard [30000, 50000, 80000].map (fun w => jsonIncomeTax (GrGlobal.pitLine [] (hh w))) == [4280, 10808, 22394]
-- art. 40 par. 4 rent scale 2026 (15/25/35/45 %): rent 30 000, net 28 500: 1 800 + 3 000 + 1 575 = 6 375 (2025: 7 575)
#guard jsonIncomeTax (pitLine26 [] (hh 0 30000)) == 6375 && jsonIncomeTax (GrGlobal.pitLine [] (hh 0 30000)) == 7575
-- first band only: equal
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard jsonIncomeTax (pitLine26 [] (hh 10000)) == jsonIncomeTax (GrGlobal.pitLine [] (hh 10000))

-- EFKA employee ceiling (ν. 4387/2016 art. 38 par. 2): 13,37 % up to 12 x 7 761,94 = 93 143,28 in 2026 (12 x 7 572,62 =
-- 90 871,44 in 2025): 120 000 pays 12 453,26 in 2026, 12 149,51 on the 2025 ceiling; 90 000 (below both) the same in both years
def soc (j : Json) : String := (j.getObjValD TaxKernel.K.«employeeSocial».name).compress
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard soc (pitLine26 [] (hh 120000)) == "12453.26" && soc (origLine [] (hh 120000)) == "12149.51"
#guard soc (origLine [] (at2026 (hh 120000))) == "12453.26" -- Circular4/2026: same published2026ceiling in both entry points.
#guard ((pitLine26 [] (hh 120000)).getObjValD TaxKernel.K.«incomeTax».name).compress == "37620.57"
#guard ((origLine [] (at2026 (hh 120000))).getObjValD TaxKernel.K.«incomeTax».name).compress == "37620.57" -- KFE14(1)(δ): deduct the2026 statutory contribution.
#guard soc (pitLine26 [] (hh 90000)) == soc (origLine [] (hh 90000))
-- the copy answers every other year as the 1.x
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard copyLine [] (hh 120000) == origLine [] (hh 120000)

end GrGlobal.Y2026
