import NoGlobal.Model
import NoGlobal.Y2026.Pit.Household
import TaxKernel.Keys

/-! # Norway 2026: the PIT line (the 1.x model copied by y2026/tools/pit_copy.py; 2026 parameters patched in
`Y2026/Pit/Years.lean` (`yp2026`, `ypFor 2026`) by build/b2/no_patch26.py)

`origLine` is the 1.x line (`NoGlobal.countryFor`); `copyLine` the copy with the year the line gives (for every year
but 2026 byte-identical to `origLine`); `pitLine26` the 2026 model's PIT (tax year 2026 whatever the line says). -/

namespace NoGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => ((NoGlobal.countryFor args).computeWith args c).toJson

def copyLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => ((NOTax26.country (args.contains "--oecd")).computeWith args c).toJson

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

/-! ## Non-resident worker: kildeskatt på lønn (gfr1c, 2026-11-30)
Skatteloven kap. 20 (lovdata.no, read 30 Nov 2026 by gfr1b): § 20-2 "Det gis ingen fradrag i inntekt som skattlegges
etter bestemmelsene i dette kapittel"; § 20-3 above a fixed income cap ordinary rules apply to the whole income; § 20-6
"Skattyter kan i stedet velge å bli skattlagt etter skattelovens alminnelige regler". Skatteetaten, Forskuddsutskrivingen
2026 (statement for the income year 2026): "For 2026 er satsen 25 prosent for skattepliktige mellom 17 og 69 år. For
skattepliktige under 17 eller over 69 år er satsen 22,5 prosent ... For 2026 tilsvarer grensen trinnskattens trinn 3,
725 050 kroner" (25 % = "Kildeskatt lønn", 17,4 % without trygdeavgift, so trygdeavgift is inside the 25 %). So a single
adult declared non-resident (`resident` or `taxResident` false) with pay alone (no self-employment, pension or capital
income) of at most 725 050 kroner pays the lower of the flat rate on gross pay and the ordinary tax (income tax,
municipal tax and trygdeavgift): when the flat rate is lower, incomeTax becomes the flat amount less the line's
trygdeavgift (employeeSocial, unchanged) and localIncomeTax 0. Taken as a member of folketrygden (employed in Norway).
Not computed: couples, pay above the cap (ordinary rules, as the line), the proportional deductions of a part-year
liability (§ 6-71 not read). -/

def numCentsNo (j : Json) : Int :=
  match j with
  | .num n => if n.exponent ≤ 2 then n.mantissa * (10 : Int) ^ (2 - n.exponent)
              else n.mantissa / (10 : Int) ^ (n.exponent - 2)
  | _ => 0

/-- Stortingets skattevedtak 2026 § 3-9: «Skattyter som skattlegges etter reglene i skatteloven kapittel 20, svarer skatt
til staten med 25 pst. av inntekten» (x100 per percentage point); the wage ceiling is the trinn 3 limit, § 3-1
«13,7 pst. for den delen av inntekten som overstiger 725 050 kroner» (in øre). -/
def nrPayeRate26 : Int := 2500
def nrPayeCapOre26 : Int := 72505000

def nrLineNo (j out : Json) : Json :=
  let adults := ((j.getObjValD TaxKernel.K.«adults».name).getArr?.toOption.getD #[]).toList
  match adults, out with
  | [a], .obj _ =>
    let nr := (a.getObjValAs? Bool "resident").toOption == some false ||
      (a.getObjValAs? Bool "taxResident").toOption == some false
    let age := (a.getObjValAs? Int "age").toOption.getD 40
    let w := numCentsNo (a.getObjValD TaxKernel.K.«wages».name)
    let other := numCentsNo (a.getObjValD TaxKernel.K.«selfEmployment».name) != 0 || numCentsNo (a.getObjValD TaxKernel.K.«pension».name) != 0 ||
      ["interest", "dividends", "rentalIncome", "capitalGains"].any (fun k => numCentsNo (j.getObjValD k) != 0)
    if !nr || other || w ≤ 0 || w > nrPayeCapOre26 then out else
    let rate : Int := if 17 ≤ age && age ≤ 69 then nrPayeRate26 else 2250
    let flat := w * rate / 10000
    let it := numCentsNo (out.getObjValD TaxKernel.K.«incomeTax».name)
    let lit := numCentsNo (out.getObjValD TaxKernel.K.«localIncomeTax».name)
    let es := numCentsNo (out.getObjValD TaxKernel.K.«employeeSocial».name)
    if flat ≥ it + lit + es then out else
    let notes := match out.getObjVal? TaxKernel.K.«unsupported».name with | .ok (.arr x) => x | _ => #[]
    ((out.setObjVal! TaxKernel.K.«incomeTax».name (Json.num ⟨flat - es, 2⟩)).setObjVal! TaxKernel.K.«localIncomeTax».name (Json.num ⟨0, 0⟩)).setObjVal!
      TaxKernel.K.«unsupported».name (Json.arr (notes.push (Json.str
        s!"non-resident worker (skatteloven kap. 20; 2026 kildeskatt {rate / 100} % on gross pay): flat {flat / 100} below ordinary {(it + lit + es) / 100}; incomeTax = flat less trygdeavgift, localIncomeTax 0")))
  | _, _ => out

def pitLine26 (args : List String) (j : Json) : Json := nrLineNo (at2026 j) (copyLine args (at2026 j))

/-! Guards (PATTERN.md § 7): an employee aged 40 by annual wages, inntektsåret 2026 against 2025. -/
def hh (w : Nat) : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", w)]])]
def ss (j : Json) : String := (j.getObjValD TaxKernel.K.«employeeSocial».name).compress
-- 300 000: (300 000 - 95 700 - 114 540) x 22 % = 19 747,20 + trinn 1 (300 000 - 226 100) x 1,7 % = 1 256,30 -> 21 002
-- (rounded per line); 2025: (300 000 - 92 000 - 108 550) x 22 % + (300 000 - 217 400) x 1,7 % -> 23 281
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [300000, 600000, 1000000, 2000000].map (fun w => jsonIncomeTax (pitLine26 [] (hh w))) == [21002, 98581, 229868, 623196]
#guard [300000, 600000, 1000000, 2000000].map (fun w => jsonIncomeTax (origLine [] (hh w))) == [23281, 101142, 236246, 629139]
-- trygdeavgift lønn 7,7 -> 7,6 %
#guard ss (pitLine26 [] (hh 300000)) == "22800" && ss (origLine [] (hh 300000)) == "23100"
-- below the nedre grense 99 650 (unchanged): no trygdeavgift in either year
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ss (pitLine26 [] (hh 90000)) == ss (origLine [] (hh 90000))

/-! B12 exact checks: income tax (felles 8,25 + kommune 11,35 + fylke 2,40 % of alminnelig inntekt less
minstefradrag min(46 %, 95 700) and personfradrag 114 540, each floored to the krone; trinnskatt on wages) and
trygdeavgift (7,6 % of wages, capped at 25 % of wages above 99 650), at non-round wages hitting each trinn. -/
-- 345 678: grunnlag 345 678 - 95 700 - 114 540 = 135 438 -> 11 173 + 15 372 + 3 250; trinn 92 200 x 1,7 % = 1 567,4
--   + 27 378 x 4,0 % = 1 095,12 -> 2 662; total 32 457
-- 812 345: grunnlag 602 105 -> 49 673 + 68 338 + 14 450; trinn 1 567,4 + 406 750 x 4 % = 16 270 + 87 295 x 13,7 % = 11 959,415
--   -> 29 796; total 162 257
-- 1 234 567: trinn adds 255 050 x 13,7 % and 254 467 x 16,8 %; total 320 879
-- 1 765 432: trinn adds 487 100 x 16,8 % and 298 232 x 17,8 %; total 529 838
-- 123 457: alminnelig 123 457 - 56 790,22 < 114 540 -> 0
-- provenance: statute (Stortingets skattevedtak 2026 §§ 3-1, 3-2, 3-8, 6-1, 6-3, via anchor anchor_NOTax26_yp2026_trinn)
#guard [345678, 812345, 1234567, 1765432, 123457].map (fun w => jsonIncomeTax (pitLine26 [] (hh w))) == [32457, 162257, 320879, 529838, 0]
-- trygdeavgift: 345 678 x 7,6 % = 26 271,5 -> 26 271; 812 345 -> 61 738; 1 234 567 -> 93 827;
-- 123 457: min(9 382,7, 25 % x 23 807 = 5 951,75) -> 5 951; 104 321: min(7 928,4, 25 % x 4 671 = 1 167,75) -> 1 167
-- provenance: statute (trygdeavgiftsvedtak 2026 § 7 (7,6 pst.) and folketrygdloven § 23-3 (99 650 / 25 prosent), via anchor anchor_NOTax26_yp2026_ta)
#guard [345678, 812345, 1234567, 123457, 104321].map (fun w => ss (pitLine26 [] (hh w))) == ["26271", "61738", "93827", "5951", "1167"]

end NoGlobal.Y2026
