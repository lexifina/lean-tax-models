import HuGlobal.Pit
import HuGlobal.Y2026.Pit.Household
import TaxKernel.Keys

-- input (L024, reviewer D2, 2026-12-11): global/europe/hu/lean/HuGlobal/Y2026/Pit/COPIED_FROM.sha256 (sha256 of every copied source module); the vendored 1.x modules. Hashes are of the files today: the generator did not record the version it read.
/-! # Hungary 2026: the PIT line (the 1.x model copied by y2026/tools/pit_copy.py into `Y2026/Pit/`; 2026 patched there
by build/b2/hu_patch26.py)

`origLine` is the 1.x line (`HuTax.country`); `copyLine` the copy with the year the line gives (for every year but
2026 byte-identical to `origLine`); `pitLine26` the 2026 model's PIT (tax year 2026 whatever the line says). -/

namespace HuGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (HuTax.country.computeWith args c).toJson

def copyLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (HuTax26.country.computeWith args c).toJson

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

/-! Guards (PATTERN.md § 7), 2026 (`pitLine26`) against 2025 (`origLine`): (income tax incl. szocho/kata, TB járulék). -/
def P (s : String) : Json := (Json.parse s).toOption.getD Json.null
def both (s : String) : (Int × Json) × (Int × Json) :=
  ((jsonIncomeTax (pitLine26 [] (P s)), (pitLine26 [] (P s)).getObjValD TaxKernel.K.«employeeSocial».name),
   (jsonIncomeTax (origLine [] (P s)), (origLine [] (P s)).getObjValD TaxKernel.K.«employeeSocial».name))
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard HuTax26.minWageFor 2026 == 322800 && HuTax26.minWageFor 2025 == 290800
#guard HuTax26.guaranteedMinWageFor 2026 == 373200 && HuTax26.youthCapFor 2026 == 715765 && HuTax26.youthCapFor 2025 == 656785
-- Szocho tv. § 8 (3), 2026.I.1: "legalább a minimálbér"; 2025 remains at 112.5%.
#guard HuTax26.szochoMinMonthlyFor 2026 == 322800 && HuTax26.szochoMinMonthlySkilledFor 2026 == 373200 && HuTax26.personalMonthlyFor 2026 == 107600
#guard HuTax26.szochoMinYearFor 2026 false == 3873600 && HuTax26.szochoMinYearFor 2026 true == 4478400
#guard HuTax26.szochoMinYearFor 2025 false == 3925800
-- Szja tv. § 29/A (2), § 29/B (1a), (1d): 2026 two-child frame 266 660 x 2 x 12 = 6 399 840; 50/50 with unused-share spillover (3 399 840 + 3 000 000 = 6 399 840; PIT 540 024; 2025 frame 3 999 960).
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard both "{\"id\":\"f\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":7000000},{\"age\":38,\"wages\":3000000}],\"married\":true,\"children\":[{\"age\":4},{\"age\":8}]}" == ((540024, toJson (1850000 : Int)), (900006, toJson (1850000 : Int)))
-- Szja tv. § 29/B (1a), (1d): unused share spills from low-wage spouse (wages 1) to higher-wage spouse (4 227 743), zero PIT in 2026.
#guard jsonIncomeTax (pitLine26 [] (P "{\"id\":\"f2\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":1},{\"age\":38,\"wages\":4227743}],\"married\":true,\"children\":[{\"age\":3},{\"age\":12}]}")) == 0
-- under 25 all year, 9 600 000: cap 12 x 715 765 = 8 589 180 (2025: 12 x 656 785)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard both "{\"id\":\"y\",\"year\":2025,\"adults\":[{\"age\":22,\"wages\":9600000,\"huBirthMonth\":7}],\"married\":false,\"children\":[]}" == ((151623, toJson (1776000 : Int)), (257787, toJson (1776000 : Int)))
-- under-30 mother, 12 000 000, one child: no cap in 2026 (2025: 12 x 656 785)
#guard both "{\"id\":\"u\",\"year\":2025,\"adults\":[{\"age\":27,\"wages\":12000000,\"huU30Months\":12}],\"married\":false,\"children\":[{\"age\":1}]}" == ((0, toJson (1979988 : Int)), (467784, toJson (2220000 : Int)))
-- mother of three, 6 000 000: all of 2026 exempt (2025: the October-December quarter)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard both "{\"id\":\"m\",\"year\":2025,\"adults\":[{\"age\":35,\"wages\":6000000,\"huMother3\":true}],\"married\":false,\"children\":[{\"age\":3},{\"age\":6},{\"age\":9}]}" == ((0, toJson (0 : Int)), (0, toJson (300000 : Int)))
-- disabled, 4 000 000: personal allowance 12 x 107 600 (2025: 12 x 96 900)
#guard (both "{\"id\":\"d\",\"year\":2025,\"adults\":[{\"age\":50,\"wages\":4000000,\"huDisabled\":true}],\"married\":false,\"children\":[]}").1.1 == 406320
-- Szocho tv. § 8 (3), 2026.I.1: "legalább a minimálbér"; 12 × 322 800 × 13% = 503 568.
-- The 2026 TB minimum is 12 × 322 800 × 18.5% = 716 616; the 2025 szocho key retains 112.5%.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (both "{\"id\":\"s\",\"year\":2025,\"adults\":[{\"age\":45,\"wages\":0,\"selfEmployment\":5000000}],\"married\":false,\"children\":[]}") == ((963048, toJson (716616 : Int)), (998634, toJson (645576 : Int)))
-- Szja tv. § 53 (1)-(2), NAV 100 (2026-02-20) § 3: general activity "45%" in 2026,
-- versus "40%" in NAV 100 (2025-01-24). NAV's HUF 7,000,000 revenue example gives HUF 3,850,000 / 4,200,000 income.
#guard HuTax26.atalanyIncome 7000000 HuTax26.atalanyCostDefault == 3850000
#guard HuTax.atalanyIncome 7000000 HuTax.atalanyCostDefault == 4200000
#guard (both "{\"id\":\"r\",\"year\":2025,\"adults\":[{\"age\":45,\"wages\":0,\"huSelfRevenue\":7000000}],\"married\":false,\"children\":[]}") == ((790548, toJson (716616 : Int)), (878634, toJson (645576 : Int)))
-- capital szocho ceiling 24 x 322 800: + 13 % x 768 000 = 99 840
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (both "{\"id\":\"c\",\"year\":2025,\"adults\":[{\"age\":45,\"wages\":3000000}],\"married\":false,\"children\":[],\"interest\":2000000,\"dividends\":5000000}").1.1 == 2377136
-- nothing changed: single employee, 6 000 000, no children
#guard (both "{\"id\":\"e\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":6000000}],\"married\":false,\"children\":[]}") == ((900000, toJson (1110000 : Int)), (900000, toJson (1110000 : Int)))

end HuGlobal.Y2026
