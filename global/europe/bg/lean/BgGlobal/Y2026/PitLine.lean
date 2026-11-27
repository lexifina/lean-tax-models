import BgGlobal.Pit
import BgGlobal.Y2026.Pit.Legacy

/-! # Bulgaria 2026: the PIT line in EUR (the 1.x model into; 2026 patched
there)

`origLine` is the 1.x line (`BgGlobal.pitLine`); `copyLine` the copy with the year the line gives (for every year but
2026 byte-identical to `origLine`); `pitLine26` the 2026 model's PIT (tax year 2026 whatever the line says; amounts in
EUR). -/

namespace BgGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json := BgGlobal.pitLine args j

def copyLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => BgTax26R.outJson (BgTax26.country.computeWith args c)

/-- The line as of tax year 2026. A company line without a household has no PIT line (`Canon.raw` = `null`): it is
passed on unchanged (`setObjVal!` panicked on it; the panic's value was
that same `null`, so no output changes). -/
def at2026 (j : Json) : Json :=
  match j with
  | .obj _ => j.setObjVal! "year" (toJson (2026 : Int))
  | _ => j
#guard at2026 Json.null == Json.null
#guard (at2026 (Json.mkObj [("id", "a")])).getObjValD "year" == toJson (2026 : Int)

def pitLine26 (args : List String) (j : Json) : Json := copyLine args (at2026 j)

/-! Guards (PATTERN.md § 7): 2026 (`pitLine26`, EUR) against 2025 (`origLine`, BGN), one adult aged 40; amounts as
printed (two decimals). -/
def P (s : String) : Json := (Json.parse s).toOption.getD Json.null
def f26 (k s : String) : String := ((pitLine26 [] (P s)).getObjValD k).compress
def f25 (k s : String) : String := ((origLine [] (P s)).getObjValD k).compress
def hE := "{\"id\":\"e\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":24000}],\"married\":false,\"children\":[]}"
def hH := "{\"id\":\"h\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":60000}],\"married\":false,\"children\":[]}"
def hK := "{\"id\":\"k\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":24000}],\"married\":false,\"children\":[{\"age\":5},{\"age\":9}]}"
def hS := "{\"id\":\"s\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":0,\"selfEmployment\":12000}],\"married\":false,\"children\":[]}"
#guard BgTax26.maxInsurableY 2026 6 == 211164 && BgTax26.maxInsurableY 2026 7 == 230000 && BgTax26.minWageY 2026 0 == 62020
#guard BgTax26.minSelfInsuredY 2026 6 == 55066 && BgTax26.minSelfInsuredY 2026 7 == 62020 && BgTax26.childRelief26 3 == 920325
-- nothing changed below the ceiling: 24 000 a year, 13,78 % employee, 10 % tax (same figures in EUR and BGN)
#guard (f26 "incomeTax" hE, f26 "employeeSocial" hE, f26 "currency" hE) == ("2069.28", "3307.2", "\"EUR\"") && (f25 "incomeTax" hE, f25 "employeeSocial" hE) == ("2069.28", "3307.2")
-- 60 000 a year: ceiling 7 x 2 111,64 + 5 x 2 300 = 26 281,48 EUR (2025: 3 x 3 750 + 9 x 4 130 = 48 420 BGN)
#guard (f26 "employeeSocial" hH, f26 "incomeTax" hH) == ("3621.63", "5637.84") && f25 "employeeSocial" hH == "6672.24"
def hKLow := "{\"id\":\"kl\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":14500}],\"married\":false,\"children\":[{\"age\":5},{\"age\":9}]}"
-- two children at 24 000 EUR (666,67 EUR/member/mo > 466 EUR): relief 6 135,50 EUR, school grant 153,39 EUR for age 9 (ЗДБРБ 2026 чл. 61 ал. 18, ПЗР § 3)
#guard (f26 "incomeTax" hK, f26 "benefits" hK) == ("1455.73", "153.39") && (f25 "incomeTax" hK, f25 "benefits" hK) == ("869.28", "1620")
-- two children at 14 500 EUR (402,78 EUR/member/mo): 7 mos × 80 % × 56,25 (= 315,00) + 5 mos × 56,25 (= 281,25) + 153,39 school grant = 749,64 EUR
#guard f26 "benefits" hKLow == "749.64"
-- self-insured on 9 000 of taxable income: inside [6 955,62; ceiling] in 2026 (27,8 %), below the 2025 minimum 12 492 BGN
#guard (f26 "employeeSocial" hS, f25 "employeeSocial" hS) == ("2502", "3472.78")

end BgGlobal.Y2026
