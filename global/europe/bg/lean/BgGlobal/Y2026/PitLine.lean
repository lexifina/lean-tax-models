import BgGlobal.Pit
import BgGlobal.Y2026.Pit.Legacy
import TaxKernel.Keys

-- input (L024, reviewer D2, 2026-12-11): global/europe/bg/lean/BgGlobal/Y2026/Pit/COPIED_FROM.sha256 (sha256 of every copied source module); the vendored 1.x modules. Hashes are of the files today: the generator did not record the version it read.
/-! # Bulgaria 2026: the PIT line in EUR (the 1.x model copied by y2026/tools/pit_copy.py into `Y2026/Pit/`; 2026 patched
there by build/b2/bg_patch26.py)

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

/-! ## Non-resident adult (gfr1c, 2026-11-30)
ЗДДФЛ (НАП consolidated text, September 2026) чл. 37 (1): "С окончателен данък независимо от обстоятелствата по
чл. 13 се облагат ... следните доходи от източник в България, начислени/изплатени в полза на чуждестранни физически
лица, когато не са реализирани чрез определена база в страната: ... 3. лихви ... 4. доходи от наем или от друго
възмездно предоставяне за ползване на движимо или недвижимо имущество"; (2): "Окончателният данък за доходите по
ал. 1, т. 1 - 9 ... се определя върху брутната сума на начислените/изплатените доходи"; чл. 46 (1): "Ставката на данъка
е 10 на сто за доходите по чл. 37". Чл. 37 (7) and чл. 37а leave a resident of an EU/EEA state the exemptions of чл. 13
and a recomputation as for a resident. So a single adult declared non-resident (`resident` or `taxResident` false)
whose `residenceCountry` is not an EU/EEA state pays 10 % of the gross `interest` (exempt for a resident, чл. 13 (1)
т. 8, which the line applies) and of the gross `rentalIncome` (the line taxes a resident's rent at 10 % after the 10 %
expense deduction): the tax rises by 10 % of interest + 1 % of rent. Wages: 10 % annual tax as for a resident;
dividends: final 5 % either way (чл. 38 (1), чл. 46 (3)). Not computed: couples, interest on state or municipal bonds
(excluded from т. 3), income given as `incomes` items. -/

def adultNonresidentBg (a : Json) : Bool :=
  let nr := (a.getObjValAs? Bool "resident").toOption == some false ||
    (a.getObjValAs? Bool "taxResident").toOption == some false
  let rc := ((a.getObjValAs? String "residenceCountry").toOption.getD "").toUpper
  nr && !(["AT", "BE", "BG", "HR", "CY", "CZ", "DK", "FI", "FR", "DE", "GR", "EL", "HU", "IE", "IT", "LV", "LT", "LU",
    "MT", "NL", "PL", "PT", "RO", "SK", "SI", "ES", "SE", "IS", "LI", "NO"].contains rc)

def centsOfNumBg (j : Json) : Int :=
  match j with
  | .num n => if n.exponent ≤ 2 then n.mantissa * (10 : Int) ^ (2 - n.exponent)
              else n.mantissa / (10 : Int) ^ (n.exponent - 2)
  | _ => 0

def nrLineBg (j out : Json) : Json :=
  let adults := ((j.getObjValD TaxKernel.K.«adults».name).getArr?.toOption.getD #[]).toList
  if adults.length != 1 || !adults.all adultNonresidentBg then out else
  match out with
  | .obj _ =>
    let i := max (centsOfNumBg (j.getObjValD TaxKernel.K.«interest».name)) 0
    let r := max (centsOfNumBg (j.getObjValD TaxKernel.K.«rentalIncome».name)) 0
    let extra := i * 1000 / 10000 + r * 100 / 10000
    if extra ≤ 0 then out else
    let it := centsOfNumBg (out.getObjValD TaxKernel.K.«incomeTax».name)
    let notes := match out.getObjVal? TaxKernel.K.«unsupported».name with | .ok (.arr a) => a | _ => #[]
    (out.setObjVal! TaxKernel.K.«incomeTax».name (Json.num ⟨it + extra, 2⟩)).setObjVal! TaxKernel.K.«unsupported».name (Json.arr (notes.push (Json.str
      s!"non-resident adult outside the EU/EEA (ЗДДФЛ чл. 37 (1) т. 3, 4, (2), чл. 46 (1)): final 10 % on gross interest and rent, tax + {extra / 100}")))
  | _ => out

def pitLine26 (args : List String) (j : Json) : Json := nrLineBg (at2026 j) (copyLine args (at2026 j))

/-! Guards (PATTERN.md § 7): 2026 (`pitLine26`, EUR) against 2025 (`origLine`, BGN), one adult aged 40; amounts as
printed (two decimals). -/
def P (s : String) : Json := (Json.parse s).toOption.getD Json.null
def f26 (k s : String) : String := ((pitLine26 [] (P s)).getObjValD k).compress
def f25 (k s : String) : String := ((origLine [] (P s)).getObjValD k).compress
def hE := "{\"id\":\"e\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":24000}],\"married\":false,\"children\":[]}"
def hH := "{\"id\":\"h\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":60000}],\"married\":false,\"children\":[]}"
def hK := "{\"id\":\"k\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":24000}],\"married\":false,\"children\":[{\"age\":5},{\"age\":9}]}"
def hS := "{\"id\":\"s\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":0,\"selfEmployment\":12000}],\"married\":false,\"children\":[]}"
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard BgTax26.maxInsurableY 2026 6 == 211164 && BgTax26.maxInsurableY 2026 7 == 230000 && BgTax26.minWageY 2026 0 == 62020
#guard BgTax26.minSelfInsuredY 2026 6 == 55066 && BgTax26.minSelfInsuredY 2026 7 == 62020 && BgTax26.childRelief26 3 == 920325
-- nothing changed below the ceiling: 24 000 a year, 13,78 % employee, 10 % tax (same figures in EUR and BGN)
#guard (f26 "incomeTax" hE, f26 "employeeSocial" hE, f26 "currency" hE) == ("2069.28", "3307.2", "\"EUR\"") && (f25 "incomeTax" hE, f25 "employeeSocial" hE) == ("2069.28", "3307.2")
-- 60 000 a year: ceiling 7 x 2 111,64 + 5 x 2 300 = 26 281,48 EUR (2025: 3 x 3 750 + 9 x 4 130 = 48 420 BGN)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (f26 "employeeSocial" hH, f26 "incomeTax" hH) == ("3621.63", "5637.84") && f25 "employeeSocial" hH == "6672.24"
def hKLow := "{\"id\":\"kl\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":14500}],\"married\":false,\"children\":[{\"age\":5},{\"age\":9}]}"
-- two children at 24 000 EUR (666,67 EUR/member/mo > 466 EUR): relief 6 135,50 EUR, school grant 153,39 EUR for age 9 (ЗДБРБ 2026 чл. 61 ал. 18, ПЗР § 3)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (f26 "incomeTax" hK, f26 "benefits" hK) == ("1455.73", "153.39") && (f25 "incomeTax" hK, f25 "benefits" hK) == ("869.28", "1620")
-- two children at 14 500 EUR (402,78 EUR/member/mo): 7 mos × 80 % × 56,25 (= 315,00) + 5 mos × 56,25 (= 281,25) + 153,39 school grant = 749,64 EUR
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard f26 "benefits" hKLow == "749.64"
-- self-insured on 9 000 of taxable income: inside [6 955,62; ceiling] in 2026 (27,8 %), below the 2025 minimum 12 492 BGN
#guard (f26 "employeeSocial" hS, f25 "employeeSocial" hS) == ("2502", "3472.78")

end BgGlobal.Y2026
