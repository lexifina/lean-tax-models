import EeGlobal.Model
import TaxKernel.Global2
import TaxKernel.Keys

/-! # Estonia 2026: the PIT line. The 1.x model already holds tax year 2026 as versioned law (`EeTax.exemption2026`:
TuMS § 23 (1) in redaction 118122025017, in force 1. 1. 2026, "maksuvaba tulu 8400 eurot", § 23 (2)-(5) "Kehtetu";
rate 22 %: the 24 % of RT I 08.07.2025, 1 § 3 never entered into force; A): `pitLine26` is the 1.x line with the year
forced to 2026 (no copy). -/

namespace EeGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => EeGlobal.base.pit args c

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

/-! ## Non-resident adult (gfr1b, 2026-11-30)
Tulumaksuseadus (riigiteataja.ee, redaction in force 1 January 2025; § 23 (1) 2026 amount as above) § 23 (1):
"Residendist füüsilise isiku maksustamisperioodi tulust arvatakse maha maksuvaba tulu"; § 31^1 (1): from a
non-resident's income only the unemployment-insurance premiums are deducted; (2): "Eestis maksustatavat tulu saanud
lepinguriigi residendist füüsiline isik võib teha oma Eestis maksustatavast tulust 4. peatükis sätestatud
mahaarvamisi" (lepinguriik: "muus Euroopa Majanduspiirkonna lepinguriigis (edaspidi lepinguriik)"). So a single adult
declared non-resident (`resident` or `taxResident` false) whose `residenceCountry` is not an EEA state gets no basic
exemption: the tax rises by 22 % (§ 4 (1)) of the exemption the line deducted. Applied when the line's taxable income is
positive (the exemption was used in full); a couple or a household with income below the exemption is unchanged, with
a note. -/

def adultNonresidentEe (a : Json) : Bool :=
  let nr := (a.getObjValAs? Bool "resident").toOption == some false ||
    (a.getObjValAs? Bool "taxResident").toOption == some false
  let rc := ((a.getObjValAs? String "residenceCountry").toOption.getD "").toUpper
  nr && !(["AT", "BE", "BG", "HR", "CY", "CZ", "DK", "FI", "FR", "DE", "GR", "EL", "HU", "IE", "IT", "LV", "LT", "LU",
    "MT", "NL", "PL", "PT", "RO", "SK", "SI", "ES", "SE", "IS", "LI", "NO"].contains rc)

def centsOfNumEe (j : Json) : Int :=
  match j with
  | .num n => if n.exponent ≤ 2 then n.mantissa * (10 : Int) ^ (2 - n.exponent)
              else n.mantissa / (10 : Int) ^ (n.exponent - 2)
  | _ => 0

def nrLineEe (j out : Json) : Json :=
  let adults := ((j.getObjValD TaxKernel.K.«adults».name).getArr?.toOption.getD #[]).toList
  if adults.length != 1 || !adults.all adultNonresidentEe then out else
  match out with
  | .obj _ =>
    let d := out.getObjValD TaxKernel.K.«detail».name
    let ex := centsOfNumEe (d.getObjValD TaxKernel.K.«basicExemption».name)
    let ti := centsOfNumEe (d.getObjValD TaxKernel.K.«taxableIncome».name)
    let notes := match out.getObjVal? TaxKernel.K.«unsupported».name with | .ok (.arr a) => a | _ => #[]
    if ex ≤ 0 then out else
    if ti ≤ 0 then out.setObjVal! TaxKernel.K.«unsupported».name (Json.arr (notes.push (Json.str
      "non-resident adult (TuMS § 23 (1), § 31^1): income below the basic exemption, the loss of the exemption is not computed")))
    else
    let extra := ex * 2200 / 10000
    let it := centsOfNumEe (out.getObjValD TaxKernel.K.«incomeTax».name)
    (out.setObjVal! TaxKernel.K.«incomeTax».name (Json.num ⟨it + extra, 2⟩)).setObjVal! TaxKernel.K.«unsupported».name (Json.arr (notes.push (Json.str
      s!"non-resident adult outside the EEA (TuMS § 23 (1), § 31^1 (1)-(2)): no maksuvaba tulu, tax + 22 % x {ex / 100}; detail lines show the resident's figures")))
  | _ => out

def pitLine26 (args : List String) (j : Json) : Json := nrLineEe (at2026 j) (origLine args (at2026 j))

/-! Guards: employee aged 40; 2026 flat exemption 8 400 (2025: 7 848 tapered to 0 between 14 400 and 25 200). -/
def hh (w : Nat) : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", w)]])]
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [10000, 30000, 60000, 120000].map (fun w => jsonIncomeTax (pitLine26 [] (hh w))) == [273, 4514, 10877, 23602]
#guard [10000, 30000, 60000, 120000].map (fun w => jsonIncomeTax (origLine [] (hh w))) == [394, 6362, 12725, 25450]

end EeGlobal.Y2026
