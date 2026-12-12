import DeGlobal.Basic
import DeGlobal.Y2026.Pit.Legacy
import TaxKernel.Keys

/-! # Germany 2026: the PIT line (the 1.x model copied by y2026/tools/pit_copy.py, 2026 parameters patched in
`Y2026/Pit/Years.lean`: `y2026`, `ypFor 2026`)

`origLine` is the 1.x line as the 2025 model prints it (`DeGlobal.fullModel_pit`); `copyLine` the copy with the year
the line gives (for every year but 2026 byte-identical to `origLine`); `pitLine26` the 2026 model's PIT. -/

namespace DeGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json := _root_.runHousehold (deOpts args) j

def opts26 (o : DeTax.Opts) : DeTax26.Opts :=
  { kistBp := o.kistBp, joint := o.joint, perChild := o.perChild, opt32d6 := o.opt32d6, g := o.g,
    gTariff := o.gTariff, gVors := o.gVors, gAlte := o.gAlte, gSv := o.gSv }

def copyLine (args : List String) (j : Json) : Json := DeTax26R.runHousehold (opts26 (deOpts args)) j

/-- The line with `"year": 2026` (whatever it said). -/
/- The line as of tax year 2026. A company line without a household has no PIT line (`Canon.raw` = `null`): it is
passed on unchanged (fix reviewer 2026-11-22, y2026/build/at26fix: `setObjVal!` panicked on it; the panic's value was
that same `null`, so no output changes). -/
def at2026 (j : Json) : Json :=
  match j with
  | .obj _ => j.setObjVal! TaxKernel.K.«year».name (toJson (2026 : Int))
  | _ => j
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard at2026 Json.null == Json.null
#guard (at2026 (Json.mkObj [("id", "a")])).getObjValD TaxKernel.K.«year».name == toJson (2026 : Int)

/-! ## A non-resident adult (gfr1b, 2026-11-30)
EStG (gesetze-im-internet.de, text in force 2026) for a beschränkt Steuerpflichtiger (§ 1 Abs. 4) with German wages
(§ 49 Abs. 1 Nr. 4), rent from German property (Nr. 6), dividends from German companies (Nr. 5 a) and interest:
* § 50 Abs. 2 S. 1: "Die Einkommensteuer für Einkünfte, die dem Steuerabzug vom Arbeitslohn oder vom Kapitalertrag ...
  unterliegen, gilt bei beschränkt Steuerpflichtigen durch den Steuerabzug als abgegolten": the wages bear the wage tax
  (taken as this model's tax on the wages alone) and the dividends the 25 % Kapitalertragsteuer (§ 43a Abs. 1 S. 1
  Nr. 1) plus 5,5 % Solidaritätszuschlag, with no Sparer-Pauschbetrag; an assessment of the wages on application
  (S. 2 Nr. 4 b) is not modelled.
* the rent is assessed apart: § 50 Abs. 1 S. 2: "§ 32a Absatz 1 ist mit der Maßgabe anzuwenden, dass das zu
  versteuernde Einkommen um den Grundfreibetrag des § 32a Absatz 1 Satz 2 Nummer 1 erhöht wird" (2026: 12 348 EUR):
  the tax (and Soli) this model gives a person with rent + 12 348 and nothing else.
* interest: § 49 Abs. 1 Nr. 5 c) aa) makes interest German income only where "das Kapitalvermögen durch inländischen
  Grundbesitz ... gesichert ist": bank interest is not taxed.
Applied to a single adult without children, declared non-resident (`resident` or `taxResident` false), with no
self-employment, pension or capital gains (otherwise the line is unchanged, with a note). Not read: the § 1 Abs. 3
application for unlimited liability, church tax, and the Sonderausgaben-Pauschbetrag the model gives the rent
assessment. -/

def adultNonresidentDe (a : Json) : Bool :=
  (a.getObjValAs? Bool "resident").toOption == some false ||
  (a.getObjValAs? Bool "taxResident").toOption == some false

/-- § 32a Abs. 1 S. 2 Nr. 1, 2026 (`Pit/Tariff.lean`). -/
def gfb2026 : Int := 12348

/-- A money field of the line, in cents. -/
def centsOfNum (j : Json) : Int :=
  match j with
  | .num n => if n.exponent ≤ 2 then n.mantissa * (10 : Int) ^ (2 - n.exponent)
              else n.mantissa / (10 : Int) ^ (n.exponent - 2)
  | _ => 0

def addNoteDe (o : Json) (s : String) : Json :=
  match o with
  | .obj _ =>
    let notes := match o.getObjVal? TaxKernel.K.«unsupported».name with | .ok (.arr a) => a | _ => #[]
    o.setObjVal! TaxKernel.K.«unsupported».name (Json.arr (notes.push (Json.str s)))
  | _ => o

def nrLineDe (args : List String) (j out : Json) : Json :=
  let adults := ((j.getObjValD TaxKernel.K.«adults».name).getArr?.toOption.getD #[]).toList
  if adults.length != 1 || !adults.all adultNonresidentDe then out else
  match parseCanon j with
  | .error _ => out
  | .ok c =>
    match c.adults with
    | [a] =>
      if !c.children.isEmpty || a.selfEmployment != 0 || a.pension != 0 || c.capitalGains != 0 then
        addNoteDe out "non-resident adult: EStG §§ 49, 50 regime not applied (only a single adult without children with wages, rent, dividends and interest); taxed as a resident"
      else
      let z : Json := toJson (0 : Int)
      let strip (h : Json) : Json :=
        (((h.setObjVal! TaxKernel.K.«interest».name z).setObjVal! TaxKernel.K.«dividends».name z).setObjVal! TaxKernel.K.«capitalGains».name z).setObjVal! TaxKernel.K.«rentalIncome».name z
      let oW := copyLine args (strip j)
      let rent := max 0 c.rentalIncome
      let oR := if rent == 0 then Json.null else
        copyLine args (((strip j).setObjVal! TaxKernel.K.«adults».name (Json.arr #[Json.mkObj [("age", toJson a.age)]])).setObjVal!
          TaxKernel.K.«rentalIncome».name (toJson (rent + gfb2026)))
      let tax0 (o : Json) : Int := centsOfNum (o.getObjValD TaxKernel.K.«incomeTax».name)
      let soli0 (o : Json) : Int := centsOfNum ((o.getObjValD TaxKernel.K.«surtaxes».name).getObjValD TaxKernel.K.«Soli».name)
      let kap := max 0 c.dividends * 100 * 2500 / 10000
      let soliK := kap * 550 / 10000
      let tax := tax0 oW + tax0 oR + kap
      let soli := soli0 oW + soli0 oR + soliK
      match out with
      | .obj _ =>
        let sur := match out.getObjVal? TaxKernel.K.«surtaxes».name with
          | .ok (.obj _) => (out.getObjValD TaxKernel.K.«surtaxes».name).setObjVal! TaxKernel.K.«Soli».name (Json.num ⟨soli, 2⟩)
          | _ => Json.mkObj [("Soli", Json.num ⟨soli, 2⟩)]
        addNoteDe ((out.setObjVal! TaxKernel.K.«incomeTax».name (Json.num ⟨tax, 2⟩)).setObjVal! TaxKernel.K.«surtaxes».name sur)
          s!"non-resident adult (EStG § 50 Abs. 1 S. 2, Abs. 2 S. 1; § 49 Abs. 1 Nr. 5 c): wage tax final {tax0 oW / 100}, rent assessed apart with the Grundfreibetrag added {tax0 oR / 100}, KapESt 25 % on dividends {kap / 100}, bank interest not German income"
      | _ => out
    | _ => out

-- EStG §§ 26 (1)-(2), 26a (1), 24b (3), 31 S. 4, 32 (6) S. 1; SGB XI § 55 (3):
-- Married spouses electing separate assessment (`assessmentUnit = "separate"`) in 2026 are assessed
-- individually through DeTax26 (`--separate`), retaining both parents' child status, half child
-- allowances (§ 32 (6) S. 1), half Kindergeld comparison (§ 31 S. 4), and no § 24b single-parent relief.
def pitLine26 (args : List String) (j : Json) : Json :=
  let j26 := at2026 j
  let args' :=
    if !args.contains "--separate" &&
       (j26.getObjValAs? String "assessmentUnit").toOption == some "separate" &&
       (j26.getObjValAs? Bool "married").toOption == some true then
      args ++ ["--separate"]
    else args
  nrLineDe args' j26 (copyLine args' j26)

end DeGlobal.Y2026
