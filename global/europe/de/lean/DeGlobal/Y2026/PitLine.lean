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
/- The line as of tax year 2026. A company line without a household has no PIT line (`HouseholdLine.raw` = `null`): it is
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
application for unlimited liability and church tax. § 50 Abs. 1 Satz 4 (text of 12 Dec 2026, gesetze-im-internet.de):
"§ 10 Absatz 1, 1a Nummer 1, 3 und 4, Absatz 2 bis 6, die §§ 10a, 10c, 16 Absatz 4, die §§ 24b, 32, 32a Absatz 6, die
§§ 33, 33a, 33b, 35a und 35c sind nicht anzuwenden" (Satz 5 keeps § 10c only for § 49 Abs. 1 Nr. 4 wages): the rent
assessment has no Sonderausgaben-Pauschbetrag (B7 LAW_FIX 2026-12-12; it was deducted before). -/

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
          -- § 50 Abs. 1 Satz 4: no § 10c for the rent; the resident assessment deducts the 36 EUR Pauschbetrag (the only
          -- Sonderausgabe of this line), so it is added back here
          TaxKernel.K.«rentalIncome».name (toJson (rent + gfb2026 + DeTax26.y2026.sonderausgabenPausch)))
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

-- B7 statute tests: begin (euro cents, 2026; expected values by arithmetic from the anchored Grundfreibetrag and § 32a tariff (DeGlobal/Anchors.lean); not the model's output)
section B7Nr
open Lean
private def b7j (resident : Bool) (rent : Nat) : Json :=
  Json.mkObj [("id", "n"), ("year", (2026 : Nat)), ("rentalIncome", rent),
    ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("resident", resident)]])]
private def b7nr (resident : Bool) (rent : Nat) : Int :=
  let j : Json := Json.mkObj [("id", "n"), ("year", (2026 : Nat)), ("rentalIncome", rent),
    ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("resident", resident)]])]
  DeGlobal.Y2026.centsOfNum ((DeGlobal.Y2026.nrLineDe [] j (DeGlobal.Y2026.copyLine [] j)).getObjValD TaxKernel.K.«incomeTax».name)
/- EStG § 50 Abs. 1 Satz 2: for a beschränkt Steuerpflichtiger "§ 32a Absatz 1 ist mit der Maßgabe anzuwenden, dass das
   zu versteuernde Einkommen um den Grundfreibetrag ... erhöht wird" (2026: 12 348 EUR); Satz 3: § 10c (the 36 EUR
   Sonderausgaben-Pauschbetrag) is not applied to him. § 32a Abs. 1 Satz 2 Nr. 2 (2026): (914,51 y + 1 400) y,
   y = (zvE - 12 348) / 10 000, rounded down to the euro.
   Non-resident with 1 000 EUR rent: zvE 1 000 + 12 348 = 13 348, y = 0,1: (91,451 + 1 400) x 0,1 = 149,15 -> 149.
   5 000 EUR rent: zvE 17 348, y = 0,5: (457,255 + 1 400) x 0,5 = 928,63 -> 928.
   A resident with the same 1 000 rent: 1 000 - 36 below the Grundfreibetrag: 0. -/
-- provenance: statute (EStG § 50 Abs. 1 Sätze 2-3, § 32a Abs. 1 (2026), via anchor anchor_DeGlobal_Y2026_gfb2026)
#guard DeGlobal.Y2026.centsOfNum ((DeGlobal.Y2026.nrLineDe [] (b7j false 1000) (DeGlobal.Y2026.copyLine [] (b7j false 1000))).getObjValD TaxKernel.K.«incomeTax».name) == 14900
#guard DeGlobal.Y2026.centsOfNum ((DeGlobal.Y2026.nrLineDe [] (b7j false 5000) (DeGlobal.Y2026.copyLine [] (b7j false 5000))).getObjValD TaxKernel.K.«incomeTax».name) == 92800
#guard DeGlobal.Y2026.centsOfNum ((DeGlobal.Y2026.nrLineDe [] (b7j true 1000) (DeGlobal.Y2026.copyLine [] (b7j true 1000))).getObjValD TaxKernel.K.«incomeTax».name) == 0
end B7Nr
-- B7 statute tests: end

-- B9 statute tests: begin (non-resident dividends and the 2026 Minijob limit, wrong-number detection)
/- B9 (euro cents, 2026): EStG § 43a (1) S. 1 Nr. 1 (law/estg___43a_20261211.txt) 25 % Kapitalertragsteuer, final for a
beschränkt Steuerpflichtiger (§ 50 (2) S. 1, law/estg___50_20261212.txt), and SolZG § 4 5,5 %: dividends 12 345 -> 3 086,25
income tax and 169,74 Soli (5,5 % x 3 086,25 = 169,74375), through nrLineDe (the B7 guards test rent only). SGB IV § 8 (1a)
(law/sgb_4___8_20261211.txt: "der Mindestlohn mit 130 vervielfacht, durch drei geteilt und auf volle Euro aufgerundet") with the
2026 Mindestlohn (law/milov5___1_b9_20261212.txt: "13,90 Euro brutto je Zeitstunde"): 13,90 x 130 / 3 = 602,33 -> 603 a month,
7 236 a year: wages 7 236 are a Minijob (employer RV 15 % = 1 085,40, SGB VI § 172 (3)), 7 237 are not (svPersonP y2026). -/
section B9NrMini
open Lean
private def b9nj (d : Nat) : Json := Json.mkObj [("id", "n"), ("year", (2026 : Nat)), ("dividends", d), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("resident", false)]])]
-- provenance: statute (EStG §§ 43a (1) S. 1 Nr. 1, 50 (2) S. 1; SolZG § 4, law/estg___43a_20261211.txt, law/estg___50_20261212.txt)
#guard DeGlobal.Y2026.centsOfNum ((DeGlobal.Y2026.nrLineDe [] (b9nj 12345) (DeGlobal.Y2026.copyLine [] (b9nj 12345))).getObjValD TaxKernel.K.«incomeTax».name) == 308625
#guard DeGlobal.Y2026.centsOfNum (((DeGlobal.Y2026.nrLineDe [] (b9nj 12345) (DeGlobal.Y2026.copyLine [] (b9nj 12345))).getObjValD TaxKernel.K.«surtaxes».name).getObjValD TaxKernel.K.«Soli».name) == 16974
-- provenance: statute (SGB IV § 8 (1a), MiLoV5 § 1, SGB VI § 172 (3), law/sgb_4___8_20261211.txt, law/milov5___1_b9_20261212.txt)
#guard (DeTax26.svPersonP DeTax26.y2026 40 7236 0 0 false 0).minijob && (DeTax26.svPersonP DeTax26.y2026 40 7236 0 0 false 0).erRv == 108540
#guard !(DeTax26.svPersonP DeTax26.y2026 40 7237 0 0 false 0).minijob
end B9NrMini
-- B9 statute tests: end
