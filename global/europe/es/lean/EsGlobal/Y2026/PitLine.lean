import EsGlobal.Model
import EsGlobal.Y2026.Pit.Legacy
import TaxKernel.Keys

/-! # Spain 2026: the PIT line (the 1.x model copied by y2026/tools/pit_copy.py; 2026 parameters patched in
`Y2026/Pit/Params.lean` (`yp2026`, `ypFor 2026`) and `Y2026/Pit/Work.lean` (solidaridad 2026) by build/b2/es_patch26.py)

`copyLine` is `EsGlobal.pitLine` on the copy, with the year the line gives (for every year but 2026 byte-identical to
`EsGlobal.pitLine`); `pitLine26` the 2026 model's PIT (tax year 2026 whatever the line says). -/

namespace EsGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json := EsGlobal.pitLine args j

def copyLine (args : List String) (j : Json) : Json :=
  let force := if args.contains "--separate" then some ESTax26.Filing.separate
    else if args.contains "--joint" then some ESTax26.Filing.joint else none
  match parseCanon (EsGlobal.withResidentialRent j) with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c =>
    let f := match force with
      | some f => some f
      | none => match c.str? "filing" with
        | some "joint" => some ESTax26.Filing.joint
        | some "separate" => some ESTax26.Filing.separate
        | _ => none
    ESTax26.compute f c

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

/-! ## Non-resident adults (gfr1, 2026-11-30)
A person who is not resident in Spain is not an IRPF taxpayer (LIRPF art. 8.1) but pays the Impuesto sobre la Renta de
no Residentes on income obtained in Spain, each accrual separately (TRLIRNR, RDLeg. 5/2004, art. 15.1; BOE consolidated
text of 26 Nov 2026, in force for 2026). Art. 24.1: «la base imponible ... estará constituida por su importe íntegro
... sin que sean de aplicación los porcentajes multiplicadores del artículo 23.1 ..., ni las reducciones». Art. 25.1:
«a) Con carácter general el 24 por 100. No obstante, el tipo de gravamen será el 19 por ciento cuando se trate de
contribuyentes residentes en otro Estado miembro de la Unión Europea o del Espacio Económico Europeo con el que exista
un efectivo intercambio de información tributaria»; b) pensions on the scale 8 % to 12 000, 30 % to 18 700, 40 %
above; f) 19 % on dividends, interest and gains. So no personal minimum and no autonomous scale. Applied when every
adult is declared non-resident (`resident` or `taxResident` false); EU/EEA from `residenceCountry`, absent = the
general 24 %. Not applied: the art. 24.6 deduction of expenses for EU/EEA residents; `rentalIncome` is taken as the
base as given. -/

def adultNonresident (a : Json) : Bool :=
  (a.getObjValAs? Bool "resident").toOption == some false ||
  (a.getObjValAs? Bool "taxResident").toOption == some false

def euEeaStates : List String :=
  ["AT", "BE", "BG", "HR", "CY", "CZ", "DK", "EE", "FI", "FR", "DE", "GR", "EL", "HU", "IE", "IT", "LV", "LT", "LU",
   "MT", "NL", "PL", "PT", "RO", "SK", "SI", "SE", "IS", "LI", "NO"]

def irnrBp (x bp : Int) : Int := x * bp / 10000

/-- TRLIRNR art. 25.1 b): the pension scale, on annual cents. -/
def irnrPension (p : Int) : Int :=
  let p := max p 0
  irnrBp (min p 1200000) 800 + irnrBp (max 0 (min p 1870000 - 1200000)) 3000 + irnrBp (max 0 (p - 1870000)) 4000

/-- The IRNR of a household whose every adult is non-resident, in cents; `none` otherwise. -/
def irnrCents? (j : Json) : Option Int :=
  let adults := ((j.getObjValD TaxKernel.K.«adults».name).getArr?.toOption.getD #[]).toList
  if adults.isEmpty || !adults.all adultNonresident then none else
  match parseCanon (EsGlobal.withResidentialRent j) with
  | .error _ => none
  | .ok c =>
    let h := ESTax26.toHH c
    let eu (a : Json) : Bool := euEeaStates.contains ((a.getObjValAs? String "residenceCountry").toOption.getD "").toUpper
    -- TRLIRNR arts. 13.1 c) 1.º, 24.1 & LIRPF arts. 17.1 e), 43.1.1.º e): employer pension plan
    -- contributions («Por su importe») enter gross employment income without art. 51/52 reductions.
    let epc (a : Json) : Int := max 0 (ESTax26.centsField a "employerPensionContribution")
    let work := (List.range adults.length).foldl (fun s i =>
      let grossWork := h.wages.getD i 0 - h.employerPlans.getD i 0 + epc (adults.getD i Json.null) + h.selfEmp.getD i 0
      s + irnrBp grossWork (if eu (adults.getD i Json.null) then 1900 else 2400)
        + irnrPension (h.pensions.getD i 0)) 0
    some (work + irnrBp h.savings 1900 + irnrBp h.rental (if adults.all eu then 1900 else 2400))

def irnrLine (j out : Json) : Json :=
  match irnrCents? j, out.getObjVal? TaxKernel.K.«incomeTax».name with
  | some t, .ok _ =>
    let notes := match out.getObjVal? TaxKernel.K.«unsupported».name with | .ok (.arr a) => a | _ => #[]
    ((out.setObjVal! TaxKernel.K.«incomeTax».name (ESTax26.jc t)).setObjVal! TaxKernel.K.«localIncomeTax».name (ESTax26.jc 0)).setObjVal! TaxKernel.K.«unsupported».name
      (Json.arr (notes.push (Json.str "every adult non-resident: IRNR (TRLIRNR arts. 24.1, 25.1 a), b), f)) in place of IRPF; incomeTax is the IRNR, no autonomous part; art. 24.6 expenses not deducted")))
  | _, _ => out

def pitLine26 (args : List String) (j : Json) : Json := irnrLine (at2026 j) (copyLine args (at2026 j))

/-! Guards (PATTERN.md § 7): an employee aged 40 (Madrid) by annual wages, ejercicio 2026 against 2025. -/
def hh (w : Nat) : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", w)]])]
def ss (j : Json) : String := (j.getObjValD TaxKernel.K.«employeeSocial».name).compress
-- MEI 0,13 -> 0,15 %: 6,50 % of 30 000 = 1 950 (2025: 6,48 % = 1 944)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ss (pitLine26 [] (hh 30000)) == "1950" && ss (origLine [] (hh 30000)) == "1944"
-- tope 4 909,50 -> 5 101,20 a month: 60 000 is above the 2025 tope (58 914) and below the 2026 one (61 214,40)
#guard ss (pitLine26 [] (hh 60000)) == "3900" && ss (origLine [] (hh 60000)) == "3819.26"
-- solidaridad 2026: 61 214,40 x 6,5 % + 6 121,44 x 0,19 % + 2 664,16 x 0,21 % = 3 996,15 (each part rounded)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ss (pitLine26 [] (hh 70000)) == "3996.15" && ss (origLine [] (hh 70000)) == "3835.3"
-- the IRPF follows only through the SS deduction (escalas unchanged)
#guard [30000, 60000, 100000].map (fun w => jsonIncomeTax (pitLine26 [] (hh w))) == [4598, 13916, 30711]
#guard [30000, 60000, 100000].map (fun w => jsonIncomeTax (origLine [] (hh w))) == [4600, 13945, 30786]
#guard jsonIncomeTax (pitLine26 [] (hh 0)) == jsonIncomeTax (origLine [] (hh 0))
-- gfr1: non-resident employee, 30 000 wages: 24 % = 7 200 (TRLIRNR art. 25.1 a)); EU resident 19 % = 5 700
def hhNr (w : Nat) (rc : String) : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", w), ("resident", false), ("residenceCountry", Json.str rc)]])]
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard jsonIncomeTax (pitLine26 [] (hhNr 30000 "US")) == 7200 && jsonIncomeTax (pitLine26 [] (hhNr 30000 "FR")) == 5700
-- TRLIRNR arts. 13.1 c) 1.º, 24.1, 25.1 a) & LIRPF arts. 17.1 e), 43.1.1.º e): employer pension contributions
-- are part of the non-resident gross employment base without art. 51/52 reductions (no double count under resident=false).
def hhNrEpc (w epc : Nat) (key : String) (rc : String) : Json :=
  Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", w), ("employerPensionContribution", epc), (key, false), ("residenceCountry", Json.str rc)]])]
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard jsonIncomeTax (pitLine26 [] (hhNrEpc 32678 10000 "taxResident" "")) == 10243
#guard jsonIncomeTax (pitLine26 [] (hhNrEpc 32678 10000 "resident" "")) == 10243
#guard jsonIncomeTax (pitLine26 [] (hhNrEpc 32678 10000 "taxResident" "FR")) == 8109
#guard jsonIncomeTax (pitLine26 [] (hhNrEpc 32678 0 "taxResident" "")) == 7843

end EsGlobal.Y2026

-- B7 statute tests: begin (euro cents, 2026; expected values by arithmetic from the anchored TRLIRNR scale (EsGlobal/Anchors.lean); not the model's output)
section B7Irnr
open Lean
private def b7nr (a : List (String × Json)) : Json :=
  (Json.mkObj [("id", "n"), ("year", (2026 : Nat)), ("adults", Json.arr #[Json.mkObj ([("age", toJson (70 : Nat)), ("resident", toJson false)] ++ a)])])
/- TRLIRNR art. 25.1 b) (2026): pensions of a non-resident: 8 % to 12.000 euros, 30 % on the next 6.700, 40 % above
   18.700: 20.000 -> 960 + 2.010 + 520 = 3.490 euros; 12.000 -> 960; 18.700 -> 2.970. Art. 25.1 a): wages 24 %, 19 % for
   a resident of another EU / EEA state: 10.000 -> 2.400 / 1.900. -/
-- provenance: statute (TRLIRNR art. 25.1 b), via anchor anchor_EsGlobal_Y2026_irnrPension)
#guard [12000, 18700, 20000].map (fun (p : Nat) => EsGlobal.Y2026.irnrCents? (b7nr [("pension", toJson p)])) == [some 96000, some 297000, some 349000]
-- provenance: statute (TRLIRNR art. 25.1 a), via anchor anchor_EsGlobal_Y2026_irnrPension)
#guard EsGlobal.Y2026.irnrCents? (b7nr [("wages", toJson (10000 : Nat))]) == some 240000
#guard EsGlobal.Y2026.irnrCents? (b7nr [("wages", toJson (10000 : Nat)), ("residenceCountry", toJson "FR")]) == some 190000
end B7Irnr
-- B7 statute tests: end

-- O2C tests (13 Dec 2026): TRLIRNR art. 25.1 a), f) rates on savings and rent of a non-resident (2026; text
-- `law/trlirnr_boe_20261211.txt` sha256 ea75bb8a3cbbe87f, l. 714 «Con carácter general el 24 por 100 ... el 19 por
-- ciento cuando se trate de contribuyentes residentes en otro Estado miembro», l. 744 «f) El 19 por ciento»).
section O2cIrnr
open Lean
private def o2cNr (rc extra : String) : Json :=
  match Json.parse ("{\"id\":\"n\",\"year\":2026,\"adults\":[{\"age\":52,\"resident\":false,\"residenceCountry\":\"" ++ rc ++ "\"}]," ++ extra ++ "}") with
  | .ok j => j | .error _ => Json.null
/- interest 1.234,57 € = 123.457 cents x 19 % = 23.456,83 -> 23.456 (truncated); rent 2.345,67 € = 234.567 cents:
   US resident 24 % = 56.296,08 -> 56.296; FR resident 19 % = 44.567,73 -> 44.567. -/
-- provenance: statute (TRLIRNR art. 25.1 a), f))
#guard EsGlobal.Y2026.irnrCents? (o2cNr "US" "\"interest\":1234.57") == some 23456
#guard EsGlobal.Y2026.irnrCents? (o2cNr "US" "\"rentalIncome\":2345.67") == some 56296
#guard EsGlobal.Y2026.irnrCents? (o2cNr "FR" "\"rentalIncome\":2345.67") == some 44567
end O2cIrnr
