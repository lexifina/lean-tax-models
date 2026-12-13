import PaGlobal.Model
import TaxKernel.Global2
import PaGlobal.Y2026.Capital
import TaxKernel.Global2.Benefits
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# PA: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: y2026/research/pa.json. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/pa_cfg.json`.

| 2025 family | 2026 |
|---|---|
| ITBMS, ISR PJ, CSS employer | unchanged (B) | same |
| PIT | unchanged (B, CIAT) | |
| others | unknown | |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).
-/

namespace PaGlobal.Y2026
open TaxKernel TaxKernel.Global

-- monitor:begin (MB6 pa.real_estate_transfer_tax)
/-- Monitor MB6 (2026-11-24): Ley 546 de 31 de agosto de 2026 (Gaceta Oficial 30601-B; art. 4: in force the day after its
promulgation, 1.9.2026), art. 1 (Ley 106 de 1974 art. 4): the first sale of new housing within two years of its occupancy
permit is exempt on the first B/.120,000 of the base (art. 1: the price or the cadastral value, the higher); the excess is
taxed at 0.50 / 1.00 / 1.40 / 1.60 / 1.80 % when the base is above 120,000 and at most 130,000 / 150,000 / 170,000 /
190,000 / 200,000, and at the general 2 % above 200,000; sales formalised before 1.9.2026 keep the full exemption (art. 2).
Not modelled: art. 2's 30-month window for permits issued before 1.9.2026 (the line's newBuild flag is the 2-year test). -/
def newHousing26 : TransferLevy :=
  { tax := PaGlobal.RealProperty.trTax, side := .seller, base := .priceOr [.cadastralValue], exempt := 120000,
    conds := [.newBuild true, .prop (.use [.residential])], validFrom := some ⟨2026, 9, 1, by decide⟩,
    rate := { bands := [{ upTo := 10000, rateNum := 5 }, { upTo := 30000, rateNum := 10 }, { upTo := 50000, rateNum := 14 },
                        { upTo := 70000, rateNum := 16 }, { upTo := 80000, rateNum := 18 }, { rateNum := 20 }],
              rateDen := 1000, whole := true },
    statute := "Ley 106 de 1974 art. 4 as amended by Ley 546 de 31.8.2026 (Gaceta Oficial 30601-B, in force 1.9.2026): first sale of new housing within two years of the occupancy permit: the first B/.120,000 of the base exempt, the excess at 0.5 / 1.0 / 1.4 / 1.6 / 1.8 % for a base to 130,000 / 150,000 / 170,000 / 190,000 / 200,000 and at 2 % above 200,000 (monitor MB6)" }
def transfers26 : List TransferLevy := PaGlobal.RealProperty.transfers ++ [newHousing26]
def realProperty26 : Family := propertyLevyFamily PaGlobal.RealProperty.name PaGlobal.RealProperty.levies transfers26
def realPropertyNotes26 (g : CanonGlobal) : List String := propertyLevyNotes PaGlobal.RealProperty.levies transfers26 g
def rpDues26 (g : CanonGlobal) : List Int := (realProperty26.run [] g []).map (·.due)
-- by hand (Ley 546 art. 1): new housing sold 1.10.2026 at 140 000: (140 000 - 120 000) x 1.0 % = 200; 125 000: 5 000 x 0.5 % = 25;
-- 195 000: 75 000 x 1.8 % = 1 350; 250 000 (15.12.2026): 130 000 x 2 % = 2 600; sold 31.8.2026: exempt (art. 2);
-- a resale (not new) of 200 000: 2 % = 4 000 (the 2025 levy, unchanged)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard rpDues26 (PaGlobal.RealProperty.hh 2026 "{\"cadastralValue\":100000,\"use\":\"residential\",\"transfers\":[{\"price\":140000,\"newBuild\":true,\"role\":\"seller\",\"date\":\"2026-10-01\"}]}") == [200]
#guard rpDues26 (PaGlobal.RealProperty.hh 2026 "{\"cadastralValue\":100000,\"use\":\"residential\",\"transfers\":[{\"price\":125000,\"newBuild\":true,\"role\":\"seller\",\"date\":\"2026-10-01\"}]}") == [25]
#guard rpDues26 (PaGlobal.RealProperty.hh 2026 "{\"cadastralValue\":100000,\"use\":\"residential\",\"transfers\":[{\"price\":195000,\"newBuild\":true,\"role\":\"seller\",\"date\":\"2026-10-01\"}]}") == [1350]
#guard rpDues26 (PaGlobal.RealProperty.hh 2026 "{\"cadastralValue\":100000,\"use\":\"residential\",\"transfers\":[{\"price\":250000,\"newBuild\":true,\"role\":\"seller\",\"date\":\"2026-12-15\"}]}") == [2600]
#guard rpDues26 (PaGlobal.RealProperty.hh 2026 "{\"cadastralValue\":100000,\"use\":\"residential\",\"transfers\":[{\"price\":140000,\"newBuild\":true,\"role\":\"seller\",\"date\":\"2026-08-31\"}]}") == []
#guard rpDues26 (PaGlobal.RealProperty.hh 2026 "{\"cadastralValue\":100000,\"use\":\"residential\",\"transfers\":[{\"price\":200000,\"newBuild\":false,\"role\":\"seller\",\"date\":\"2026-10-01\"}]}") == [4000]
-- monitor:end (MB6 pa.real_estate_transfer_tax)

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((PaGlobal.model.families.filter fun f => ["Impuesto de Transferencia de Bienes Corporales Muebles y la Prestación de Servicios (ITBMS)", "1200 Impuesto sobre la renta (personas jurídicas)", "2200 CSS employer quota"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ([] : List String).any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "Impuesto de Transferencia de Bienes Corporales Muebles y la Prestación de Servicios (ITBMS)" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ "; 2026: ITBMS 7 % unchanged for 2026: no 2025-26 measure on the rate (research pa.json, CIAT tax-rate database: secondary, B)" } })
  | "1200 Impuesto sobre la renta (personas jurídicas)" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ if ch.tax.startsWith "Withholding tax (non-residents)" then "; 2026: Código Fiscal (withholding on payments to non-residents) untouched by the 2025-26 laws indexed in Legispan (Legispan (api/search/norm, Gaceta text per law): Leyes 461-564 of 2025-26 indexed except 501, 529, 530, 540; only Ley 526 de 2026 amends the Código Fiscal income tax (art. 707-F chapter, art. 710 par. 7, art. 762-M)) (errata reviewer L5 pa 6, B)" else "; 2026: ISR personas juridicas 25 % unchanged for 2026: no 2025-26 measure on the rate (research pa.json, CIAT-led: secondary, B)" } })
  | "2200 CSS employer quota" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ "; 2026: CSS cuota patronal 13,25 % unchanged in 2026: Ley 462 de 2025 steps the employer rate only on 1.3.2027 (14,25 %) and 1.3.2029 (research pa.json, B)" } })
  | "2300 CSS pensioner quota" => .same "Texto Único Ley51 art.96(6),(11), G.O.30284-B of22May2025: continuing unindexed 6.75% monthly statutory-pension quota in2026"
  | "2300 CSS independent IVM quota" => .same "Texto Único Ley51 arts.1(23),71,76,96(3), G.O.30284-B22May2025: continuing 9.36% declared-income IVM quota throughout2026; voluntary health separate"
  | "3000 Seguro Educativo (independent)" => .same "DG168/1971 Artículo Primero numeral3, Ley13/1987 art1, G.O.20858: continuing unindexed2.75% of declared annual independent income subject to PIT in2026"
  | "5121 Impuesto Selectivo al Consumo (bebidas alcohólicas)" =>
    .same "Ley 45 de 1995 untouched by the 2025-26 laws indexed in Legispan (Legispan (api/search/norm, Gaceta text per law): Leyes 461-564 of 2025-26 indexed except 501, 529, 530, 540; only Ley 526 de 2026 amends the Código Fiscal income tax (art. 707-F chapter, art. 710 par. 7, art. 762-M)) (errata reviewer L5 pa 3, B; A in 2025)"
  | "1100 capital income and gains stacked on the 1.x model" => .replace [PaGlobal.Y2026.Capital.capF26]
  | "4400 impuesto de transferencia de bienes inmuebles (2 %)" => .replace [realProperty26]  -- monitor MB6: Ley 546 de 2026 from 1.9.2026
  | "3000 Seguro Educativo (employer) (reviewer Y2)" => .replace [PaGlobal.Y2Wages8.family26]
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "ISR personas naturales (exempt to 11 000; 15 % to 50 000; 25 % above) unchanged for 2026 (research pa.json, CIAT-led: secondary, B); CSS employee quota not re-read",
    families := familyYear,
    absent := [{ oecd := .salesTax, why := "PwC WWTS Panama (all pages last reviewed 4.8.2026; significant developments: Law 526/2026 from FY 2027 only; individuals none). Grade B. (builder B13)" }, { oecd := .estate, why := "PwC WWTS Panama (all pages last reviewed 4.8.2026; significant developments: Law 526/2026 from FY 2027 only; individuals none). Grade B. (builder B13)" }] ++ [{ oecd := .propertyOther, why := "4500: not levied in 2025 and 2026: reviewer RF 2026-11-23: OECD Global Revenue Statistics (dataflow DSD_REV_COMP_GLOBAL@DF_RSGLOBAL, PAN, general government S13, heading 4500, % of GDP): 2022 0.000, 2023 0.000, 2024 0.000; nil (under 0.001 % of GDP) in every year published, so no tax is booked under this heading around the 2025-26 model years. The contribucion de valorizacion yields no recorded revenue. Grade B (dataset, no tax guide reviewed in 2026 contradicts). (reviewer X3)" }],
    notes := ["PA 2026: kernel 2.10.0 dated model; family statuses in PaGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => PaGlobal.Y2Wages8.notes26 g ++ realPropertyNotes26 g ++ PaGlobal.Social.pensionNotes g ++ PaGlobal.Social.independentNotes g ++ PaGlobal.Social.independentEducationNotes g ++ [] ++ droppedNotes args g }

def modelPreHome : GlobalModel := PaGlobal.model.forYear plan

/-- The standard home as property facts (2 Dec 2026). The property levies of this model read the line's "property"
object. A household line without that object that holds a home (`assets[]` kind home) or buys one (`purchases[]`
kind home) is read as the same facts: the home's assessed value where given, else its market value, as the
property's market, assessed and cadastral value; use residential, owner-occupied; its region as the zone; a purchase
as a transfer of an existing dwelling with the household as buyer (`firstHome` carried). The yearly levies are
computed on the home owned, the transfer levies on the home bought. A line with a "property" object is left as it
is. -/
def homeFacts (value assessed : Int) (zone : String) (transfer : Option Purchase) : Lean.Json :=
  let v := if assessed < 0 then value else assessed
  Lean.Json.mkObj ([("marketValue", Lean.toJson value), ("assessedValue", Lean.toJson v), ("cadastralValue", Lean.toJson v),
      ("use", Lean.Json.str "residential"), ("ownerOccupied", Lean.Json.bool true)]
    ++ (if zone == "" then [] else [("zone", Lean.Json.str zone)])
    ++ (match transfer with
        | some p => [("transfers", Lean.Json.arr #[Lean.Json.mkObj [("price", Lean.toJson p.price), ("firstHome", Lean.Json.bool p.firstHome),
            ("newBuild", Lean.Json.bool false), ("role", Lean.Json.str "buyer"), ("buyerType", Lean.Json.str (if p.nonResident then "nonResident" else "individual"))]])]
        | none => []))

def withProperty (g : CanonGlobal) (o : Lean.Json) : CanonGlobal :=
  { g with raw := match g.raw with
      | .obj _ => g.raw.setObjVal! TaxKernel.K.«property».name o
      | _ => Lean.Json.mkObj [("property", o)] }

/-- (the line as the home owned, the line as the home bought); `none` when the line is not bridged. -/
def homeLines (g : CanonGlobal) : Option (Option CanonGlobal × Option CanonGlobal) :=
  if g.entity == .company || (propObj? g.raw).isSome then none else
  let own := (g.assets.find? (·.kind == .home)).map fun a => withProperty g (homeFacts a.value a.assessed a.region none)
  let buy := (g.purchases.find? (·.kind == .home)).map fun p => withProperty g (homeFacts p.price p.assessed p.region (some p))
  if own.isNone && buy.isNone then none else some (own, buy)

def homeFamilies : List String := ["4400 impuesto de transferencia de bienes inmuebles (2 %)"]

def modelBase26 : GlobalModel :=
  { modelPreHome with
    families := modelPreHome.families.map fun f =>
      if homeFamilies.contains f.name then
        { f with run := fun a g p =>
            match homeLines g with
            | none => f.run a g p
            | some (own, buy) =>
              (match own with | some x => (f.run a x p).filter (fun ch => ch.transfer.isNone) | none => [])
              ++ (match buy with | some x => (f.run a x p).filter (fun ch => ch.transfer.isSome) | none => []) }
      else f,
    unsupported := fun args g =>
      match homeLines g with
      | none => modelPreHome.unsupported args g
      | some (own, buy) => modelPreHome.unsupported args ((buy.orElse fun _ => own).getD g) }

/-- Impuesto de inmuebles (2 Dec 2026). Código Fiscal arts. 764-A, 766 and 766-A as replaced by Ley 66 de 17 de
octubre de 2017 (Gaceta Oficial 28388-C; copy of the Dirección General de Ingresos, dgi.mef.gob.pa, read 2 Dec 2026
through OCR), in force from 1 January 2019. Art. 766: «La tarifa progresiva combinada de este impuesto sobre un
bien inmueble bajo el beneficio fiscal de patrimonio familiar tributario o la vivienda principal»: 0.00 % to
B/.120,000; 0.50 % on the excess to B/.700,000; 0.7 % above. Art. 766-A, «bienes inmuebles comerciales,
industriales, otras residencias, terrenos y otros»: 0.00 % to B/.30,000; 0.60 % to B/.250,000; 0.80 % to
B/.500,000; 1.00 % above. The base is «el valor catastral del terreno y construcción»: the asset's `assessed`
value, else its market value. A `home` is the vivienda principal; other real estate takes art. 766-A.
Not applied: the three-year exemption of a first purchase of a home between B/.120,000 and B/.300,000 (art. 766
parágrafo 1). A change of these articles after 2017 was not found; the tax office's page still cites Ley 66. -/
def paInmuebles (v : Int) (mainHome : Bool) : Int :=
  let sl (lo hi : Int) : Int := max 0 (min v hi - lo)
  if mainHome then divR .down (50 * sl 120000 700000 + 70 * max 0 (v - 700000)) 10000
  else divR .down (60 * sl 30000 250000 + 80 * sl 250000 500000 + 100 * max 0 (v - 500000)) 10000

def impuestoInmuebles26 : Family :=
  { name := "4100 Impuesto de inmuebles", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      g.assets.zipIdx.filterMap fun (a, i) =>
        if !a.kind.isRealEstate then none else
        let due := paInmuebles a.statutoryValue (a.kind == .home)
        if due ≤ 0 then none else
        some (flatCharge .propertyRecurrent "Impuesto de inmuebles" due (event := s!"asset {i + 1}") (base := a.statutoryValue)
          (statute := "Código Fiscal arts. 766 and 766-A (Ley 66 de 2017): main home 0.50 % above B/.120,000 and 0.70 % above B/.700,000; other property 0.60 % / 0.80 % / 1.00 % above B/.30,000")) }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard paInmuebles 150000 true == 150
#guard paInmuebles 800000 true == 3600
#guard paInmuebles 300000 false == 1720

/-- Interest the line states as paid by a resident company on a loan (incomePayers.interest) is ordinary taxable
income of the resident individual (Código Fiscal arts. 694, 700, 701 h)); bank-deposit interest stays outside. -/
def paLoanRoute (g : CanonGlobal) (c : HouseholdLine) : HouseholdLine :=
  let ip := (g.raw.getObjValD TaxKernel.K.«incomePayers».name).getObjValD TaxKernel.K.«interest».name
  let isLoan := TaxKernel.K.«payer».str ip == "company" && TaxKernel.K.«instrument».str ip == "loan" && TaxKernel.K.«payerResident».bool ip true
  match c.raw with
  | .obj _ => if !isLoan || c.interest <= 0 then c else { c with raw := c.raw.setObjVal! TaxKernel.K.«paLoanInterest».name (Lean.toJson c.interest) }
  | _ => c

/-- PASE-U (Programa de Asistencia Social Educativa Universal), national universal education cash transfer (tax year 2026).

Official sources (fetched 2026-12-04):
- Ley N° 148 de 21 de abril de 2020 (Gaceta Oficial Digital N° 29007, 21 April 2020), arts. 1, 4, 6, 7 and 14,
  https://s3-legispan.asamblea.gob.pa/legispan/NORMAS/2020/2020/LEY/Administrador%20Legispan_29007_2020_4_21_ASAMBLEA%20NACIONAL_148/law.pdf
- Ley N° 385 de 28 de junio de 2023 (Gaceta Oficial Digital N° 29813-C, 28 June 2023), amending arts. 2-5 and adding art. 6-A,
  https://s3-legispan.asamblea.gob.pa/legispan/NORMAS/2020/2023/LEY/Administrador%20Legispan_29813-C_2023_6_28_ASAMBLEA%20NACIONAL_385/law.pdf
- IFARHU official PASE-U page (dated 4 December 2026, confirming unindexed amounts active in 2026):
  https://www.ifarhu.gob.pa/pase-u/

Operative text:
- Art. 4: "El beneficio que se otorgará a los estudiantes que participen del Programa tendrá una asignación anual que se
  desglosará en tres pagos y que dependerá del nivel de enseñanza en que se encuentre cada estudiante, de conformidad con lo
  siguiente: 1. Doscientos setenta balboas (B/.270.00) para educación primaria, lo que corresponde a noventa balboas (B/.90.00)
  cada tres meses. 2. Trescientos sesenta balboas (B/.360.00) para educación premedia, lo que corresponde a ciento veinte
  balboas (B/.120.00) cada tres meses. 3. Cuatrocientos cincuenta balboas (B/.450.00) para educación media, lo que corresponde
  a ciento cincuenta balboas (B/.150.00) cada tres meses."
- Art. 7: "no habrá restricción en cuanto al número de beneficiarios en un mismo núcleo familiar."
- Art. 14: covers official and recognized private schools without an income test; private-school cap: "la suma de la matrícula
  y las mensualidades no deberá exceder los dos mil trescientos balboas (B/.2 300.00) anuales".

Statutory conditions:
- National scope (Republic of Panama): modelled (applied to 2026 household entities; excluded for company-only entities).
- No income test (universal): modelled.
- No cap on number of beneficiaries per household (art. 7): modelled.
- Education level (art. 4): approximated from child age (6-11 primaria B/.270, 12-14 premedia B/.360, 15-17 media B/.450);
  actual enrolment/grade and special or non-regular education (Ley 385/2023) are not modelled.
- Regular attendance, conduct, guardian school visits, vaccination/health control card, Escuela para Padres (art. 6), and the
  private-school B/.2,300 annual tuition+fees cap (art. 14): not modelled. -/
def paPaseUChild (age : Nat) : Int :=
  if 6 ≤ age && age ≤ 11 then 270
  else if 12 ≤ age && age ≤ 14 then 360
  else if 15 ≤ age && age ≤ 17 then 450
  else 0

def paPaseUTotal (g : CanonGlobal) : Int :=
  isum (g.household.children.map fun c => paPaseUChild c.age)

def paPaseURule26 : BenefitRule :=
  { name := "PASE-U (Programa de Asistencia Social Educativa Universal)",
    statute := "Ley 148 de 21 de abril de 2020 arts. 4, 6, 7 y 14 (modificada por Ley 385 de 28 de junio de 2023; IFARHU, 2026): B/.270 primaria (6-11), B/.360 premedia (12-14), B/.450 media (15-17) por estudiante; sin prueba de ingresos ni límite de beneficiarios",
    amount := fun g =>
      let amt := paPaseUTotal g
      if amt > 0 then some amt else none }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard paPaseUChild 0 == 0
#guard paPaseUChild 5 == 0
#guard paPaseUChild 6 == 270
#guard paPaseUChild 11 == 270
#guard paPaseUChild 12 == 360
#guard paPaseUChild 14 == 360
#guard paPaseUChild 15 == 450
#guard paPaseUChild 17 == 450
#guard paPaseUChild 18 == 0

def model : GlobalModel :=
  ({ modelBase26 with
    families := modelBase26.families ++ [impuestoInmuebles26],
    route := fun g => paLoanRoute g (modelBase26.route g) }).withBenefits [paPaseURule26]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard PaGlobal.model.families.all (fun f => !plan.isUnknown f)
#guard model.year == 2026

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["Impuesto de Transferencia de Bienes Corporales Muebles y la Prestación de Servicios (ITBMS)", "1200 Impuesto sobre la renta (personas jurídicas)", "2200 CSS employer quota"].all fun n => (PaGlobal.model.families.filter (·.name == n)).length == 1
end PaGlobal.Y2026

namespace PaGlobal
open TaxKernel TaxKernel.Global

/-- PA with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem dated_base : dated.base = model := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard modelledYears dated.forYear == [2025, 2026]

end PaGlobal
