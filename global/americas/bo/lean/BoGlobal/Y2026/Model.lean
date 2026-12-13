import BoGlobal.Model
import BoGlobal.Y2026.PitLine
import BoGlobal.Y2026.Capital
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Bolivia: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: y2026/research/bo.json. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/bo_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x copy), stacked capital income | changed (A): SMN Bs 3 300, credit 1 SMN (builder B5, Y2026/PitLine.lean, Y2026/Capital.lean; reviewer R4 bo pit, 0) | |
| others | unknown unless listed in `familyYear` | |
-/

namespace BoGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5121 excises" =>
    .same "SIN Ley 843 texto ordenado actualizado al 31/10/2026, Anexo art. 79 Tabla 1: demas tabacos 50 %. Classified beverages and cigarettes are not computed on the 2026 key: annual RND102500000049 unread; DS5563 additional fifth beverage table read, but final sole fifth-business-day publication commencement unresolved. Ley1733 IVA regulatory commencement unresolved. Owner BO official-source dossier LAW_READ_RESUME3.md; original consumption limitations preserved."
  | "1200 Alícuota Adicional IUE Financiero" =>
    .same "2026 Ley843art51ter as amended by Ley921artUnico/finalUnica (from2017) and Ley1356additional8; current official SIN31October2026 text unchanged for ASFI scope. DS3005art3 closing RAI/patrimonio, strict>6%, primary-law25%; APS/adjusted bases uncomputed; FINANCIAL_FIX_LAW.md."
  | "1200 Impuesto sobre las Utilidades de las Empresas (IUE)" =>
    .same "SIN Ley 843 texto ordenado actualizado al 31/10/2026 (impuestos.gob.bo, 2026/11 upload): arts. 50 (IUE 25 %) and 51 (12,5 % on payments abroad) as in 2025 (errata reviewer L5 bo 5, 6, A)"
  | "1100 RC-IVA transport cooperative member work" =>
    .same "DS5196art2(I)(b)/II, published14August2024; current official SIN31October2026 operative reproduction unchanged; Ley843art30 fixed13%; claimed credit/source/recipient facts uncomputed; COOP_RCIVA_LAW.md."
  | "5112 Impuesto a las Transacciones on professional receipts" => .same "Ley843arts72-77/DS21532arts4,7; official SIN September2023 and31October2026 charging clauses unchanged: tres por ciento (3%) on qualified general-regime gross domestic profession receipts; standard BO receipt convention, optional qualified base, foreign/exempt/IUE-credit claims separate; owner BO."
  | "1100 capital income and gains stacked on the 1.x model" => .replace [BoGlobal.Y2026.Capital.capF26]
  | "2200 employer pension contributions (Ley 065)" => .same "Ley 065 arts. 4/83 a)/87 c), Glossary Total Ganado; DS 778 art. 6 I/III; Ley 1582 art. 2 II (3.5%); 60 monthly SMN cap on known individual wage under equal-month convention, 2026 SMN3300 (DS5516art23); aggregate company pay distribution and current premium-age annex unresolved (owner BO)"
  | "2200 employer health contribution (Ley 924)" => .same "Ley 924 (1987) art. 3: aporte patronal 10 %; SIN RND 102500000052 (Dec 2025, official) art. 5 b) states 10 %; no 2026 act on the rate found (Gaceta Oficial unreachable) (reviewer R5 bo 17, B; builder B5)"
  | "3000 employer housing contribution (D.S. 28794)" =>
    .same "DS 0986 de 21.09.2011 arts. 11 a)/12 I: dos por ciento (2%) del aporte patronal público y privado para vivienda; transitoria tercera II from fiscal2012, no annual indexed rate. Official AEVIVIENDA financing source, HOUSING_CITATION_LAW.md; both-year rate retained, payroll base/exemptions and complete later amendment history not certified by this read."
  | "4200 impuesto a las grandes fortunas" =>
    .same "SIN official compilation updated 31 October 2026, Ley 1357 arts. 3-10 and DS 4436 arts. 3-8: individual IGF at 31 December, above BOB 30 million; whole-base rates 1.4/1.9/2.4 percent less BOB 150000/350000/600000. Existing arithmetic retained; residence/situs, qualifying loan capital, exclusions, statutory valuations and paid-tax credits incompletely represented. Owner official-source dossier WEALTH_FIX_LAW.md"
  | "4300 Impuesto a la Transmisión Gratuita de Bienes (Ley 843 Título VI)" => .replace [BoGlobal.Tgb.family] -- owner BO2026 conditions/company transfer input, TGB_FIX_LAW.md;2025history open
  | "4100 recurrent property (4100) (reviewer F2)" => .same "Reviewer R21 (NEEDS25): Ley 843 Titulo IV as in the SIN texto ordenado updated to 31.10.2026 (official; every amendment carries an editor note): the last change to these articles is Ley 2493 of 4.8.2003, so the 2025 and 2026 text is the same; art. 63 has the Executive update the band amounts by the official USD/BOB rate, which has stayed at 6.96 since 2011. Deloitte Highlights 2025 and 2026 describe the same municipal tax. IPBI: marginal scale of art. 57 on the avaluo fiscal (art. 54) with fixed amounts 0 / 700 / 1 700 / 3 700 Bs; La Paz applies this scale through its own municipal tax law, and its cadastral discounts (heritage values) are outside the scale. Grade B (text A; the municipal adoption from the guides). (reviewer F2)"
  | "5120 Impuesto al Juego (IJ) (reviewer K3)" => .replace [BoGlobal.K3Records11.family26]
  | "6000 Impuesto a las Transacciones Financieras (ITF) (reviewer K4)" => .replace [BoGlobal.K4Attr13.family26]
  | "5111 IVA" => .same "2026 hydrocarbon-import exception: Ley1613art9 carried by Ley1705additional3; DS5533art2/Annex, Gaceta1998 30Jan2026 (official Aduana copy). Qualified dated customs basket imports are exempt; origin alone is insufficient. Ordinary 2026 IVA price basis/commencement remains carried forward and unverified; declared net producer baskets are specifically uncomputed because that commencement is unread (PRODUCER_VAT_BASE_LAW.md); HYDRO_IVA_FIX_LAW.md."
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "Reviewer R4 bo pit (A): SIN Ley 843 Texto Ordenado al 31.10.2026: art. 26 I (minimo no imponible 2 SMN) and art. 30 (13 %) unchanged; D.S. 21531 art. 8 c) 2 as modified by D.S. 5383 (1.5.2025), Disposicion Adicional Unica: the employees' presumed IVA credit is 13 % of ONE SMN; SMN 2026 Bs 3 300 (D.S. 5516 of 13.1.2026; MTEPS communique DGTHSO-014/2026; from 1.1.2026 per secondary reports); the SIP 60-SMN cap moves with the SMN (ANS rates and thresholds: Ley 1582 art. 2 II from 2024 (official APS PDF, owner BO)); 1.x copy BoGlobal/Y2026/Pit (build/bB5/bo_patch26.py), builder B5",
    families := familyYear,
    absent := [],
    notes := ["Bolivia 2026: kernel 2.10.0 dated model; family statuses in BoGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => BoGlobal.Consumption.unsupported args g ++ BoGlobal.Property.wealthUnsupported g ++ BoGlobal.Social.unsupported args g ++ BoGlobal.K4Attr13.notes26 g ++ BoGlobal.K3Records11.notes26 g ++ BoGlobal.F2Property8.notes26 g ++ [] ++ BoGlobal.Capital.unsupported args g ++ BoGlobal.Tgb.notes g ++ BoGlobal.Corporate.financialNotes g ++ BoGlobal.ProfessionalIT.notes g }

def modelPreHome : GlobalModel := BoGlobal.model.forYear plan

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

def homeFamilies : List String := ["4100 recurrent property (4100) (reviewer F2)"]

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

/-- Interest on loans from the owners that is not deductible (3 Dec 2026). Decreto Supremo N° 24051 (Reglamento
del Impuesto sobre las Utilidades de las Empresas; Servicio de Impuestos Nacionales, compendio of September 2025,
read 3 Dec 2026) art. 18 k: not deductible are «Los intereses pagados por los capitales invertidos en préstamo a la
empresa por los dueños o socios de la misma, en la porción que dichos intereses excedan ... la tasa bancaria activa
publicada por el Banco Central de Bolivia vigente en cada fecha de pago. Los intereses deducibles no podrán superar
el treinta por ciento (30%) del total de intereses pagados por la empresa a terceros en la misma gestión. Los
intereses pagados no deducibles ... se agregarán al monto imponible para la liquidación de este impuesto».
Inputs on the company: `relatedLoanInterest` (interest paid to owners or partners, already deducted in `profit`)
and `thirdPartyInterest` (interest paid to third parties in the year). The part above 30 % of the third-party
interest is added back and bears the tax at 25 %. The first limit (the central bank's lending rate at each payment
date) needs the loan and its rate and is not applied; interest on loans from abroad (LIBOR + 3 %) is not told
apart. -/
def boCompanyJson (g : CanonGlobal) : Lean.Json :=
  match g.raw.getObjVal? TaxKernel.K.«company».name with
  | .ok j => j
  | .error _ => Lean.Json.null

def boInteresNoDeducible (related third : Int) : Int := max 0 (max 0 related - divR .down (30 * max 0 third) 100)

def interesesSocios26 : Family :=
  { name := "1200 IUE sobre intereses a dueños o socios no deducibles (D.S. 24051 art. 18 k)", covers := [.cit],
    run := fun _ g _ =>
      if g.entity != .company then [] else
      let j := boCompanyJson g
      let add := boInteresNoDeducible (TaxKernel.K.«relatedLoanInterest».int j) (TaxKernel.K.«thirdPartyInterest».int j)
      let due := divR .down (25 * add) 100
      if due ≤ 0 then [] else
      [flatCharge .cit "IUE, intereses a dueños o socios no deducibles" due (base := add)
        (statute := "D.S. 24051 art. 18 k: interest paid to owners or partners above 30 % of the interest paid to third parties is added to the taxable amount; IUE 25 %")] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard boInteresNoDeducible 198000 0 == 198000
#guard boInteresNoDeducible 198000 400000 == 78000
-- provenance: statute (Ley 843 text SIN al 31.10.2026, law/bo_ley843_to_sin_al2026-10-31_20261127.txt line 13106: "Los intereses deducibles no podrán superar el treinta por ciento (30%) del total de intereses pagados por la empresa a terceros"; 98765*30/100 = 29629.5 -> 29629; 123457 - 29629 = 93828)
#guard boInteresNoDeducible 123457 98765 == 93828

def model : GlobalModel :=
  { modelBase26 with
    families := modelBase26.families ++ [interesesSocios26] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (BoGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

end BoGlobal.Y2026

namespace BoGlobal
open TaxKernel TaxKernel.Global

/-- Bolivia with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end BoGlobal
