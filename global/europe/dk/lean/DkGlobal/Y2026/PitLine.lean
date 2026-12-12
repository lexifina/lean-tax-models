import DkGlobal.Model
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! # Denmark 2026: the PIT line

The 1.x model (vendored DKTax, not edited) already holds indkomstaaret 2026 (`DKTax.p2026`, `paramsFor 2026`): lov nr. 482
af 22/05/2024 Section 1 (mellemskat 7,5 % above 641 200 kr., topskat 7,5 % above 777 900 kr., toptopskat 5 % above
2 592 700 kr., skatteloft 44,57 %, personfradrag 54 100 kr.) and the other 2026 amounts printed by Skatteministeriet
(theorem `skm2026_table_eq_formula`). These equal research/dk.json `pit` (SKM personskatteloven table 2026). So the 2026
PIT is the 1.x line with the tax year forced to 2026; nothing is copied. -/

namespace DkGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => ((DkGlobal.countryFor args).computeWith args c).toJson

/-- The line as of tax year 2026. A company line without a household has no PIT line (`Canon.raw` = `null`): it is
passed on unchanged (fix reviewer 2026-11-22, y2026/build/at26fix: `setObjVal!` panicked on it; the panic's value was
that same `null`, so no output changes). -/
def at2026 (j : Json) : Json :=
  match j with
  | .obj _ => j.setObjVal! TaxKernel.K.«year».name (toJson (2026 : Int))
  | _ => j
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard at2026 Json.null == Json.null
#guard (at2026 (Json.mkObj [("id", "a")])).getObjValD TaxKernel.K.«year».name == toJson (2026 : Int)

/-- N1 (30 Nov 2026): personskatteloven § 8 c, stk. 1: for a person with limited tax liability under kildeskattelovens
§ 2, stk. 1, nr. 1 (pay for work in Denmark) "beregnes en skat svarende til kommunal indkomstskat af den skattepligtige
almindelige indkomst ... Skatten svares med den gennemsnitlige samlede kommunale udskrivningsprocent for det pågældende
kalenderår nedrundet til nærmeste hele procent": 2026 average 25,05 % (Danmarks Statistik, PSKAT, hele landet, kommunal
udskrivningsprocent 2026), so 25 % in place of the municipality's rate. § 10, stk. 5 keeps the personfradrag of a
full-year limited taxpayer and § 8 c, stk. 2 applies it to this tax as to kommuneskat. Applied when every adult of the
line has `resident` or `taxResident` false (the 1.x model takes one municipal rate per household); a `municipalRate7`
stated in the line is kept. -/
def nonResMun7_2026 : Int := 2500000

def adultNonResident (a : Json) : Bool :=
  a.getObjValD TaxKernel.K.«resident».name == Json.bool false || a.getObjValD TaxKernel.K.«taxResident».name == Json.bool false

def withNonResidentRate (j : Json) : Json :=
  let ads := match j.getObjValD TaxKernel.K.«adults».name with
    | .arr xs => xs.toList
    | _ => []
  if ads.isEmpty || !(ads.all adultNonResident) then j else
  match j.getObjVal? TaxKernel.K.«municipalRate7».name with
  | .ok _ => j
  | .error _ => j.setObjVal! TaxKernel.K.«municipalRate7».name (toJson nonResMun7_2026)

def isConventionMode26 (args : List String) (j : Json) : Bool :=
  args.contains "--oecd" || args.contains "--euromod" ||
    TaxKernel.K.«oecd».bool j || TaxKernel.K.«_dkGlobalOecd».bool j

/-- BEK nr 1621 af 12/12/2023 § 3, stk. 6–7 & bilag 1 (A-sats); ATP-loven (LBK nr 976 af 05/11/2026)
§ 15, stk. 6; borger.dk 2026 timelønssats (mænd 258,69 kr. / kvinder 233,62 kr.): when working hours
are not known and `atpOwn` is not explicitly given, derive employee and employer ATP from implied
monthly hours (annual wages / 12 / timelønssats) using the 39 / 78 / 117 hours/month tiers. -/
def withAtp2026 (args : List String) (j : Json) : Json :=
  if isConventionMode26 args j || TaxKernel.K.«dkAtpMonthlyHoursKnown».bool j || TaxKernel.K.«_dkAtpHoursKnownRoot».bool j then j else
  match j.getObjValD TaxKernel.K.«adults».name with
  | .arr xs =>
    let xs' := xs.map fun a =>
      if (a.getObjVal? TaxKernel.K.«atpOwn».name).isOk || TaxKernel.K.«dkAtpMonthlyHoursKnown».bool a then a else
      let w := TaxKernel.K.«wages».int a
      if w <= 0 then a else
      let (own, emp) := DkGlobal.Social.atpUnknownHours2026 w (DkGlobal.Social.adultSexJson a)
      let a1 := a.setObjVal! TaxKernel.K.«atpOwn».name (toJson own)
      if (a1.getObjVal? TaxKernel.K.«atpEmployer».name).isOk then a1 else a1.setObjVal! TaxKernel.K.«atpEmployer».name (toJson emp)
    j.setObjVal! TaxKernel.K.«adults».name (Json.arr xs')
  | _ => j

/-- The 2026 model's PIT: tax year 2026 whatever the line says (and the § 8 c rate for a non-resident line). -/
def pitLine26 (args : List String) (j : Json) : Json := origLine args (withAtp2026 args (withNonResidentRate (at2026 j)))

def hh (w : Nat) : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", w)]])]

def det (j : Json) (k : String) : String := ((j.getObjValD TaxKernel.K.«detail».name).getObjValD k).compress

/-! Guards (PATTERN.md section 7): an employee aged 40 in Koebenhavn by annual wages, 2026 against 2025. -/
-- totals (income tax + municipal/church + AM-bidrag), 2026 and 2025
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [300000, 700000, 900000, 3000000].map (fun w => jsonIncomeTax (pitLine26 [] (hh w))) == [92477, 248847, 347459, 1497498]
#guard [300000, 700000, 900000, 3000000].map (fun w => jsonIncomeTax (origLine [] (hh w))) == [93686, 256704, 365643, 1509496]
-- 900 000: personal income 900 000 - 1 188 ATP - 71 904 AM = 826 908; mellemskat (826 908 - 641 200) x 7,5 % + topskat
-- (826 908 - 777 900) x 7,5 % = 13 928,10 + 3 675,60 -> 17 604
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard det (pitLine26 [] (hh 900000)) "topskat" == "17604"
-- year boundary: personal income 624 508 is above the 2025 topskat threshold 611 800 (15 %: 1 906) and below the
-- 2026 mellemskat threshold 641 200
#guard det (pitLine26 [] (hh 680000)) "topskat" == "0" && det (origLine [] (hh 680000)) "topskat" == "1906"
-- toptopskat 5 % above 2 592 700: personal income 2 758 908 -> 158 828,10 + 148 575,60 + 8 310,40 -> 315 714
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard det (pitLine26 [] (hh 3000000)) "topskat" == "315714" && det (origLine [] (hh 3000000)) "topskat" == "322066"
-- personfradrag 51 600 -> 54 100 at the bundskat 12,01 %: 6 197 -> 6 497
#guard det (pitLine26 [] (hh 300000)) "basicCredit" == "6497" && det (origLine [] (hh 300000)) "basicCredit" == "6197"
-- AM-bidrag 8 % unchanged: equal in both years at full-time wages (>= 363 201 kr.)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard det (pitLine26 [] (hh 400000)) "amBidrag" == det (origLine [] (hh 400000)) "amBidrag"
-- BEK nr 1621/2023 § 3, stk. 6-7 & bilag 1 (2026 timelønssats 258,69 / 233,62 kr.)
#guard det (pitLine26 [] (hh 1)) "atpEmployee" == "0" && jsonIncomeTax (pitLine26 [] (hh 1)) == 0
#guard det (pitLine26 [] (hh 121066)) "atpEmployee" == "0" && det (pitLine26 [] (hh 121067)) "atpEmployee" == "396"
#guard det (pitLine26 [] (hh 363200)) "atpEmployee" == "792" && det (pitLine26 [] (hh 363201)) "atpEmployee" == "1188"
#guard det (pitLine26 [] (Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", (109335 : Nat)), ("sex", "female")]])])) "atpEmployee" == "396"

end DkGlobal.Y2026
