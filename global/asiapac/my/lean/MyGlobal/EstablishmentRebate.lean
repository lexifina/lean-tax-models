import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead
import MyGlobal.ChargeIds
/-!
ITA1967 s6D(1)-(5), official reprint asat2023-11-01 SHA256
86d70d18ffcc708f7d91b65485fa762d47d55b9e1639babcf8b1e1fd2f5dad46;
official AGC updated text asat2026-01-01 SHA256
a5686ae61b81ce55ef36054149b98ccd1b04f73b937f5e44db8926484795416a,
https://lom.agc.gov.my/ilims/upload/portal/akta/outputaktap/3345910_BI/Act%2053%20%28Online%202026%29.pdf.
The2026 publication is an official updated text, expressly not an authentic reprint.
PU(A)504/2021, published2021-12-31, effect fromYA2021, official AGC PDF SHA256
6b4203d6d1f3bdb0152b99bcea950597c786e67b93eb3e34253ffd010f1c8572;
exact published download URL retained in XK1/sources/manifest.jsonl.
s6D: "three consecutive years"; "twenty thousand ringgit for each year";
"operating or capital expenditure"; "two million and five hundred thousand
ringgit and less"; "not exceeding fifty million ringgit";
"on or after 1 July 2020 but not later than 31 December 2022".
s6D(2): excess "shall not be paid ... or ... available as credit".
s6D(5): failure removes the rebate in that and "subsequent years".
Order2(1): "hendaklah mematuhi syarat-syarat yang berikut". Its(a) related
capital condition uses "melebihi dua juta lima ratus ribu ringgit"; related
entities are defined byOrder3's direct/indirect ownership/common ownership.
(b) "premis yang berlainan"; (c) "tidak boleh menggunakan loji, peralatan
dan fasiliti" of, or transferred by, a related entity; (d) "kecuali bagi Ketua
Pegawai Eksekutif dan pengarahnya"; (e) alternative business-activity branches;
(f) specified merger/acquisition of qualifying entities; (g) LLP conversion
underLLPAct29/30. Explicit flags below record failure of these complete legal
conditions and override the full certificate; raw ownership/asset/employment
facts are not automatically classified. In particular(e)'s OR is preserved
in the complete condition-failure fact, rather than rejecting one branch alone.
establishmentRebateConditionsMet still attests all statutory-order conditions
and continuous compliance; the SME rate certificate alone never establishes it.
Order2(2) limits a first2020basis period ending in2020 toYA2021/2022;
firstYA2020 with the general three-year window and year>=2021 gives that result.
Both2025/2026keys use their own assessment year. First-assessment-year is an
explicit s21A(4) fact; first accounts may end in the following or second-following
calendar year. Special s21A(5) directions outside that window are not calculated.
-/
namespace MyGlobal.EstablishmentRebate
open TaxKernel TaxKernel.Global Lean
def commencement (j : Json) : Int :=
  let xs := (TaxKernel.K.«operationCommencementDate».str j).splitOn "-"
  let y := ((xs[0]?).getD "").toNat?.getD 0
  let m := ((xs[1]?).getD "").toNat?.getD 0
  let d := ((xs[2]?).getD "").toNat?.getD 0
  let days := if m == 2 then (if y % 4 == 0 && (y % 100 != 0 || y % 400 == 0) then 29 else 28)
    else if [4,6,9,11].contains m then 30 else 31
  if xs.length != 3 || y < 2020 || y > 2022 || m < 1 || m > 12 || d < 1 || d > days then 0
  else Int.ofNat (y * 10000 + m * 100 + d)
def amount (g : CanonGlobal) : Int :=
  let j := g.raw.getObjValD TaxKernel.K.«company».name
  let start := commencement j
  let first := TaxKernel.K.«operationFirstAssessmentYear».int j
  let year := TaxKernel.K.«year».int g.raw
  let failure := TaxKernel.K.«establishmentRebatePriorFailureYear».int j
  let cap := TaxKernel.K.«paidUpCapital».int j (-1)
  let gross := TaxKernel.K.«grossBusinessIncome».int j g.company.turnover
  if g.entity != .company || !TaxKernel.K.«establishmentRebateConditionsMet».bool j
    || TaxKernel.K.«establishmentRebateRelatedCapitalConditionFails».bool j
    || TaxKernel.K.«establishmentRebateSharedPremises».bool j
    || TaxKernel.K.«establishmentRebateUsesRelatedEquipment».bool j
    || TaxKernel.K.«establishmentRebateSharedOtherEmployees».bool j
    || TaxKernel.K.«establishmentRebateBusinessActivityConditionFails».bool j
    || TaxKernel.K.«establishmentRebateFromQualifyingMerger».bool j
    || TaxKernel.K.«establishmentRebateFromLLPConversion».bool j
    || !TaxKernel.K.«resident».bool j || TaxKernel.K.«incorporatedIn».str j != "MY"
    || j.getObjValD TaxKernel.K.«taxResident».name == Json.bool false
    || cap < 0 || cap > 2500000 || gross < 0 || gross > 50000000
    || start < 20200701 || start > 20221231
    || first < start / 10000 || first > start / 10000 + 2
    || year < 2021 || year < first || year >= first + 3
    || (failure > 0 && failure <= year) then 0
  else min 20000 (pos (TaxKernel.K.«establishmentRebateExpenditure».int j))
def apply (g : CanonGlobal) (c : Charge) : Charge :=
  if !([MyGlobal.ChargeIds.IncomeTaxOnCompanies, MyGlobal.ChargeIds.IncomeTaxOnCompaniesSme].any c.isId) then c else
  let r := min (pos c.due) (amount g)
  if r == 0 then c else
  { c with due := c.due - r, credit := c.credit + r,
               statute := c.statute ++ "; ITA1967 s6D(1)-(5) establishment rebate (qualifying expenditure; cap RM20000; three assessment years; certified continuous statutory conditions)" }
def wrapF (f : Family) : Family := { f with run := fun a g prev => (f.run a g prev).map (apply g) }
def wrap (m : GlobalModel) : GlobalModel := { m with families := m.families.map wrapF }
def dated (d : DatedModel) : DatedModel := { d with base := wrap d.base, years := d.years.map wrap }
end MyGlobal.EstablishmentRebate
