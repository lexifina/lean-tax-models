import BoGlobal.Pit
import TaxKernel.Global2

/- National Bolivia, 2025 and 2026: ordinary general-regime professional IT.
Ley843art72: "El ejercicio en el territorio nacional ... profesión";
art73: "las personas naturales"; art74: "ingresos brutos devengados"
or, without commercial books, "total de los ingresos percibidos";
art75: "tres por ciento (3%)"; art76(a) excludes dependent work.
DS21532art4 excludes qualified third-party reimbursements; art7/monthly
filing and Ley843art77 govern eligible previously paid IUE credits.
Official SIN September2023 (held9August2024), pp241/243-244:
https://sac.impuestos.gob.bo/formularios/pdf/1.-LEY%20N%C2%B0%20843-09-23.pdf
SHA256 b206b8a2ef43bb0fa2aee27c8f0406fb4f9ccc7a301ec656fa8241fe8a3ae660.
Official SIN31October2026, pp234/236-237 and arts77/DS21532:
https://www.impuestos.gob.bo/wp-content/uploads/2026/11/1.-LEY-N%C2%B0-843-10-26.pdf
SHA256 0214cc99697f77fa8b51d4531e3c6bc36dc061518da16ff745adedbf1e813c92.
Same 3% charging text in both years; no indexed figure.
The standard BO selfEmployment profile already represents ordinary domestic
professional receipts. Its annual amount is treated as fully earned/received
gross fees, with equal-month timing and no reimbursement/exemption/IUE claim.
boITProfessionalReceipts optionally supplies the qualified annual gross base.
boITProfessionalRegime selects general (default); other regimes are uncomputed.
boITProfessionalForeign and boITProfessionalExempt certify source/exemption.
A supplied boITEligibleIUECredit greater than zero requires monthly allocation
and expiry facts: that case is uncomputed, not charged as if there were no credit.
Actual filing dates, monthly form rounding and credit expiry are not computed.
-/
namespace BoGlobal.ProfessionalIT
open TaxKernel TaxKernel.Global Lean

def name : String := "5112 Impuesto a las Transacciones on professional receipts"

def amount? (g : CanonGlobal) : Option Int :=
  if g.entity != .household then none else
  let c := g.household
  if (c.str? "boITProfessionalRegime").getD "general" != "general" ||
      (c.bool? "boITProfessionalForeign").getD false ||
      (c.bool? "boITProfessionalExempt").getD false ||
      (c.int? "boITEligibleIUECredit").getD 0 != 0 then none else
  let gross := (c.int? "boITProfessionalReceipts").getD
    (sumInts (c.adults.map fun a => pos a.selfEmployment))
  if gross < 0 then none else some gross

def family : Family :=
  { name := name, covers := [.salesTax],
    run := fun _ g _ =>
      match amount? g with
      | some gross =>
        if gross > 0 then
          [charge .salesTax "Impuesto a las Transacciones on professional receipts"
            gross id (fun b => divR .halfUp (b * 3) 100)
            (event := "ordinary domestic professional receipts")
            (statute := "Ley843arts72-77/DS21532arts4,7; 2025/2026; three percent gross general-regime professional receipts, no reimbursement/exemption/IUE-credit claim; SIN2023/31Oct2026 official copies")]
        else []
      | none => [] }

def notes (g : CanonGlobal) : List String :=
  if g.entity != .household ||
      !(g.household.adults.any fun a => a.selfEmployment != 0) then [] else
  match amount? g with
  | some _ =>
    ["IT: BO professional profile uses fully earned/received gross fees; boITProfessionalReceipts supplies a qualified gross base; general regime/no exemption or IUE claim; monthly filing and form rounding not computed"]
  | none =>
    ["IT: professional receipts not computed: non-general regime, foreign/exempt classification, negative gross base or IUE-credit allocation/expiry facts require separate treatment"]

def o2dGl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default

-- provenance: statute (Ley 843 text SIN al 31.10.2026, law/bo_ley843_to_sin_al2026-10-31_20261127.txt line 21238: "ARTÍCULO 75.- Se establece una alícuota general del tres por ciento (3%)."; receipts 123457*3/100 = 3703.71 -> 3704 (half up); 123450*3/100 = 3703.5 -> 3704)
#guard (family.run [] (o2dGl "{\"id\":\"o2d\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"o2d\",\"adults\":[{\"age\":40,\"selfEmployment\":123457}]}}") []).map (·.due) == [3704]
#guard (family.run [] (o2dGl "{\"id\":\"o2d\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"o2d\",\"adults\":[{\"age\":40,\"selfEmployment\":123450}]}}") []).map (·.due) == [3704]
end BoGlobal.ProfessionalIT
