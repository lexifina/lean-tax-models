import IsGlobal.Pit
import TaxKernel.Global2
import TaxKernel.WellFormed

/-!
# IS 2025: Virðisaukaskattur (5111); excises not modelled in this pass

Source: Lög nr. 50/1988 um virðisaukaskatt, althingi.is (official) as captured by the Internet Archive on 2025-09-04 (`is/law/vsk_wb.html`); sha256 in `law/SHA256SUMS`.
* 14. gr.: "Virðisaukaskattur skal vera [24%]"; 11% applies to listed supplies including passenger transport,
  accommodation, publications, food and "sala á áfengi" (sale of alcohol), and heating utilities.
* 4. gr. 3. tölul.: "Þeir sem selja skattskylda vöru eða þjónustu fyrir [2.000.000 kr.]"
-/

namespace IsGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { name := "Virðisaukaskattur", standard := 2400, reduced := 1100, threshold := 2000000,
    classOf := fun gd => match gd with
      | .food | .nonAlcoholic | .beer | .wine | .spirits | .transport | .hotels | .books | .newspapers | .electricity | .heatingOil => .reduced
      | .health | .education | .financial | .insurance | .rent => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "Lög nr. 50/1988 um virðisaukaskatt 14. gr. (24 %, 11 %); 2. gr. 3. mgr. (undanþegið); 4. gr. 3. tölul. (2.000.000 kr.)"

/-- Regulation505/1998 arts1-4,8,11-12: threshold, classification and
certified exemptions: https://island.is/reglugerdir/nr/0505-1998 .
2025 rates from Skatturinn notice19Dec2024, sections1-2:
https://www.skatturinn.is/fagadilar/tollamal/hugbunadarhus/tilkynningar-til-hugbunadarhusa/breytingar-a-tollskra-adflutningsgjoldum-og-fleira-sem-taka-gildi-1.-januar-2025
The regulation's old nominal rates are superseded by that dated table.
Named exemption subtypes certify all legal conditions, including documents.
The certifiedDiplomaticExemption alias has the same Article 8(4) treaty-status
and endorsed MFA-authorization contract; it is not the separate retail refund. -/
def alcoholExempt25 (x : SpendX) : Bool :=
  ["isArticle8Export", "isArticle8DutyFree", "isArticle8DiplomaticCertified", "certifiedDiplomaticExemption",
   "isArticle8MedicinalLicensed", "isArticle12ProductionCertificate"].contains x.sub

def alcoholCharge25 (s : Spend) (x : SpendX) : List Charge :=
  if s.good != .beer && s.good != .wine && s.good != .spirits then [] else
  if s.quantity <= 0 then [] else
  let exempt := s.abvBp <= 225 || alcoholExempt25 x
  let fermented := x.sub == "unfortifiedGrape" || x.sub == "unfortified"
  let otherWine := x.sub == "fortified" || x.sub == "distilledWine"
  if s.good == .wine && !exempt && !fermented && !otherWine then [] else
  let reducedWine := s.good == .wine && fermented && s.abvBp <= 1500
  let rate := if s.good == .beer then 15085
    else if reducedWine then 13740 else 18595
  let strength := if s.good == .beer || reducedWine
    then max 0 (s.abvBp - 225) else s.abvBp
  let numerator := s.quantity * strength * rate
  -- The new residual-wine route requires an exact whole-ISK result.
  if s.good == .wine && otherWine && !exempt && numerator % 10000000 != 0 then [] else
  let due := if exempt then 0 else divR .down numerator 10000000
  [charge .excise "Áfengisgjald" s.amount id (fun _ => due)
    (bearer := .consumer)
    (statute := "Regulation505/1998 arts1-4,8,11-12; Skatturinn19Dec2024: 2025 alcohol rates150.85/137.40/185.95ISK per cl")]

def alcoholCharges25 (g : CanonGlobal) : List Charge :=
  if g.year == 2025 then (consumptionX g).flatMap fun (s, x) => alcoholCharge25 s x else []

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5111 Virðisaukaskattur", covers := [.vat, .excise],
     run := fun args g prev =>
       (if g.consumption.isEmpty then [] else [vat.basketCharge g.consumption vatStatute])
       ++ (if g.entity == .company && !g.company.sales.isEmpty then [vat.businessCharge g.company vatStatute] else [])
       ++ alcoholCharges25 g }]

def absent : List Absent :=
  []

def notes : List String := ["IS 5111: althingi.is via Internet Archive 2025-09-04"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => s.good == .food || s.good == .nonAlcoholic) then ["food and non-alcoholic drinks at 11 % (14. gr. 2. mgr. item not quoted)"] else [])
  ++ (if g.year == 2025 && (consumptionX g).any (fun (s,x) =>
        s.good == .wine && s.quantity > 0 && s.abvBp > 225 && !alcoholExempt25 x &&
        !(["unfortifiedGrape", "unfortified", "fortified", "distilledWine"].contains x.sub))
      then ["Iceland alcohol excise 2025: wine classification is missing or unrecognized; the amount is uncomputed (Regulation 505/1998 article 3)."] else [])
  ++ (if g.year == 2025 && (consumptionX g).any (fun (s,x) =>
        s.good == .wine && s.quantity > 0 && s.abvBp > 225 && !alcoholExempt25 x &&
        (["fortified", "distilledWine"].contains x.sub) &&
        (s.quantity * s.abvBp * 18595) % 10000000 != 0)
      then ["Iceland alcohol excise 2025: the classified wine formula produces a fractional ISK amount; final currency settlement is not established, so the amount is uncomputed."] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 12400 } == 2400
#guard vat.embedded { good := .food, amount := 11100 } == 1100
#guard vat.net { turnover := 2000000, sales := [{ good := .other, net := 2000000 }] } == 0

end IsGlobal.Consumption
