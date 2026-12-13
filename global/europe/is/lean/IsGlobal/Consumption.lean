import IsGlobal.Sub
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
  [IsGlobal.IsSub.«isArticle8Export», IsGlobal.IsSub.«isArticle8DutyFree», IsGlobal.IsSub.«isArticle8DiplomaticCertified», IsGlobal.IsSub.«certifiedDiplomaticExemption», IsGlobal.IsSub.«isArticle8MedicinalLicensed», IsGlobal.IsSub.«isArticle12ProductionCertificate»].contains (IsGlobal.IsSub.ofText x.sub)

def alcoholCharge25 (s : Spend) (x : SpendX) : List Charge :=
  if s.good != .beer && s.good != .wine && s.good != .spirits then [] else
  if s.quantity <= 0 then [] else
  let exempt := s.abvBp <= 225 || alcoholExempt25 x
  let fermented := IsGlobal.IsSub.ofText x.sub == IsGlobal.IsSub.«unfortifiedGrape» || IsGlobal.IsSub.ofText x.sub == IsGlobal.IsSub.«unfortified»
  let otherWine := IsGlobal.IsSub.ofText x.sub == IsGlobal.IsSub.«fortified» || IsGlobal.IsSub.ofText x.sub == IsGlobal.IsSub.«distilledWine»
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
        !([IsGlobal.IsSub.«unfortifiedGrape», IsGlobal.IsSub.«unfortified», IsGlobal.IsSub.«fortified», IsGlobal.IsSub.«distilledWine»].contains (IsGlobal.IsSub.ofText x.sub)))
      then ["Iceland alcohol excise 2025: wine classification is missing or unrecognized; the amount is uncomputed (Regulation 505/1998 article 3)."] else [])
  ++ (if g.year == 2025 && (consumptionX g).any (fun (s,x) =>
        s.good == .wine && s.quantity > 0 && s.abvBp > 225 && !alcoholExempt25 x &&
        ([IsGlobal.IsSub.«fortified», IsGlobal.IsSub.«distilledWine»].contains (IsGlobal.IsSub.ofText x.sub)) &&
        (s.quantity * s.abvBp * 18595) % 10000000 != 0)
      then ["Iceland alcohol excise 2025: the classified wine formula produces a fractional ISK amount; final currency settlement is not established, so the amount is uncomputed."] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 12400 } == 2400
#guard vat.embedded { good := .food, amount := 11100 } == 1100
#guard vat.net { turnover := 2000000, sales := [{ good := .other, net := 2000000 }] } == 0

end IsGlobal.Consumption

-- B3 statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/vsk_wb.txt: "3. mgr. 16. gr. 1) L. 111/1992, 49. gr. 2) L. 124/2014, 1. gr. 3) L. 119/1989, 7. gr. VI. kafli. Skatthlutfall. 14. gr. [Virðisaukaskattur skal vera [24%] 1) og rennur hann í ríkissjóð.] 2)", quoted): standard rate 24 % on a round base; a supply not listed for another rate (`.other`) of net 1,000,000 bears 240,000, and a tax-inclusive price of 1,240,000 holds 240,000
#guard IsGlobal.Consumption.vat.outputTax [{ good := .other, net := 1000000 }] == 240000
#guard IsGlobal.Consumption.vat.embedded { good := .other, amount := 1240000 } == 240000
-- B3 statute tests: end
