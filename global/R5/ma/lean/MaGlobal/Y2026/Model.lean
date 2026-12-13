import MaGlobal.Model
import MaGlobal.Y2026.Pit
import MaGlobal.Y2026.Consumption
import MaGlobal.FamilyIds

/-!
# Morocco: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/ma.json` (DGI Note circulaire 737, LF 2026). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/ma_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | changed (B): family reduction 600 / 3,600; basic pensions exempt | `Y2026.Pit` |
| 1200 IS | changed (B): 20 % / 35 %; credit institutions and withholding C | `Y2026.corporate26` |
| 5111 TVA | art. 247-XXXXI 2026 typed electricity, transport and refined-sugar rates | `Y2026.consumption26` |
| 5121 TIC | changed (A; builder 6, reviewer M5 ma 8 correction): tableau G fifth-year row (550 DH/1000 + 56,5 %, minimum 953,0); tableau L as for 2025 (B) | `Y2026.consumption26` |
| 4400 registration | baseline retained (B); additional duty from July not computed (C) |
| other families | unknown |
-/

namespace MaGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((MaGlobal.model.families.filter fun f => ["5111 TVA, 5121 TIC"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Taxe intérieure", "TIC"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

/-- MA 8 (builder 6, errata reviewers M3, M5): tableau G fifth-year row in 2026, tableau L kept. -/
def ticEvidence26 : String :=
  "Dahir 1-77-340 tableau G (cigarettes): LF 76-21 (BO 7049 bis) fifth-year row from 1.1.2026, 550 DH/1000 + 56,5 %, minimum 953,0 (reviewer M5 correction, A); tableau L (sugared drinks) unchanged: LF 50-25 (2026) art. 5 amends only tableau C fuels, art. 56-1 and imported wood (official BO text, reviewer M3, B)"


/-- Article 133-III has separate deed-payment conditions from 1 July 2026; the purchase record lacks them. -/
def registrationPaymentCoverage26 (g : CanonGlobal) : List String :=
  if g.purchases.any (fun p => p.kind == .business || (p.kind.isRealEstate && p.price > 300000)) then
    ["4400 registration: possible 2026 article 133-III additional duty on deeds from 1 July is not computed; purchase deed date, payment modes/references and cash portion are unavailable"]
  else []

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "4400 droits d'enregistrement" =>
    .same "CGI 2025 art. 133-I baseline rates retained; official LF 50-25 art. 7-I / CGI art. 133-III “تخضع لواجب تسجيل إضافي بنسبة 2%” on payment-condition deeds from 2026-07-01 (art. 7 transitional item 15); additional duty not computed without purchase payment facts (B/C)"
  | "1100 IR revenus fonciers, dividendes, profits fonciers" =>
    .replace [MaGlobal.capitalAtDividendRate 1125 "CGI art. 247-XXXVII-C : 11,25% pour les montants distribués à compter du 1er janvier 2026" out26]
  | "4300 droits d'enregistrement (donations)" =>
    .same "CGI art. 133 gift duties not amended by LF 50-25; DGI note circulaire 737 (all LF 2026 measures; copy at a consultant site): its article index lists every CGI provision LF 50-25 touches (reviewer D2) (B)"
  | "4100 taxe d'habitation, taxe de services communaux" =>
    .same "Loi n° 47-06 arts. 23, 24, 27, 35, 36 as consolidated with loi n° 07-20; loi n° 14-25 (BO n° 7418, 2025) amends arts. 45, 82, 100, 116 and 167 only"
  | "5200 taxe spéciale annuelle sur les véhicules" =>
    .same "CGI arts. 259-262, DGI 2025 edition; LF 50-25 art. 7-I does not amend those articles for 2026"
  | "2200/3000 CNSS, AMO, TFP (employer)" =>
    .same "CNSS and AMO: Reviewer R13: PwC Morocco (Last reviewed 30.4.2026) CNSS table: family allocation 6.40 % employer; social allocation 8.98 % employer (= short term 1.05 + long term 7.93) and 4.48 % employee, ceiling MAD 6,000 a month; mandatory medical care (AMO) 4.11 % employer, 2.26 % employee: equal to the 2025 model. TFP: Reviewer R13: PwC Morocco (Last reviewed 30.4.2026) CNSS table: professional tax (taxe de formation professionnelle) 1.60 % employer, no ceiling (as modelled). (research ma 3, 4; builder B14)"
  | "1200 impôt sur les sociétés" => .replace MaGlobal.Y2026.corporateFamilies26
  | "5111 TVA, 5121 TIC" => .replace ([MaGlobal.Y2026.consumption26].map fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => if ["Taxe intérieure", "TIC"].any (fun t => ch.tax.startsWith t) then { ch with statute := ch.statute ++ "; 2026: " ++ ticEvidence26 } else { ch with statute := ch.statute ++ "; 2026: CGI art. 99-100 TVA 20 / 14 / 10 / 7 %: Note 737 III lists only exemptions and reverse charge, no rate change (B)" } })
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => (k26.computeWith args c).toJson) evidence,
    families := familyYear,
    absent := [],
    notes := ["Morocco 2026: kernel 2.10.0 dated model; family statuses in MaGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => MaGlobal.Y2026.consumptionUnsupported26 g ++ MaGlobal.Y2026.corporateUnsupported26 g ++ MaGlobal.vehiclesUnsupported g ++ MaGlobal.homeTaxUnsupported g ++ MaGlobal.Y2026.registrationPaymentCoverage26 g ++ MaGlobal.interestUnsupported g ++ MaGlobal.disposalUnsupported g }

def model : GlobalModel := MaGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (MaGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

/-- MA 8: 2 000 cigarettes bought for 6 000 DH: TIC 3 303 DH in 2026 (fifth-year row, `ticStatute26 5000 2000`), 3 362 DH in 2025 (`ticStatute 5000 2000`). -/
def ticCase : CanonGlobal := { id := "t", household := { id := "t" }, consumption := [{ good := .cigarettes, amount := 6000, quantity := 2000000 }] }
def ticDues (m : GlobalModel) : List Int :=
  ((m.families.filter ((·.id == some MaGlobal.FamilyIds.fam5111Tva5121Tic))).flatMap fun f => (f.run [] ticCase []).filter (·.tax.startsWith "Taxe intérieure")).map (·.due)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ticDues model == [3303]
#guard ticDues MaGlobal.model == [3362]
#guard (plan.unsupported [] ticCase).all (fun s => !(s.startsWith "Taxe intérieure"))

-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard MaGlobal.model.families.all fun f => (f.name == "5111 TVA, 5121 TIC") == (f.id == some MaGlobal.FamilyIds.fam5111Tva5121Tic)
#guard model.families.all fun f => (f.name == "5111 TVA, 5121 TIC") == (f.id == some MaGlobal.FamilyIds.fam5111Tva5121Tic)
end MaGlobal.Y2026

namespace MaGlobal
open TaxKernel TaxKernel.Global

/-- Morocco with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end MaGlobal
