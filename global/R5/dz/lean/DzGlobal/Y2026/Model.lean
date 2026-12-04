import DzGlobal.Model
import DzGlobal.Y2026.Vehicles
import DzGlobal.Y2026.Req80WhtSurcharge

/-!
# Algeria: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| PIT (1.x) | unchanged |
| 5111 TVA, 1200 IBS, 4400 mutations | unchanged (LF 2026 read) |
| 4200 wealth | kept; gift and inheritance C |
| 1100 gains, 4100, 5200 | unknown |
-/

namespace DzGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 الرسم على القيمة المضافة" =>
    .same "LF 2026 art. 53 rewrites the CTCA art. 23 list (9 %); rates 19 % / 9 % unchanged; item scope not compared with the model's reduced list (B)"
  | "1200 الضريبة على أرباح الشركات" =>
    .same "CIDTA arts. 150-1 (IBS 19 / 23 / 26 %), 150-2 & 154 (5 % libératoire on domestic intercorporate dividends) and 172-173 (fixed-asset share-gain 70 % / 35 % inclusion) not amended by LF 2026 (Loi 25-17, JO 88 of 31.12.2025: arts 140, 153 ter, 156 bis, 161, 169, 192 only); no LFC 2026 found"
  | "4400 droits d'enregistrement (mutations immobilières)" =>
    .same "code de l'enregistrement art. 252 (5 %) kept by LF 2026 art. 40, which adds 2.5 % on promises of sale and their deeds (not modelled) (B)"
  | "4200-4300 الضريبة على الثروة، رسوم الهبة والتركة" =>
    .same "impôt sur la fortune: LF 2026 art. 23 changes only filing and payment (art. 281 undecies), rates kept; droits de donation et de succession: CENR arts. 37, 231, 236 not touched by LF 2026 (Loi 25-17, JO 88 of 31.12.2025, amends CENR 120-128, 213, 213 ter, 225, 252, 258, 266 only); no LFC 2026 found"
  | "4100 الرسم العقاري على الملكيات المبنية (taxe foncière)" =>
    .same "CIDTA arts. 248, 254, 256, 257, 261 (taxe foncière on built property) not touched by LF 2026 (Loi 25-17 du 14.12.2025, JO 88 of 31.12.2025: in this chapter it amends only art. 261-m, notaries' extracts); no LFC 2026 found"
  | "5200 قسيمة السيارات" => .replace [DzGlobal.Y2026.Vehicles.vehicles26]
  | "2200 CNAS employer contribution" =>
    .same "décret exécutif 94-187 art. 2 as last rewritten by décret exécutif 15-236 (JO n° 49 du 16.9.2015): employer 25 % + 0,5 % fonds des œuvres sociales; a decree, not touched by the LF 2026 (Loi 25-17); no amending decree for 2026 known, JORADP 2026 not searched (f33)"
  | "1100 الضريبة على الدخل الإجمالي: فوائض القيمة" =>
    .same "LF 2026 (Loi 25-17 du 14.12.2025, JO 88 of 31.12.2025) art. 11 restates CIDTA art. 104-5 (15 % final on property and share gains, 50 % less for the sole main home) and art. 104-II-4-b (10 % creditable withholding on interest; 1 % final <= 50,000 DA on household savings) sans changement, and reduces art. 104-II-4-a resident dividends from 15 % to 10 % libératoire (applied on the 2026 key in DzGlobal.MF); LF 2026 art. 9 adds a 40 % deemed cost in art. 78 only when acquisition price cannot be determined (A)"
  | "6000 taxe de publicité foncière (art. 353-2)" =>
    .same "code de l'enregistrement arts. 353-1, 353-2 1) (1 % of the declared value) not among the CENR articles amended by LF 2026 (Loi 25-17: 120-128, 213, 213 ter, 225, 252, 258, 266) (B)"
  | _ => .unknown

/-- Read2026 LF54/56 expressly retain beer, unleaded and diesel tariffs; other declared classes carry. -/
def exciseCharges26 (g : CanonGlobal) : List Charge :=
  (consumptionX g).filterMap fun (s, x) =>
    if s.quantity <= 0 then none else
    let rate : Option Int :=
      if s.good == .beer && s.abvBp > 0 && s.abvBp <= 10000 then
        some (if s.abvBp <= 500 then 4368 else 5560)
      else if s.good == .petrol && (["", "standard", "regular", "unleaded", "premium", "exportFuel"].contains x.sub) then
        some (if x.sub == "exportFuel" then 0 else if x.sub == "premium" then 1600 else 1700)
      else if s.good == .diesel && (["", "standard", "exportFuel"].contains x.sub) then
        some (if x.sub == "exportFuel" then 0 else 900)
      else none
    let readScope := s.good == .beer ||
      (s.good == .petrol && (["", "standard", "unleaded"].contains x.sub)) ||
      (s.good == .diesel && (["", "standard"].contains x.sub))
    rate.map fun n =>
      charge .excise (if s.good == .beer then "Taxe interieure de consommation" else "Taxe sur les produits petroliers")
        s.quantity id (fun q => divR .down (q * n) 100000)
        (event := "release for consumption") (bearer := .consumer)
        (statute := if readScope then
          "LF2026 Loi25-17 art54 CTCA25 beer andart56 CTCA28bis unleaded/diesel rates expresslyunchanged, officialJORADP88pp42-43 read2026-11-26. BaseDGI2025CTCAimagespp17/21 read:beer<=5%4368/above5%5560,unleaded1700,diesel900DZD/hl. Defaultpetrol representsunleaded. Other2026amendments/reliefs unverified."
          else "2025CTCAquantityrate anddeclaredpremium/regular/exportfacts carried forward, 2026 unverified; theseadditionalclasses/reliefs notrestatedinreadLF2026art54/56.")

def retainedExcise26 : Family :=
  { name := "5121 beer and fuel duties 2026", covers := [.excise],
    run := fun _ g _ => exciseCharges26 g }

def retainedExciseNotes26 (g : CanonGlobal) : List String :=
  if g.consumption.any (fun s => s.good == .beer || s.good == .petrol || s.good == .diesel) then
    ["2026beer/unleaded/diesel tariffs read inLF2026art54/56, withDGI2025imagebase; defaultpetrol representsunleaded. Premium/regular/exportfacts carried forward, 2026 unverified; unknownclasses,reliefs andlater2026amendments unread."] else []

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "LF 2026 (Loi 25-17, JO 88 of 31.12.2025) leaves CIDTA art. 73 untouched and art. 11 restates art. 104 I (barème) and II-1 to 3 sans changement (A); employee CNAS 9 % carried from décret exécutif 15-236 art. 1 (post-2015 decrees not searched)",
    families := familyYear,
    extra := [retainedExcise26, DzGlobal.Y2026.Req80WhtSurcharge.whtSurcharge26],
    absent := [],
    notes := ["Algeria 2026: kernel 2.10.0 dated model; family statuses in DzGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun _ g => retainedExciseNotes26 g ++ DzGlobal.Y2026.Vehicles.unsupported26 g ++ DzGlobal.Y2026.Req80WhtSurcharge.whtUnsupported26 g ++ DzGlobal.capitalUnsupported g ++ DzGlobal.socialUnsupported g }

def model : GlobalModel := DzGlobal.model.forYear plan

#guard (DzGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end DzGlobal.Y2026

namespace DzGlobal
open TaxKernel TaxKernel.Global

/-- Algeria with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end DzGlobal
