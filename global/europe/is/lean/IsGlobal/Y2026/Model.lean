import IsGlobal.Model
import TaxKernel.Global2
import IsGlobal.Y2026.PitLine
import IsGlobal.Y2026.Other
import IsGlobal.Y2026.Wealth
import IsGlobal.Y2026.Alcohol
import TaxKernel.Keys

/-!
# IS: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: y2026/research/is.json and primary parliamentary consolidations (`is/law/158a_*.xml`).
-/

namespace IsGlobal.Y2026
open TaxKernel TaxKernel.Global

/-- Selected read 2026 alcohol charge with the unchanged VAT family. -/
def vatAndAlcohol26 : Family :=
  { IsGlobal.Consumption.families.headD { name := "5111 VAT", covers := [.vat, .excise], run := fun _ _ _ => [] } with
    run := fun a g p =>
      ((IsGlobal.Consumption.families.headD { name := "5111 VAT", covers := [], run := fun _ _ _ => [] }).run a g p).map
        (fun ch => { ch with statute := ch.statute ++ "; VSK24/11 unchanged2026, existingreadauthorityevidence retained" }) ++
      IsGlobal.Y2026.AlcoholRead.charges g }

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 Virðisaukaskattur" =>
    .replace [vatAndAlcohol26]
  | "1100 Fjármagnstekjuskattur af söluhagnaði" =>
    .same "lagasafn 158a (in force 2026) lög 90/2003 15.-18. gr. og 66. gr. 3. mgr.: 'skal vera [22%] af þeim tekjum' (A)"
  | "2200 Tryggingagjald" =>
    .replace IsGlobal.Social.families26
  | "5200 Bifreiðagjald (pass 13)" => .replace IsGlobal.Y2026.Other.families
  | "4300 Erfðafjárskattur" => .replace IsGlobal.Y2026.Wealth.families
  | "1200 Tekjuskattur lögaðila" =>
    .same "lög 90/2003 útgáfa 158a (1.10.2026) vs útgáfa 156b (1.9.2025), article diff (errata reviewer L5 is 3, A): 71. gr. 1. mgr. still 20 % for hlutafélög and einkahlutafélög; only names in the exempt list changed"
  | "1200 Tekjuskattur aðila með takmarkaða skattskyldu (afdráttur) (pass 9)" =>
    .same "lög 90/2003 útgáfa 158a (1.10.2026) vs útgáfa 156b (1.9.2025), article diff (errata reviewer L5 is 4, A): 70. gr. 3., 6., 7. and 8. tölul. unchanged; the 70. gr. 5. tölul. a rent share (25 %, L. 103/2025, 3. gr.) is outside the modelled payments"
  | "4400 Stimpilgjald (real estate)" =>
    .same "lög 138/2013 útgáfa 158a (1.10.2026, `is/law/158a_2013_138.xml`): 5. gr. 0,8 % einstaklingar (0,4 % fyrstu kaup á íbúðarhúsnæði), 1,6 % lögaðilar (A)"
  | "4100 Fasteignaskattur (Reykjavík)" =>
    .same "lög 4/1995 útgáfa 158a 3. gr. + Reykjavíkurborg 'Álagning fasteignagjalda 2026' (`is/law/reykjavik_fasteignagjold_2026.html`): A-skattflokkur 0,18 % af fasteignamati (A)"
  | "5121 Vörugjald og kolefnisgjald á eldsneyti (reviewer F1)" => .replace [IsGlobal.F1Excise2.family26]
  | "5200 Kílómetragjald (reviewer K3)" => .replace [IsGlobal.K3Km6.family26]
  | _ => .unknown

/-- 68. gr. A: barnabætur are reduced by the carers' income including their capital income (fjármagnstekjur,
66. gr.); a gain taxed under 15. or 66. gr. that the line gives as a disposal record enters that income as the same
gain given as `capitalGains` does. -/
def bbRoute (g : CanonGlobal) (c : HouseholdLine) : HouseholdLine :=
  let gain := pos (isum ((g.disposals.filter (fun d => IsGlobal.Capital.p6cgSecSel d || IsGlobal.Capital.p6cgReSel d)).map (·.gain)))
  match c.raw with
  | .obj _ => if gain == 0 then c else { c with raw := c.raw.setObjVal! TaxKernel.K.«bbDisposalGains».name (Lean.toJson gain) }
  | _ => c

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "Stjórnarráðið 'Skattabreytingar á árinu 2026' (23.12.2025, A): thresholds 5.977.470 / 16.781.397, persónuafsláttur 869.898, rates and average útsvar 14,94 % unchanged; lagasafn 158a lög 90/2003 (A): rent exemption 25 % (66. gr. 3. mgr., L. 103/2025, 2. gr.), spouses' band transfer (66. gr. 1. mgr. 4. tölul.) and 67. gr. A 2. mgr. credit against capital income tax removed (L. 99/2025, 30.-31. gr.); Reykjavík útsvar, levies and barnabætur of the 2027 assessment kept (C)",
    families := familyYear,
    absent := [{ oecd := .wealth, why := "no net wealth tax in force in Iceland (auðlegðarskattur expired after 2014)" }],
    notes := ["IS 2026: kernel 2.10.0 dated model; family statuses in IsGlobal/Y2026/Model.lean; primary laws in is/law/158a_*.xml"],
    keepUnsupported := false,
    unsupported := fun args g =>
      (if g.consumption.any (fun z => z.good == .beer || z.good == .wine || z.good == .spirits) then ["IS alcohol2026 amounts/Jan1start readSkatturinn411; actualIsland.is Regulation505arts1-4/8/11-12/15 read414: domesticrelease/importclearance, fermented<=15%wine/otheralcohol, certifiedexemptions andVATinclusion. Missingwineclass uncomputed; representativeHSclass/moneyfloor/lateramendmentsqualified"] else [])
      ++ IsGlobal.Social.unsupported args g
      ++ IsGlobal.Property.unsupported args g
      ++ IsGlobal.Capital.unsupported args g
      ++ IsGlobal.K3Km6.notes26 g
      ++ IsGlobal.F1Excise2.notes26 g
      ++ ((IsGlobal.Other.unsupported args g).filter fun t => t.startsWith "5200 bifreiðagjald")
      ++ IsGlobal.Y2026.Other.notes26 g }

def model : GlobalModel :=
  let m := IsGlobal.model.forYear plan
  { m with route := fun g => bbRoute g (m.route g) }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard IsGlobal.model.families.all (fun f => !plan.isUnknown f)
#guard model.year == 2026

end IsGlobal.Y2026

namespace IsGlobal
open TaxKernel TaxKernel.Global

/-- IS with its tax years: 2025 (the released model) and 2026. -/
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

end IsGlobal
