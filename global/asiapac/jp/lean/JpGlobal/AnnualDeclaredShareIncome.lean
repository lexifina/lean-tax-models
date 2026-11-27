import JpGlobal.AnnualShareBalance

/-!
Japan: verified positive annual ordinary share income routed into declared PIT.
租税特別措置法37-10(1),(6),37-11(1),(6) and Order25-8/25-9(1):
「他の所得と区分し、その年中」, 「金額の合計額とする」. The declared
annual income enters 合計所得金額 and annual deductions. 地方税法附則
35-2(1),(4),(5),(8),35-2-2 and Order附則18/18-2 apply the preceding
calendar-year basket separately. National annual rounding: 国税通則法118(1)
「千円未満」 and 復興財源確保法24(2) 「確定金額の合計額」/「百円未満」.
民法4: 「年齢十八歳をもって、成年とする」. Both2025 and2026 income years
use their actual existing PIT modules, including the enacted2026 deduction.
Official source URLs, version dates, SHA256 and all conditions are recorded in
cover/SG1/JP_positive_share_integration_20261127_2300/SOURCE_CONDITIONS.md
and the linked preceding source packets. This layer changes no statutory rate.
Only one full-year resident adult, ordinary wages, one complete declared share
class and verified Tokyo/Shinjuku facts are supported. Other personal relief,
credits, special bases/accounts, prior losses, dividend offsets, departure and
collection are excluded. Existing local ordinary deductions, fixed levies,
social, benefits and minimum-tax status must also remain unchanged. All unknown
or conflicting inputs preserve the original model. Only --global is supported.
-/
namespace JpGlobal.AnnualDeclaredShareIncome
open Lean TaxKernel TaxKernel.Global
open JpGlobal.AnnualShareBalance

def knownKeys (j : Json) (allowed : List String) : Bool :=
  match j.getObj? with
  | .ok obj => obj.toList.all fun (key, _) => allowed.contains key
  | _ => false

def required : List String :=
  AnnualShareBalance.required ++
  ["completeOrdinaryPersonalIncomeAndDeductionsVerified",
   "noPersonalStatusReliefVerified", "noForeignTaxOrCreditVerified",
   "noMinimumTaxOrOtherSpecialTaxVerified", "tokyoShinjukuLocalFactsVerified"]

def profile (g : CanonGlobal) : Option Int := do
  let e := g.raw.getObjValD "jpAnnualDeclaredShareIncome"
  let h := g.raw.getObjValD "household"
  let adults := arrField h "adults"
  let adult := adults.getD 0 Json.null
  let year ← integer g.raw "year"
  let age ← integer adult "age"
  let wages ← integer adult "wages"
  let kind := strField e "instrumentClass"
  let assetKind := if kind == "listedShares" then AssetKind.listedShares else AssetKind.unlistedShares
  let endDate := s!"{year}-12-31"
  let rawDisposals := (arrField g.raw "disposals").toList
  let balance := (g.disposals.map Disposal.gain).foldl (· + ·) 0
  if g.entity != .household || (year != 2025 && year != 2026) || (g.year : Int) != year ||
      !knownKeys g.raw ["id", "country", "year", "kind", "entity", "schema", "date",
        "household", "disposals", "jpAnnualDeclaredShareIncome"] ||
      !knownKeys h ["id", "country", "year", "date", "adults", "jpGains", "married", "children",
        "capitalGains", "dividends", "interest", "rentalIncome", "charitable",
        "pensionContributions", "jpHealthPrefecture"] ||
      !knownKeys adult ["age", "wages", "resident", "year", "date", "selfEmployment", "pension"] ||
      !knownKeys e (["scope", "taxYear", "localAssessmentYear", "person", "instrumentClass",
        "periodStart", "periodEnd", "annualFiscalBalance", "disposalCount",
        "prefecture", "municipality"] ++ required) ||
      strField e "scope" != "ordinaryAnnualDeclaredCapital" ||
      integer e "taxYear" != some year || integer e "localAssessmentYear" != some (year + 1) ||
      integer e "person" != some 0 || !["listedShares", "unlistedShares"].contains kind ||
      strField e "periodStart" != s!"{year}-01-01" || strField e "periodEnd" != endDate ||
      integer e "annualFiscalBalance" != some balance || balance <= 0 ||
      integer e "disposalCount" != some (g.disposals.length : Int) ||
      strField e "prefecture" != "Tokyo" || strField e "municipality" != "Shinjuku special ward" ||
      !(required.all (verified e)) ||
      g.household.adults.length != 1 || adults.size != 1 || age < 18 || wages <= 0 ||
      !verified adult "resident" || strField h "jpGains" != "declared" ||
      !(absent h "married" || (match h.getObjVal? "married" with | .ok (.bool false) => true | _ => false)) ||
      !(absent h "children" || (match h.getObjVal? "children" with | .ok (.arr a) => a.isEmpty | _ => false)) ||
      !(absent h "jpHealthPrefecture" || strField h "jpHealthPrefecture" == "tokyo") ||
      !sameYear h year || !sameYear adult year ||
      !sameDateOrAbsent g.raw endDate || !sameDateOrAbsent h endDate || !sameDateOrAbsent adult endDate ||
      !(["capitalGains", "dividends", "interest", "rentalIncome", "charitable", "pensionContributions"].all
        fun key => integer h key (some 0) == some 0) ||
      !(["selfEmployment", "pension"].all fun key => integer adult key (some 0) == some 0) ||
      !g.incomes.isEmpty || g.disposals.length < 2 || rawDisposals.length != g.disposals.length ||
      !g.disposals.all (fun d => d.kind == assetKind) ||
      !(rawDisposals.zip g.disposals).all (fun (j, d) =>
        knownKeys j ["kind", "person", "date", "proceeds", "cost", "costs", "indexBp", "listed"] &&
        fiscalDisposal j d kind year)
  then none else some balance

def person (pit : Json) : Json :=
  (arrField (pit.getObjValD "detail") "persons").getD 0 Json.null

def qualified (m : GlobalModel) (g : CanonGlobal) : Option Canon := do
  let balance ← profile g
  let c := m.route g
  if c.capitalGains != 0 || integer c.raw "capitalGains" (some 0) != some 0 then none else do
    let before := m.pit [] c
    let afterCanon := addToRaw c { capitalGains := balance }
    let after := m.pit [] afterCanon
    let pb := person before
    let pa := person after
    let lb := pb.getObjValD "local"
    let la := pa.getObjValD "local"
    if TaxKernel.Global.jInt before "incomeTax" <= 0 ||
        integer pb "minimumTax_41no19" != some 0 || integer pa "minimumTax_41no19" != some 0 ||
        TaxKernel.Global.jInt lb "incomeLevy_shotokuwari_pref" <= 0 || TaxKernel.Global.jInt lb "incomeLevy_shotokuwari_muni" <= 0 ||
        !(["deductions", "taxable_kazeiSoShotoku", "adjustmentCredit_choseiKojo_pref",
          "adjustmentCredit_choseiKojo_muni", "perCapita_kintowari", "forestEnvironmentTax_shinrin"].all
          fun key => lb.getObjValD key == la.getObjValD key) ||
        before.getObjValD "employeeSocial" != after.getObjValD "employeeSocial" ||
        before.getObjValD "benefits" != after.getObjValD "benefits"
    then none else some afterCanon

def explanation : String :=
  "JP ordinary declared annual share income: the verified positive calendar-year fiscal sum is included once in the existing annual PIT and income-total/deduction calculation, using the actual2025/2026 modules and the following local assessment year. One resident adult with already-taxable ordinary wages, one share class and Tokyo/Shinjuku facts are supplied. Local ordinary deductions, adjustment credits, fixed levies, social and benefits remain unchanged; minimum-tax, personal relief, dividend/loss histories, special bases/accounts, departure and collection are outside this scope."

/- The route overwrites this reserved field on every input, including unsupported
   inputs. A caller-supplied field can never activate annual booking. The original
   PIT ignores the field; its existing output is preserved on fallback. -/
def routeMarker : String := "jpSG1AnnualDeclaredShareRouteVerified"

def annualStatute : String :=
  "所得税法89; 租税特別措置法37-10(1),(6),37-11(1),(6); 租税特別措置法施行令25-8(1),25-9(1); 国税通則法118(1); 復興財源確保法9(1),13,24(1),(2)"

def annualNational (pj : Json) : Int :=
  let reconstruction := TaxKernel.Global.jInt (pj.getObjValD "surtaxes") "復興特別所得税"
  (pos (TaxKernel.Global.jInt pj "incomeTax" + reconstruction) / 100) * 100

def annotateAnnual (pj : Json) : Json :=
  pj.setObjVal! "annualDeclaredNationalTax" (Json.mkObj
    [("amount", toJson (annualNational pj)), ("statute", Json.str annualStatute)])

def annualCharges (m : GlobalModel) (pj : Json) : List Charge :=
  let charges := m.pitCharges pj
  if absent pj "annualDeclaredNationalTax" then charges else
    [charge .pit "所得税・復興特別所得税（年次申告合計）" (TaxKernel.Global.jInt pj "incomeTax") pos
      (fun _ => annualNational pj) (level := .central) (statute := annualStatute)] ++
    charges.filter (fun c => !(c.oecd == .pit && c.level == .central))

def wrap (m : GlobalModel) : GlobalModel :=
  if m.year != "2025" && m.year != "2026" then m else
  { m with
    route := fun g =>
      match qualified m g with
      | some c => { c with raw := c.raw.setObjVal! routeMarker (.bool true) }
      | none => let c := m.route g
                -- Company routes can have non-object raw data; preserve them.
                match c.raw with
                | .obj _ => { c with raw := c.raw.setObjVal! routeMarker Json.null }
                | _ => c
    pit := fun args c =>
      let pj := m.pit args c
      if verified c.raw routeMarker then annotateAnnual pj else pj
    pitCharges := annualCharges m
    families := m.families.map fun f =>
      if f.name != "1100 capital gains" then f else
      { f with run := fun args g previous =>
          if (qualified m g).isSome then [] else f.run args g previous }
    unsupported := fun args g => m.unsupported args g ++
      (if (qualified m g).isSome then [explanation] else []) }

def dated (args : List String) (d : DatedModel) : DatedModel :=
  if args != ["--global"] then d else
  { d with base := wrap d.base, years := d.years.map wrap }

end JpGlobal.AnnualDeclaredShareIncome
