import TaxKernel.Global
import TaxKernel.Global2.Basket
import R5Common
import TaxKernel.Keys
import TaxKernel.WellFormed

/-!
# Algeria 2025: impôt sur les bénéfices des sociétés (1200)

Code des impôts directs et taxes assimilées, art. 150-1, DGI 2025 Arabic edition (mfdgi.gov.dz dropfiles category 776,
file 2523, an archived copy 2025-02-22, `law/dgi_cidta_2025_ar.pdf`, p. 46 read on the page image; the edition already carries
LF 2025 amendments, e.g. art. 149 bis by LF 2025 art. 12) and the 2023 French edition (`law/dgi_cidta_2023_fr.pdf`,
art. 150): "يحدد معدل الضريبة على أرباح الشركات كما يأتي: 19% بالنسبة لأنشطة إنتاج السلع؛ 23% بالنسبة لأنشطة البناء
والأشغال العمومية والري، وكذا الأنشطة السياحية والحمامات، باستثناء وكالات الأسفار؛ 26% بالنسبة للأنشطة الأخرى".
Footnote: last amended by LF 2022 art. 46. Mixed activities are split by turnover share (not computed: one rate).
Flags: `production` (19 %; extraction, manufacture, processing, not packaging for resale, not mining/hydrocarbons),
`construction` or `tourism` (23 %); otherwise 26 %.
Corporate share-disposal gains (`company.shareGain` included in accounting profit, CIDTA arts. 172 and 173-1, DGI 2023
French edition `law/dgi_cidta_2023_fr.pdf` pp. 77-78 and DGI 2025 Arabic edition `law/dgi_cidta_2025_ar.pdf` p. 53;
unchanged by LF 2025 Loi 24-08 and LF 2026 Loi 25-17): shares assimilate to fixed assets when acquiring full ownership
of at least 10 % of a third-party enterprise's capital (art. 172-3, `participationBp >= 1000`) or when held in the
enterprise's portfolio for at least 2 years before disposal (art. 172-4, `participationHeldDays` compared with the calendar anniversary when `date` is supplied); short-term
gains (3 years or less, art. 172-2) count in taxable profit for 70 % (30 % excluded, art. 173-1) and long-term gains
(over 3 years, `participationHeldDays` beyond the three-year calendar anniversary) count for 35 % (65 % excluded, art. 173-1). Reinvestment deferral
(art. 173-2), 90 %-group transfers (art. 173-3), lease-back (art. 173-4/5) and Islamic-finance transfers (art. 173-6)
are not modelled. **Grade A**. Not computed: losses (art. 147), art. 150 bis tobacco surtax.

Interest deduction limitation for shareholder loans (CIDTA art. 141-1, DGI 2023 French edition
`law/dgi_cidta_2023_fr.pdf` pp. 59-60; DGI 2025 Arabic edition `law/dgi_cidta_2025_ar.pdf` pp. 46-47;
unchanged by LF 2025 Loi 24-08 and LF 2026 Loi 25-17): "Les intérêts servis aux associés à raison des sommes
qu'ils laissent ou mettent à la disposition de la société en sus de leurs parts de capital … sont déductibles …
Toutefois, cette déduction est subordonnée à la double condition que le capital ait été entièrement libéré et que
les sommes mises à la disposition de la société, n'excèdent pas 50% du capital." Modelled as: interest
proportional to the excess of `debt` over 50 % of `equity` is added back to taxable profit; conditions: `debt > 0`
and `equity > 0` and `debt > equity / 2` (all three required; the capital-paid-up and loan-is-shareholder
conditions are not separately flagged). The related-party loan rate cap (interest deductible at the Banque
d'Algérie's effective average rate) is not modelled. Unchanged on the 2026 key (LF 2026 Loi 25-17 arts. 140–169
do not amend art. 141).
-/

namespace DzGlobal
open TaxKernel TaxKernel.Global R5Common Lean

def ibsRate (co : Company) : Int :=
  if co.flags.contains "production" then 1900
  else if co.flags.contains "construction" || co.flags.contains "tourism" then 2300 else 2600

def coRaw (g : CanonGlobal) : Json := g.raw.getObjValD TaxKernel.K.«company».name
def hasCoField (g : CanonGlobal) (k : String) : Bool :=
  match (coRaw g).getObjVal? k with | .ok Json.null => false | .ok _ => true | .error _ => false
def coInt (g : CanonGlobal) (k : String) : Int := intField (coRaw g) k

/-- CIDTA art. 172(2),(4): calendar years before the declared disposal date.
    DGI CIDTA2025 Arabic pp.53-54: "منذ سنتين (2) على الأقل قبل تاريخ التنازل";
    LF2026 leaves arts.172-173 unchanged. Undated/invalid inputs retain the declared-day convention. -/
def dzShareYearDays (g : CanonGlobal) (years : Nat) (fallback : Int) : Int :=
  match g.str? "date" with
  | none => fallback
  | some s =>
    match s.splitOn "-" with
    | [ys, ms, ds] =>
      match ys.toNat?, ms.toNat?, ds.toNat? with
      | some y, some m, some d =>
        let monthDays := [31, if isLeapYear y then 29 else 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31].getD (m - 1) 0
        let past := y - years
        if y != g.year || y < years || m < 1 || m > 12 || d < 1 || d > monthDays ||
            (m == 2 && d == 29 && !isLeapYear past) then fallback else
        let span := (List.range years).foldl (fun n i => n + daysInYear (past + i)) 0
        let currentDay := daysBeforeMonth (isLeapYear y) m + d - 1
        let pastDay := daysBeforeMonth (isLeapYear past) m + d - 1
        (span : Int) + (currentDay : Int) - (pastDay : Int)
      | _, _, _ => fallback
    | _ => fallback

/-- CIDTA arts. 172 and 173-1: excluded portion of fixed-asset `shareGain` already included in `co.profit`
    (30 % short-term <= 3 years; 65 % long-term > 3 years when `participationBp >= 1000` or held >= 2 years). -/
def dzShareGainExcl (g : CanonGlobal) (co : Company) : Int :=
  let sg := pos (coInt g "shareGain")
  if sg <= 0 then 0 else
  let hasDays := hasCoField g "participationHeldDays"
  let days := coInt g "participationHeldDays"
  let fixedAsset := co.participationBp >= 1000 || (hasDays && days >= dzShareYearDays g 2 731)
  if !fixedAsset then 0 else
  let exclBp : Int := if hasDays && days > dzShareYearDays g 3 1096 then 6500 else 3000
  divR .down (sg * exclBp) 10000

/-- CIDTA arts. 150-2 (last tiret, LF 2022 art. 46) and 154 (LF 2024 art. 11), unamended in 2025 and 2026:
    domestic corporate distributions of profits subjected to IBS (or expressly exempt) bear 5 % libératoire
    withholding and are excluded from the 19 % / 23 % / 26 % ordinary IBS assessment base. -/
def dzDomIntercoDiv (g : CanonGlobal) (co : Company) : Int :=
  pos (pos co.dividendsReceived - pos (coInt g "foreignDividendsReceived") - pos (coInt g "dividendsDeductibleAtSource"))

/-- CIDTA art. 141-1: interest on shareholder loans in excess of 50 % of capital is not deductible.
    Statute (DGI 2023 French `law/dgi_cidta_2023_fr.pdf` p. 59): "les sommes mises à la disposition de la
    société, n'excèdent pas 50% du capital". Computed only when `debt > 0`, `equity > 0`, `debt > equity / 2`
    and `interestExpense > 0`; the loan-is-from-shareholder and capital-paid-up conditions are not flagged.
    Unchanged by LF 2025 (Loi 24-08) and LF 2026 (Loi 25-17). -/
def dzInterestDisallowed (co : Company) : Int :=
  let i := pos co.interestExpense
  let d := pos co.debt
  let eq := pos co.equity
  if i = 0 || d = 0 || eq = 0 || d ≤ eq / 2 then 0
  else divR .down (i * (d - eq / 2)) d

def ibsBaseG (g : CanonGlobal) (co : Company) : Int :=
  pos (co.profit + co.addBacks - co.exemptIncome - dzShareGainExcl g co - dzDomIntercoDiv g co
       + dzInterestDisallowed co)

def ibsBase (co : Company) : Int := pos (co.profit + co.addBacks - co.exemptIncome)

def ibsG (g : CanonGlobal) (co : Company) : Int := divR .down (ibsBaseG g co * ibsRate co) 10000

def ibs (co : Company) : Int := divR .down (ibsBase co * ibsRate co) 10000

/-- Withholding on payments to non-residents (CIDTA 2025 Arabic edition pp. 31-32 and 47, page images checked; French
2023 edition identical): companies without a permanent establishment art. 150-2, 156; individuals domiciled abroad
art. 33, 104-II-4 and 104-III. -/
def dzWht : Wht :=
  { name := "الاقتطاع من المصدر (غير المقيمين)",
    rules := [{ kind := .dividend, toCompany := some true, rateBp := 1500, statute := "CIDTA art. 150-2 (15 %, final)" },
              { kind := .interest, toCompany := some true, rateBp := 1000, statute := "CIDTA art. 150-2, 155 (10 %)" },
              { kind := .royalty, toCompany := some true, rateBp := 3000, statute := "CIDTA art. 150-2, 156-1 (30 %)" },
              { kind := .services, toCompany := some true, rateBp := 3000, statute := "CIDTA art. 150-2, 156-1 services of any kind (30 %)" },
              { kind := .dividend, toCompany := some false, rateBp := 1500, statute := "CIDTA art. 104-III (15 %)" },
              { kind := .interest, toCompany := some false, rateBp := 1000, statute := "CIDTA art. 104-II-4-b (10 %)" },
              { kind := .royalty, toCompany := some false, rateBp := 2400, statute := "CIDTA art. 33-2°, 104-III (24 %)" },
              { kind := .services, toCompany := some false, rateBp := 2400, statute := "CIDTA art. 33-1°/3°, 104-III (24 %)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem dzWht_valid : TaxKernel.Global.Wht.wf dzWht = true := by decide

def corporate : Family :=
  { name := "1200 الضريبة على أرباح الشركات", covers := [.cit],
    run := fun _ g _ =>
      if g.entity != .company then [] else
      let co := g.company
      let sgExcl := dzShareGainExcl g co
      let st := if sgExcl > 0 then
          s!"CIDTA art. 150-1 ({ibsRate co / 100} %), arts. 172-173 (fixed-asset share gain partial inclusion)"
        else s!"CIDTA art. 150-1 ({ibsRate co / 100} %)"
      let domDiv := dzDomIntercoDiv g co
      let divCh : List Charge :=
        if domDiv > 0 then
          [charge .cit "الضريبة على أرباح الشركات: اقتطاع محرر على توزيع الأرباح (5 %)" domDiv pos
            (fun d => divR .down (d * 500) 10000) (event := "dividends received")
            (statute := "CIDTA arts. 150-2, 154 (5 %, libératoire d'impôts)")]
        else []
      [charge .cit "الضريبة على أرباح الشركات (IBS)" (ibsBaseG g co) id (fun _ => ibsG g co)
        (statute := st)] ++ divCh ++ dzWht.charges co }

def corporateUnsupported (g : CanonGlobal) : List String :=
  corpInputsUnread g true false true true
  ++ (if g.entity == .company && g.company.paymentsAbroad.any (fun p => p.kind == .services && p.toCompany) then ["withholding: management contracts (20 %, art. 150-2) not distinguished from other services (30 %)"] else [])
  ++ (if g.entity == .company && pos (coInt g "shareGain") > 0 then ["IBS share gains (CIDTA arts. 172-173): 3-year reinvestment deferral (art. 173-2), 90 %-group exemption (art. 173-3), lease-back (art. 173-4/5) and Islamic-finance transfers (art. 173-6) not modelled"] else [])
  ++ (if g.entity == .company then ["IBS: one rate from the company flags (production / construction / tourism); mixed activities are split by turnover share (art. 150-1)"] else [])
  ++ (if g.entity == .company && (g.company.debt ≠ 0 || g.company.interestExpense ≠ 0) then
       ["IBS interest limitation (art. 141): shareholder-loan condition and capital-paid-up condition not separately flagged; rate cap (Banque d'Algérie effective average rate) not modelled"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ibs { profit := 1000000 } == 260000
#guard dzWht.amount { kind := .services, amount := 100000 } == 30000
#guard dzWht.amount { kind := .services, amount := 100000, toCompany := false } == 24000
#guard ibs { profit := 1000000, flags := ["production"] } == 190000
#guard ibs { profit := 1000000, flags := ["tourism"] } == 230000
-- CIDTA art. 141: debt=190m, equity=190m -> 50% of equity=95m; excess=95m; i=9.5m; disallowed=9.5m*95/190=4.75m
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dzInterestDisallowed { interestExpense := 9500000, debt := 190000000, equity := 190000000 } == 4750000
-- debt = equity/2 exactly: no excess -> 0 disallowed
#guard dzInterestDisallowed { interestExpense := 9500000, debt := 95000000, equity := 190000000 } == 0
-- debt <= 0: 0 disallowed
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dzInterestDisallowed { interestExpense := 9500000, debt := 0, equity := 190000000 } == 0
private def coProbe (sg bp : Int) (days? : Option Int) : CanonGlobal :=
  let base := Json.mkObj [("profit", toJson (60000000 : Int)), ("shareGain", toJson sg), ("participationBp", toJson bp)]
  let coj := match days? with | some d => base.setObjVal! TaxKernel.K.«participationHeldDays».name (toJson d) | none => base
  let j := Json.mkObj [("id", toJson "c"), ("year", toJson (2025 : Int)), ("entity", toJson "company"), ("company", coj)]
  match parseGlobal j with | .ok g => g | .error _ => default
-- CIDTA arts. 172-173: 100% stake held 1824 days (> 3 yrs): 65% of 10m shareGain excluded -> base 53.5m -> IBS 13.91m (26%)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ibsG (coProbe 10000000 10000 (some 1824)) { profit := 60000000, participationBp := 10000 } == 13910000
-- Short-term (<= 3 yrs, 15% stake >= 10%): 30% of 10m shareGain excluded -> base 57m -> IBS 14.82m
#guard ibsG (coProbe 10000000 1500 (some 700)) { profit := 60000000, participationBp := 1500 } == 14820000
-- Below 10% stake (5%) and held < 2 yrs (365 days): not actif immobilise -> 0 excluded -> base 60m -> IBS 15.6m
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ibsG (coProbe 10000000 500 (some 365)) { profit := 60000000, participationBp := 500 } == 15600000
-- CIDTA arts. 150-2 & 154: 10m domestic dividends included in 60m profit -> ordinary IBS on 50m (13m) + 5% final on 10m (0.5m) = 13.5m
#guard isum ((corporate.run [] { (coProbe 0 10000 none) with company := { profit := 60000000, dividendsReceived := 10000000, participationBp := 10000 } } []).map (·.due)) == 13500000

end DzGlobal
