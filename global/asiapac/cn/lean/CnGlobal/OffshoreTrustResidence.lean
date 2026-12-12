import TaxKernel.Global2.MultiYear
import CnGlobal.Capital
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
China, national IIT: a resident settlor becomes tax-nonresident while an
offshore trust continues. Only direct unlisted shares, single-contributor trusts
with complete current statutory basis/valuation and no overlapping unpaid
income or credit are supported. No ordinary direct share emigration rule.
Official Finance/Taxation Announcement2026No21,6:
"居民个人转为非居民个人的，以转为非居民个人当日离岸信托财产的市场价值
扣除原值后的余额为应纳税所得额"; "按照‘利息、股息、红利所得’申报缴纳".
18: "本公告自发布之日起实施"; published24July2026.
https://szs.mof.gov.cn/zhengcefabu/202607/t20260724_3994261.htm
Held original SHA256d6ae673d32a3dd7300a9687e5aaef421821a1d6490be3560c304f69f8f1580d1.
IITLaw2018-08-31art3(3): "税率为百分之二十" for interest/dividends/bonuses;
current official NPC version metadata covers2025/2026. Original DOCX
https://flkoss.obs-bj2.cucloud.cn/prod/20180831/665a0e7c7cf147d6952d02e850dccb22.docx
SHA256903cc8d5f5c57162c8f5e041293a724e45e9e4e757a2c958fd9121047ffd90ae.
The new assessment is limited to valid transition dates24July-31December2026;
2025 is unchanged. Announcement17 loading/annual-income retrospection is a
different branch and is not implemented here. No date-only citizenship test:
statutory residence cessation must be verified, including the rule in11.
6 also requires prior/current unpaid tax and subsequent basis reset; these
require ledger facts, not a second tax on the same gain. The current basis must
already incorporate legally required previous resets. Future reset/filing/payment
administration, contributions through entities, multiple contributors,
death/termination/succession, foreign credits/treaties and valuation adjustments
are not simulated. Listed-title special treatment and IIT4/5/6personal relief/
donation interactions are outside this addition. Ordinary fees are not deducted from the6market-value-minus-
basis assessment. Only positive amounts with integral20%tax are supported;
this is a monetary representation limit, not a statutory minimum or rounding.
Original clauses/annual effect/condition dispositions are recorded in
cover/SG1/CN_trust_residence_20261127_1812/OPERATIVE_CONDITIONS.md.
-/
namespace CnGlobal.OffshoreTrustResidence
open Lean TaxKernel TaxKernel.Global

def input (g : CanonGlobal) : Json := g.raw.getObjValD TaxKernel.K.«offshoreTrustResidence».name
def originalHousehold (g : CanonGlobal) : Json := g.raw.getObjValD TaxKernel.K.«household».name
def yes : List String :=
  ["residentSettlorVerified", "taxResidenceCessationVerified",
   "offshoreLegalTrustVerified", "directSharesOnlyVerified",
   "completeTrustValuationVerified", "currentStatutoryBasisVerified",
   "soleContributorVerified", "noUnpaidPreTransitionIncomeVerified",
   "noPriorTaxOnThisTransitionVerified", "noForeignTaxCreditVerified",
   "noPersonalReliefOrDonationVerified"]
def no : List String :=
  ["regulatedRetailProduct", "indirectEntity", "terminated", "death",
   "inherited", "otherResidentControl", "treatyRelief"]
def boolean (j : Json) (k : String) (v : Bool) : Bool :=
  match j.getObjVal? k with
  | .ok (.bool b) => b == v
  | _ => false
def integer (j : Json) (k : String) (missing : Option Int := some 0) : Option Int :=
  match j.getObjVal? k with
  | .error _ => missing
  | .ok (.num n) =>
    let den : Int := (10 : Int) ^ n.exponent
    if n.mantissa % den == 0 then some (n.mantissa / den) else none
  | _ => none
def emptyArray (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .error _ | .ok .null => true
  | .ok (.arr xs) => xs.isEmpty
  | _ => false
def clean (j : Json) : Bool :=
  ["incomes", "assets", "disposals"].all (emptyArray j) &&
  ["dividends", "interest", "capitalGains", "liquidationGain",
   "ownCompanyLiquidationGain"].all (fun k => integer j k == some 0)
def matchingDate (j : Json) (date : String) : Bool :=
  match j.getObjVal? TaxKernel.K.«date».name with
  | .error _ => true
  | .ok (.str s) => s == date
  | _ => false
def matchingPeriod (j : Json) (date : String) : Bool :=
  (integer j "year" == some 0 || integer j "year" == some 2026) && matchingDate j date
def amount (g : CanonGlobal) : Option Int :=
  let t := input g
  let date := TaxKernel.K.«date».str t
  let value := (integer t "marketValue" none).getD (-1)
  let basis := (integer t "statutoryBasis" none).getD (-1)
  let taxable := (integer t "taxableAmount" none).getD (-1)
  if g.entity != .household || g.year != 2026 ||
      integer g.raw "year" none != some 2026 || integer t "taxYear" none != some 2026 ||
      g.household.adults.length != 1 || (TaxKernel.K.«adults».arr g.household.raw).size != 1 ||
      (TaxKernel.K.«adults».arr (originalHousehold g)).size != 1 ||
      integer t "person" none != some 0 ||
      TaxKernel.K.«propertyKind».str t != "shares" || !boolean t "listed" false ||
      !(TaxKernel.K.«trustId».str t).toList.any (fun c => !c.isWhitespace) ||
      !validDate date || !(date.startsWith "2026-") ||
      (dateKey? date).getD 0 < 20260724 ||
      !matchingDate g.raw date || !matchingPeriod g.household.raw date ||
      !(TaxKernel.K.«adults».arr g.household.raw).all (fun j => matchingPeriod j date) ||
      !matchingPeriod (originalHousehold g) date ||
      !(TaxKernel.K.«adults».arr (originalHousehold g)).all (fun j => matchingPeriod j date) ||
      !yes.all (fun k => boolean t k true) || !no.all (fun k => boolean t k false) ||
      value < 0 || basis < 0 || taxable <= 0 || taxable != value - basis ||
      taxable % 5 != 0 || (integer t "fees").getD (-1) < 0 ||
      integer t "foreignTaxPaid" != some 0 || integer t "taxAlreadyPaid" != some 0 ||
      !g.incomes.isEmpty || !g.assets.isEmpty || !g.disposals.isEmpty ||
      !clean g.raw || !clean g.household.raw ||
      !(TaxKernel.K.«adults».arr g.household.raw).all clean ||
      !clean (originalHousehold g) || !(TaxKernel.K.«adults».arr (originalHousehold g)).all clean
  then none else some taxable

def taxName : String := "个人所得税 (离岸信托税收居民身份变更)"
def citation : String :=
  "财政部 税务总局公告2026年第21号6,11,15,18(2026-07-24);个人所得税法2018第3条(3): resident settlor becomes statutory tax-nonresident during continuing offshore trust,20%interest/dividend assessment on complete transition-day market value minus current legal basis; direct unlisted shares,sole contributor,no overlapping unpaid income/prior charge/foreign credit/treaty/personal relief/donation,dates from24July2026,integral tax only; future basis reset and filing/payment not simulated"
def charges (g : CanonGlobal) : List Charge :=
  match amount g with
  | none => []
  | some b => [flatCharge .pit taxName (b * 20 / 100)
      (event := "offshore trust residence change") (level := .central)
      (base := b) (statute := citation)]
def family : Family :=
  { name := "1100 offshore-trust residence transition", covers := [.pit],
    run := fun _ g _ => charges g }
def diagnostics (g : CanonGlobal) : List String :=
  let t := input g
  if g.entity != .household || g.year != 2026 ||
      (integer t "marketValue").getD 0 <= 0 then [] else
  if (amount g).isSome then
    ["CN offshore-trust residence transition:20%on verified transition-day market value less current legal basis; no fee deduction. Source6requires subsequent basis reset and prior unpaid-income settlement; no overlapping income/credit declared. Filing due next-month15th; filing/payment/future ledger not simulated."]
  else
    ["CN offshore-trust residence transition uncomputed: one verified resident settlor becoming statutory nonresident, continuing legal trust/direct unlisted shares/complete valuation/current basis/sole contribution/no overlapping income/credit/personal relief/donation, matching valid date from24July2026,integral20%amount required. Citizenship alone does not establish tax-residence cessation; ordinary share emigration and retrospective17branches not assessed."]
def wrap (m : GlobalModel) : GlobalModel :=
  if m.year != "2026" then m else
  { m with
    families := m.families ++ [family]
    unsupported := fun a g => m.unsupported a g ++ diagnostics g }
def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }
end CnGlobal.OffshoreTrustResidence
