import KrGlobal.Y2026.Corporate
import TaxKernel.Keys
import TaxKernel.KeyRead
import KrGlobal.FamilyIds

/-!
# Korea 2026: 법인세법 제50조, 교환으로 인한 자산양도차익 상당액의 손금산입 (1200 family)

Sources: 법인세법 [시행 2026. 7. 1.] [법률 제21217호] 제50조 (law.go.kr lsiSeq 280349); 법인세법 시행령 [시행 2026. 10. 1.]
제86조 (lsiSeq 290843); 조세특례제한법 시행령 [시행 2026. 9. 18.] 제29조 ③ and 제60조 ① (lsiSeq 288915).

* 제50조 ①: a domestic corporation in a business set by decree that exchanges an asset used directly in its business
  for 2 years or more (a 사업용자산 set by decree) for a business asset of the same kind that another domestic
  corporation, not a related party, used for 2 years or more, "그 교환취득자산의 가액 중 교환으로 발생한 사업용자산의
  양도차익 상당액은 ... 손금에 산입할 수 있다"; ② only when the acquired asset is used in the business by the end of
  the business year of the exchange.
* 시행령 제86조 ①: the business is any business other than those of 「조세특례제한법 시행령」 제29조 제3항 (소비성서비스업:
  hotels and inns other than tourist lodging, the listed bars, other entertainment) "및 제60조 제1항 제1호부터 제3호
  까지". 제60조 ① was deleted on 2025-02-28 ("삭제 <2025. 2. 28.>"), so as written no other business (real-estate
  businesses included) is excluded.
* 제86조 ②: the assets are land, buildings, the 조특법 제24조 제1항 제1호 investment assets and assets set by ministry
  ordinance.
* 제86조 ④: the deduction is (1) "교환취득자산의 가액" minus (2) "현금으로 대가의 일부를 지급한 경우 그 금액 및 사업용
  자산의 장부가액", without the part above "해당 사업용 자산의 시가에서 장부가액을 차감한 금액".
* 제86조 ⑤ (제64조 ③-⑤): the deduction is taken back through later depreciation or disposal: later years not modelled.

## Inputs (company object; absent = every line unchanged)
`assetExchanges`: [{`acquiredValue` (교환취득자산의 가액), `bookValue` (장부가액 of the asset given), `marketValue` (시가 of
the asset given; default `acquiredValue` − `cashPaid`), `cashPaid`, `assetKind` land | building | investmentAsset |
other (default land), `heldYears` and `counterpartyHeldYears` (default 2), `relatedParty`, `foreignCounterparty`
(default false), `sameKind`, `usedByYearEnd` (default true)}]; the company boolean or flag
`consumptionServiceBusiness` (소비성서비스업).
-/

namespace KrGlobal.Y2026.AssetExchange
open TaxKernel TaxKernel.Global

/-- The line's company object (empty when absent). -/
def cj (g : CanonGlobal) : Lean.Json :=
  match g.raw.getObjVal? TaxKernel.K.«company».name with
  | .ok j => j
  | .error _ => Lean.Json.mkObj []

/-- 시행령 제86조 ① with 조특법 시행령 제29조 ③ (제60조 ① 1-3호 deleted 2025-02-28). -/
def excludedBusiness (g : CanonGlobal) : Bool :=
  TaxKernel.K.«consumptionServiceBusiness».bool (cj g) || g.company.flags.contains "consumptionServiceBusiness"

def exchanges (g : CanonGlobal) : List Lean.Json :=
  if g.entity != .company then [] else (TaxKernel.K.«assetExchanges».arr (cj g)).toList

/-- 시행령 제86조 ②. -/
def qualifyingKind (j : Lean.Json) : Bool :=
  let k := TaxKernel.K.«assetKind».str j "land"
  k == "land" || k == "building" || k == "investmentAsset"

/-- 법 제50조 ①-②. -/
def qualifies (g : CanonGlobal) (j : Lean.Json) : Bool :=
  !excludedBusiness g && qualifyingKind j && decide (TaxKernel.K.«heldYears».int j 2 ≥ 2)
    && decide (TaxKernel.K.«counterpartyHeldYears».int j 2 ≥ 2) && !TaxKernel.K.«relatedParty».bool j
    && !TaxKernel.K.«foreignCounterparty».bool j && TaxKernel.K.«sameKind».bool j true && TaxKernel.K.«usedByYearEnd».bool j true

def marketValueOf (j : Lean.Json) : Int :=
  TaxKernel.K.«marketValue».int j (TaxKernel.K.«acquiredValue».int j - pos (TaxKernel.K.«cashPaid».int j))

/-- 시행령 제86조 ④: acquired value − (cash paid + book value), at most market value − book value. -/
def deductionOf (j : Lean.Json) : Int :=
  let gain := pos (TaxKernel.K.«acquiredValue».int j - (pos (TaxKernel.K.«cashPaid».int j) + TaxKernel.K.«bookValue».int j))
  min gain (pos (marketValueOf j - TaxKernel.K.«bookValue».int j))

def deduction (g : CanonGlobal) : Int :=
  ((exchanges g).filter (qualifies g)).foldl (fun s j => s + deductionOf j) 0

/-! 부당행위계산의 부인 (model review, 2 Dec 2026; X-10cbda8c, X-526016c5). 법인세법 제52조 ①: where a dealing with a 특수관계인
unfairly lowers the company's tax, the income is computed regardless of it; 시행령 제88조 ① 7호 (services or money
received at more than the market 요율), 6호 (provided at less), 1호 / 3호 (assets bought above, sold below market); ③: only
when the difference from the market price is 3억원 or more or 5 % of the market price or more. Inputs (company):
`relatedPartyPay` with `marketPay` (pay to the owner's spouse or relative and the market pay for the work), and
`relatedPartyDealings[]` records {`paid`, `marketPrice`} (the company paid above market) or {`received`, `marketPrice`}
(the company charged below market). The excess is added back to the income of the year (익금산입 / 손금불산입). The
bonus treatment at the recipient (시행령 제106조 소득처분) is not modelled. No key, no change. -/
def art52One (dealt market : Int) : Int :=
  let diff := pos (dealt - market)
  if diff ≥ 300000000 || (diff > 0 && 100 * diff ≥ 5 * market) then diff else 0

def art52AddBack (g : CanonGlobal) : Int :=
  if g.entity != .company then 0 else
  let co := cj g
  (if TaxKernel.K.«relatedPartyPay».hasEntry co && TaxKernel.K.«marketPay».hasEntry co then art52One (TaxKernel.K.«relatedPartyPay».int co) (TaxKernel.K.«marketPay».int co) else 0)
  + ((TaxKernel.K.«relatedPartyDealings».arr co).toList.foldl (fun s j =>
      s + (if TaxKernel.K.«paid».hasEntry j then art52One (TaxKernel.K.«paid».int j) (TaxKernel.K.«marketPrice».int j)
           else if TaxKernel.K.«received».hasEntry j then art52One (TaxKernel.K.«marketPrice».int j) (TaxKernel.K.«received».int j) else 0)) 0)

-- 5 % of the market price: 104 against 100 is left alone, 105 is corrected; 3억 always
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard art52One 104000000 100000000 == 0 ∧ art52One 105000000 100000000 == 5000000
#guard art52One 10300000000 10000000000 == 300000000

/-- The company with the 제50조 deduction (a 손금 of the year, before losses) and the 제52조 add-back. -/
def company26 (g : CanonGlobal) : Company :=
  let d := deduction g
  let ab := art52AddBack g
  let co0 := if ab == 0 then g.company else { g.company with profit := g.company.profit + ab }
  if d == 0 then co0 else { co0 with exemptIncome := co0.exemptIncome + d }

def statute26 (g : CanonGlobal) : String :=
  let d := deduction g
  let ab := art52AddBack g
  let s52 := if ab == 0 then "" else s!"; 법인세법 제52조 ① 부당행위계산의 부인: {ab} added back (시행령 제88조 ① 1·3·6·7호, ③: 차액 3억원 이상 또는 시가의 5 % 이상)"
  if d == 0 then Corporate.citStatute ++ s52 else
  Corporate.citStatute ++ s52 ++ s!"; 법인세법 제50조 ①-② 교환으로 인한 자산양도차익 상당액의 손금산입 {d} (시행령 제86조 ④: 교환취득자산의 가액 − 현금 지급액 및 장부가액, 시가 − 장부가액 한도; 제86조 ① excludes 조특법 시행령 제29조 ③ 소비성서비스업 only, 제60조 ① 1-3호 having been deleted 2025-02-28)"

def families : List Family :=
  [{ name := "1200 corporate income tax and withholding", id := some KrGlobal.FamilyIds.fam1200CorporateIncomeTaxAndWithholding, covers := [.cit],
     run := fun _ g _ => if g.entity != .company then [] else
       let co := company26 g
       [Corporate.cit.citCharge co (statute26 g)]
       ++ (KrGlobal.Corporate.whtCharges g).map (fun ch => { ch with statute := ch.statute ++ Corporate.whtEvidence26 })
       ++ [Corporate.localIncome co] }]

def unsupported (g : CanonGlobal) : List String :=
  if (exchanges g).isEmpty then [] else
  ["1200 법인세법 제50조: the deduction is taken back in later years (시행령 제86조 ⑤, 제64조 ③-⑤): not modelled"]
  ++ (if excludedBusiness g then ["1200 법인세법 제50조 not applied: 소비성서비스업 (시행령 제86조 ①, 조특법 시행령 제29조 ③)"] else [])
  ++ (if !excludedBusiness g && (exchanges g).any (fun j => !qualifies g j) then
        ["1200 법인세법 제50조 not applied to an exchange that fails 제50조 ①-② or 시행령 제86조 ② (holding 2 years, same kind, unrelated domestic counterparty, land/building/investment asset, used by year end)"]
      else [])

private def ex1 : Lean.Json := Lean.Json.mkObj
  [("acquiredValue", Lean.toJson (650000000 : Int)), ("cashPaid", Lean.toJson (100000000 : Int)),
   ("bookValue", Lean.toJson (300000000 : Int)), ("marketValue", Lean.toJson (600000000 : Int))]
private def ex2 : Lean.Json := Lean.Json.mkObj
  [("acquiredValue", Lean.toJson (900000000 : Int)), ("bookValue", Lean.toJson (300000000 : Int)),
   ("marketValue", Lean.toJson (700000000 : Int))]

-- 650 m − (100 m + 300 m) = 250 m, under the cap 600 m − 300 m
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard deductionOf ex1 == 250000000
-- 900 m − 300 m = 600 m, capped at 700 m − 300 m = 400 m
#guard deductionOf ex2 == 400000000
-- market value defaults to acquired value − cash paid: 550 m − 300 m = 250 m
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard deductionOf (Lean.Json.mkObj [("acquiredValue", Lean.toJson (650000000 : Int)),
  ("cashPaid", Lean.toJson (100000000 : Int)), ("bookValue", Lean.toJson (300000000 : Int))]) == 250000000
-- 1 bn profit − 250 m: 20 m + 20 % × 550 m = 130 m
#guard Corporate.cit.citTax { profit := 1000000000, exemptIncome := 250000000 } == 130000000

end KrGlobal.Y2026.AssetExchange
