import UsGlobal.Pit
import Compare.Extra
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# United States: optional disposal attributes of the capital family (both years)

A line whose `disposals` carry none of the keys below is computed exactly as before (`isExtended = false`). With any
of them, every disposal of the line is recognised and characterised here and the results are stacked on the PIT as
net long-term gain (`capitalGains`), net short-term gain or loss (`shortTermGains`), unrecaptured § 1250 gain and
ordinary income (`interest`), so that gains and losses net under §§ 1211 (b), 1222.

* § 1014 (a) (`valueAtDeath`): basis of property acquired from a decedent is its value at death; § 1223 (9): long-term.
* § 1016 (a) (2) (`depreciationTaken`): basis reduced by depreciation allowed; § 1245: ordinary up to it for
  depreciable personal property; § 1 (h) (6): unrecaptured § 1250 gain for real property (taxed at most 25 %).
* § 1031 (`likeKindExchange`, `bootReceived`): real property held for productive use or investment exchanged for
  like-kind real property: gain recognised only up to the money and other property received; no loss (§ 1031 (c)).
  Since 2018 only real property qualifies (§ 1031 (a) (1)).
* § 721 (a), (b) and § 351 (a), (e) (`contributedToEntity`, `investmentCompanyTransfer`): no gain or loss on a
  contribution to a partnership or a controlled corporation, unless the transferee would be an investment company.
* § 453 (`installmentPrincipalReceived`, `pledgedLoanProceeds`, `relatedBuyerResold`): gain recognised in the
  proportion of payments received to the contract price; § 453A (d): loan proceeds secured by the obligation are
  payments; § 453 (e): a resale by a related buyer within two years accelerates the gain.
* § 1400Z-2 (`qofReinvested`, `qualifiedOpportunityFund`): gain invested in a qualified opportunity fund within 180
  days is deferred to the earlier of the sale of the investment or 31 December 2026 (§ 1400Z-2 (b) (1)): no deferral
  for a 2026 sale; the fund interest held at least 10 years: basis at fair market value on election (§ 1400Z-2 (c)).
* § 1202 (`qualifiedSmallBusinessStock`, `acquired`, `priorExclusionsSameIssuer`): stock acquired before 5 July 2025
  and held more than 5 years: 100 % excluded (acquired after 27 September 2010), 75 % (after 17 February 2009), 50 %;
  acquired after 4 July 2025: 50 % at 3 years, 75 % at 4, 100 % at 5 (Pub. L. 119-21 § 70431); per-issuer limit the
  greater of $10,000,000 ($15,000,000 for stock acquired after 4 July 2025) less earlier exclusions, or 10 times the
  basis (§ 1202 (b) (1)).
* § 1256 (`section1256Contract`): 60 % long-term, 40 % short-term whatever the holding period.
* § 1259 (`constructiveSaleKind`): an appreciated position is treated as sold when the taxpayer enters into a short
  sale, an offsetting notional principal contract or a futures or forward contract to deliver substantially the same
  property ("shortSale", "offsettingNotional", "futuresForward"); other hedges ("variableForward", "collar") are not
  a sale: nothing recognised.
* § 1091 (`replacementWithinDays`, `substantiallyIdentical`, `assetClass`): a loss on stock or securities is not
  allowed when substantially identical stock or securities are acquired within 30 days before or after the sale; the
  rule reaches only stock and securities (`assetClass` "digitalAsset" or "commodity" is outside it).
* § 1260 (`constructiveOwnershipTransaction`, `underlyingLongTermGain`): long-term gain from a constructive ownership
  transaction above the net underlying long-term gain is ordinary income.
* § 1276 (`accruedMarketDiscount`): gain on a market discount bond is ordinary income up to the accrued market discount.
-/

namespace UsGlobal.CapitalX
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def keys : List String :=
  ["valueAtDeath", "depreciationTaken", "issuer", "contributedBuiltInLossValue", "privateAnnuity",
   "contingentLiabilityInBasis", "redemption", "stakeBpBefore", "stakeBpAfter", "reorganizationBoot",
   "bootDividendEquivalent", "partnershipDistribution", "partnerOutsideBasis", "toGrantorTrust", "likeKindExchange", "bootReceived", "contributedToEntity",
   "investmentCompanyTransfer", "installmentPrincipalReceived", "pledgedLoanProceeds", "relatedBuyerResold",
   "qofReinvested", "qualifiedOpportunityFund", "qualifiedSmallBusinessStock", "priorExclusionsSameIssuer",
   "section1256Contract", "constructiveSaleKind", "replacementWithinDays", "substantiallyIdentical", "assetClass",
   "constructiveOwnershipTransaction", "underlyingLongTermGain", "accruedMarketDiscount"]

def rawDisps (g : CanonGlobal) : List Json :=
  match g.raw.getObjVal? TaxKernel.K.«disposals».name with
  | .ok (.arr a) => a.toList
  | _ => []

def isExtended (g : CanonGlobal) : Bool :=
  (rawDisps g).any fun j => Compare.Extra.hasAny j keys

def ji (j : Json) (k : String) (d : Int := 0) : Int := Compare.Extra.gi j k d
def jb (j : Json) (k : String) (d : Bool := false) : Bool := Compare.Extra.gb j k d
def js (j : Json) (k : String) : String := Compare.Extra.gs j k

structure Part where
  lt : Int := 0
  st : Int := 0
  u1250 : Int := 0
  ordinary : Int := 0
  div : Int := 0
  excl : Int := 0
  deriving Repr, Inhabited

/-- § 1202 (a) exclusion percentage. -/
def qsbsPct (acq : String) (acqYear : Nat) (held : Nat) : Int :=
  let after := if acq != "" then decide ("2025-07-04" < acq) else acqYear ≥ 2026
  if after then (if held ≥ 60 then 100 else if held ≥ 48 then 75 else if held ≥ 36 then 50 else 0)
  else if held ≤ 60 then 0
  else if acq != "" then
    (if decide ("2010-09-27" < acq) then 100 else if decide ("2009-02-17" < acq) then 75
     else if decide ("1993-08-10" < acq) then 50 else 0)
  else if acqYear == 0 || acqYear ≥ 2011 then 100 else if acqYear ≥ 2009 then 75 else if acqYear ≥ 1994 then 50 else 0

/-- § 1202 (b) (1): the per-issuer limit on eligible gain. -/
def qsbsCap (acq : String) (acqYear : Nat) (basis prior : Int) : Int :=
  let after := if acq != "" then decide ("2025-07-04" < acq) else acqYear ≥ 2026
  max (pos ((if after then 15000000 else 10000000) - pos prior)) (10 * pos basis)

def isStockOrSecurity (d : Disposal) (j : Json) : Bool :=
  let c := js j "assetClass"
  c != "digitalAsset" && c != "commodity" && (d.kind.isShares || d.kind == .bonds || c == "security")

/-- § 302 (b) (2), (3): a redemption is an exchange after a complete termination, or when the shareholder's
interest (with § 318 attribution, given) falls below 80 % of what it was and below 50 %; otherwise a § 301
distribution (a dividend). -/
def redemptionIsExchange (before after : Int) : Bool :=
  after ≤ 0 || (10 * after < 8 * before && after < 5000)

/-- `law` (Compare.Extra.preLaw): § 1259 (1997), § 453A (d) (1988), § 358 (h) (2000), § 362 (e) (2004) and the
private annuity rule (2006) applied as before their change year. -/
def treat (year : Nat) (d : Disposal) (j : Json) (prior : Int := 0) (law : Nat := 0) (homeExcl : Int := 250000) : Part :=
  let pre (c : Nat) : Bool := Compare.Extra.preLaw law c
  let vad := ji j "valueAtDeath" (-1)
  let dep := pos (ji j "depreciationTaken")
  -- § 732 (a), (b): basis of property distributed by a partnership
  let pd := js j "partnershipDistribution"
  let ob := ji j "partnerOutsideBasis" (-1)
  let cost0 := if pd == "liquidating" && ob ≥ 0 then ob else if pd == "current" && ob ≥ 0 then min d.cost ob else d.cost
  -- § 362 (e), § 704 (c) (1) (C): imported or contributed built-in loss limited to the value when contributed
  let cbl := ji j "contributedBuiltInLossValue" (-1)
  let cost1 := if cbl ≥ 0 && !pre 2004 then min cost0 cbl else cost0
  -- § 358 (h), § 752: a liability not taken into account is no basis
  let basis := if vad ≥ 0 then vad else cost1 - dep - (if pre 2000 then 0 else pos (ji j "contingentLiabilityInBasis"))
  let gain0 := d.proceeds - basis - d.costs
  let longTerm := vad ≥ 0 || d.heldMonths > 12
  -- § 302: a redemption treated as a distribution is a dividend of the whole amount
  if jb j "redemption" && !redemptionIsExchange (ji j "stakeBpBefore") (ji j "stakeBpAfter") then
    { div := pos d.proceeds } else
  -- § 121 (a): ownership and use for 2 years of the 5 before the sale (ownership from heldMonths; use taken as met);
  -- § 121 (b) (1) $250,000, (b) (2) (A) $500,000 on a joint return (`homeExcl`, set by `parts`)
  let gain1 := if d.mainHome && d.kind == .home && decide (d.heldMonths ≥ 24) then pos (gain0 - homeExcl) else gain0
  -- § 1259: a position not sold is recognised only when a constructive sale is made
  let csk := js j "constructiveSaleKind"
  let g2 := if csk == "" then gain1
    else if (csk == "shortSale" || csk == "offsettingNotional" || csk == "futuresForward") && gain1 > 0 && !pre 1997 then gain1 else 0
  -- § 1091
  let wd := ji j "replacementWithinDays" (-1)
  let g3 := if g2 < 0 && 0 ≤ wd && wd ≤ 30 && jb j "substantiallyIdentical" true && isStockOrSecurity d j then 0 else g2
  -- § 1031
  let lk := jb j "likeKindExchange" && (d.kind == .realEstate || d.kind == .land)
  let g4 := if lk then min (pos g3) (pos (ji j "bootReceived")) else g3
  -- § 721 / § 351; a sale to the seller's own grantor trust is not a sale (§ 671, Rev. Rul. 85-13)
  let g5 := if (js j "contributedToEntity" != "" && !jb j "investmentCompanyTransfer") || jb j "toGrantorTrust" then 0 else g4
  -- § 356 (a), (c): boot in a reorganisation: gain up to the boot, no loss
  let boot := pos (ji j "reorganizationBoot")
  let g5b := if boot > 0 then min (pos g5) boot else g5
  let bootDiv := if boot > 0 && jb j "bootDividendEquivalent" then g5b else 0
  -- § 453, § 453A (d), § 453 (e); an exchange for a private annuity is not an installment sale (Prop. Reg. § 1.1001-1 (j))
  let recv := ji j "installmentPrincipalReceived" (-1)
  let g6 := if recv ≥ 0 && g5b > 0 && d.proceeds > 0 && !jb j "relatedBuyerResold" && (!jb j "privateAnnuity" || pre 2006) then
      g5b * min d.proceeds (recv + (if pre 1988 then 0 else pos (ji j "pledgedLoanProceeds"))) / d.proceeds else g5b
  -- § 1400Z-2 (a), (b): deferral to 31 December 2026 (none for a 2026 sale); (c): 10-year basis election
  let g7 := if year == 2025 && g6 > 0 then g6 - min g6 (pos (ji j "qofReinvested")) else g6
  let g8 := if jb j "qualifiedOpportunityFund" && d.heldMonths ≥ 120 && g7 > 0 then 0 else g7
  -- § 1202: the limit is per taxpayer and issuer (`prior`: exclusions already taken this year)
  let pct := if jb j "qualifiedSmallBusinessStock" && g8 > 0 then qsbsPct (js j "acquired") d.acquiredYear d.heldMonths else 0
  let excl := pct * min g8 (qsbsCap (js j "acquired") d.acquiredYear d.cost (ji j "priorExclusionsSameIssuer" + prior)) / 100
  let g := g8 - excl - bootDiv
  -- ordinary parts: § 1276, § 1245, § 1260
  let md := if d.kind == .bonds then min (pos g) (pos (ji j "accruedMarketDiscount")) else 0
  let r1245 := if dep > 0 && !d.kind.isRealEstate then min (pos g - md) dep else 0
  let cot := if jb j "constructiveOwnershipTransaction" && longTerm then
      pos (pos g - md - r1245 - pos (ji j "underlyingLongTermGain")) else 0
  let ordinary := md + r1245 + cot
  let cap := g - ordinary
  let u := if dep > 0 && d.kind.isRealEstate && longTerm then min (pos cap) dep else 0
  if jb j "section1256Contract" && (d.kind == .listedShares || d.kind == .other) then
    { lt := cap - cap * 4 / 10, st := cap * 4 / 10, ordinary := ordinary, div := bootDiv, excl := excl }
  else if longTerm then { lt := cap, u1250 := u, ordinary := ordinary, div := bootDiv, excl := excl }
  else { st := cap, ordinary := ordinary, div := bootDiv, excl := excl }

/-- Every disposal, with the § 1202 limit shared by the disposals of one issuer by one taxpayer (spouses on a joint
return count as one, § 1202 (b) (3)). -/
def parts (year : Nat) (g : CanonGlobal) : List Part :=
  let married := g.household.married
  let law := max (Compare.Extra.lawYear g.raw) (Compare.Extra.lawYear g.household.raw)
  let step (acc : List Part × List (String × Int)) (dj : Disposal × Json) : List Part × List (String × Int) :=
    let (d, j) := dj
    let key := s!"{if married then 0 else d.person}|{js j "issuer"}"
    let used := ((acc.2.find? (·.1 == key)).map (·.2)).getD 0
    -- § 121 (b) (2) (A): $500,000 on a joint return (the federal model files a married couple jointly)
    let p := treat year d j used law (if married then 500000 else 250000)
    (acc.1 ++ [p], (key, used + p.excl) :: acc.2.filter (·.1 != key))
  ((g.disposals.zip (rawDisps g)).foldl step ([], [])).1

-- Level: Federal (central) | Years in force: 2025 and 2026
-- Held law: exchange/law/US/us_usc61_2024.html (USCODE-2024 Title 26, sha256=cacb490fcdcc1bc7a0679d236431a9af9ebc40da8c40f933e282c2153ee47686):
--   26 U.S.C. § 61(a)(8): "gross income means all income from whatever source derived, including ... (8) Annuities".
-- Held law: exchange/law/US/us_usc2024_72.html (USCODE-2024 Title 26, sha256=eec9d33e0296f7cce4ae0b344c7817593b118b29c63dc7561a5bfc76bdb5488b):
--   26 U.S.C. § 72(e)(2)(B)(i): "if received before the annuity starting date— (i) shall be included in gross income to the extent allocable to income on the contract".
-- Conditions: taxable nonqualified annuity earnings in top-level incomes[] [modelled]; basis exclusion ratio [not modelled: taxable income amount read]; § 72(q) penalty before age 59.5 [not modelled on top-level incomes[]].
def annuityIncomes (g : CanonGlobal) : Int :=
  match g.raw.getObjVal? TaxKernel.K.«incomes».name with
  | .ok (.arr arr) =>
      arr.foldl (fun acc e => if js e "kind" == "annuity" then acc + pos (ji e "amount") else acc) 0
  | _ => 0

def hasUntaxedIncome (g : CanonGlobal) : Bool :=
  match g.raw.getObjVal? TaxKernel.K.«incomes».name with
  | .ok (.arr arr) =>
      if arr.isEmpty then
        g.incomes.any fun i => i.kind != .interest && i.kind != .dividend && i.kind != .rent
      else
        arr.any fun e =>
          let k := js e "kind"
          k != "interest" && k != "dividend" && k != "rent" && k != "annuity"
  | _ => g.incomes.any fun i => i.kind != .interest && i.kind != .dividend && i.kind != .rent

/-! ### One route for an income stated twice (G-gfr2b-US, 2026-11-30; tax years 2025 and 2026)

26 U.S.C. § 61 (a): "gross income means all income from whatever source derived, including ... (4) Interest; (5) Rents;
... (7) Dividends; (8) Annuities": each item of income enters gross income once. The 1.x adapter (`Compare.parseCanon`,
both years' copies) adds the household's own `incomes` records of kinds `interest`, `dividend`, `rent` and `annuity`
(the last only when no `annuityIncome` key is given) to the household line the PIT is computed on, and this family
stacks the line's top-level `incomes` records on that PIT. A line stating the same records in both places had them in
the base twice (9,990 USD extra on 22,056 of dividends and 14,704 each of interest and rent with 73,520 of wages, 2026).
The top-level records are now stacked only beyond what the household's copy already brought into the line; a line with
records in one place only is computed as before. -/

/-- What the 1.x line already took from the household's own `incomes` records of a kind (the adapter's `sumIncomes`:
exact kind, amounts as given). -/
def lineTaken (g : CanonGlobal) (kind : String) : Int :=
  (TaxKernel.K.«incomes».arr g.household.raw).foldl (fun acc e => if js e "kind" == kind then acc + ji e "amount" else acc) 0

/-- The top-level amount of a kind, less what the household's copy already brought into the line. -/
def once (top taken : Int) : Int := if taken == 0 then top else pos (top - taken)

/-- `routedAdd` with interest, dividends and rent each counted once. -/
def routedOnce (g : CanonGlobal) : HouseholdAdd :=
  let r := routedAdd g
  { r with interest := once r.interest (lineTaken g "interest"), dividends := once r.dividends (lineTaken g "dividend"),
           rentalIncome := once r.rentalIncome (lineTaken g "rent") }

/-- Top-level annuity records, less the household's `annuity` records the adapter took (it takes them only when the
household gives no `annuityIncome`, `nonqualifiedAnnuityIncome` or `contractEarnings`). -/
def annuityOnce (g : CanonGlobal) : Int :=
  let h := g.household.raw
  once (annuityIncomes g)
    (if ji h "annuityIncome" (ji h "nonqualifiedAnnuityIncome" (ji h "contractEarnings")) == 0 then pos (lineTaken g "annuity") else 0)

def xAdd (year : Nat) (g : CanonGlobal) : List (String × Int) :=
  let ps := parts year g
  let r := routedOnce g
  [("capitalGains", isum (ps.map (·.lt))), ("shortTermGains", isum (ps.map (·.st))),
   ("unrecaptured1250Gain", isum (ps.map (·.u1250))),
   ("interest", r.interest + isum (ps.map (·.ordinary)) + annuityOnce g), ("dividends", r.dividends + isum (ps.map (·.div))),
   ("rentalIncome", r.rentalIncome)]

/-- The PIT with amounts added to the household line, less the PIT without them. -/
def stackX (pit : Canon → Int) (c : Canon) (kvs : List (String × Int)) : Int :=
  let r := kvs.foldl (fun (j : Json) (kv : String × Int) =>
    if kv.2 == 0 then j else j.setObjVal! kv.1 (Lean.toJson (Compare.Extra.gi j kv.1 + kv.2))) c.raw
  pit { c with raw := r } - pit c

def statute : String :=
  "26 U.S.C. §§ 1 (h), 1211 (b), 1222 (netting), 302, 356 (a) (2), 358 (h), 362 (e), 704 (c) (1) (C), 732, 752, 121 (b), 1014 (a), 1016 (a) (2), 1245, 1 (h) (6), 1031, 721, 351 (e), 453, 453A (d), 1400Z-2, 1202 (Pub. L. 119-21 § 70431), 1256, 1259, 1091, 1260, 1276"

def charges (pit : Canon → Int) (g : CanonGlobal) (kvs : List (String × Int)) (name : String) : List Charge :=
  let tot := isum (kvs.map fun kv => pos kv.2)
  if kvs.all (fun kv => kv.2 == 0) then [] else
  [charge .pit name tot id (fun _ => stackX pit g.household kvs) (event := "capital income") (statute := statute)]

def note : String :=
  "disposal attributes: gains and losses of all disposals netted (§§ 1211 (b), 1222); § 1202 limit per taxpayer and issuer (key issuer), the 28 % rate on the non-excluded part of a 50 % or 75 % exclusion and § 57 (a) (7) not applied; § 1260 interest charge and § 453A interest charge not computed; § 1400Z-2 basis increases for 5 and 7 years not applied; ordinary parts (§§ 1245, 1260, 1276) taxed as interest"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard qsbsPct "2015-03-01" 0 120 == 100
#guard qsbsPct "2009-06-01" 0 120 == 75
#guard qsbsPct "2015-03-01" 0 50 == 0
#guard qsbsPct "2025-08-01" 0 40 == 50
#guard qsbsCap "" 2015 100000 0 == 10000000
#guard qsbsCap "" 2015 3000000 0 == 30000000
#guard (treat 2025 { kind := .unlistedShares, proceeds := 12000000, cost := 100000, heldMonths := 120 }
  (Json.mkObj [("qualifiedSmallBusinessStock", Json.bool true), ("acquired", Json.str "2015-01-01")])).lt == 1900000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (treat 2025 { kind := .listedShares, proceeds := 1000, cost := 0, heldMonths := 2 }
  (Json.mkObj [("section1256Contract", Json.bool true)])).lt == 600
#guard (treat 2025 { kind := .realEstate, proceeds := 2000000, cost := 1000000, heldMonths := 120 }
  (Json.mkObj [("likeKindExchange", Json.bool true), ("bootReceived", Json.num 100000)])).lt == 100000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (treat 2025 { kind := .listedShares, proceeds := 50000, cost := 80000, heldMonths := 3 }
  (Json.mkObj [("replacementWithinDays", Json.num 5)])).st == 0
#guard (treat 2025 { kind := .other, proceeds := 50000, cost := 80000, heldMonths := 3 }
  (Json.mkObj [("replacementWithinDays", Json.num 5), ("assetClass", Json.str "digitalAsset")])).st == -30000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (treat 2025 { kind := .listedShares, proceeds := 900000, cost := 100000, heldMonths := 200 }
  (Json.mkObj [("valueAtDeath", Json.num 900000)])).lt == 0
#guard (treat 2026 { kind := .listedShares, proceeds := 500000, cost := 100000, heldMonths := 30 }
  (Json.mkObj [("qofReinvested", Json.num 400000)])).lt == 400000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (treat 2025 { kind := .listedShares, proceeds := 500000, cost := 100000, heldMonths := 30 }
  (Json.mkObj [("qofReinvested", Json.num 400000)])).lt == 0
#guard (treat 2025 { kind := .realEstate, proceeds := 1000000, cost := 600000, heldMonths := 120 }
  (Json.mkObj [("depreciationTaken", Json.num 200000)])).u1250 == 200000

private def gfrRec (k : String) (a : Int) : Json := Json.mkObj [("kind", Json.str k), ("amount", Lean.toJson a)]
private def gfrLine (inHh : Bool) : CanonGlobal :=
  { id := "g", household := { id := "g", raw := if inHh then Json.mkObj [("incomes", Json.arr #[gfrRec "dividend" 100, gfrRec "rent" 40])] else Json.null },
    incomes := [{ kind := .dividend, amount := 100 }, { kind := .rent, amount := 40 }, { kind := .interest, amount := 7 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (routedOnce (gfrLine true)).dividends == 0 && (routedOnce (gfrLine true)).rentalIncome == 0 && (routedOnce (gfrLine true)).interest == 7
#guard (routedOnce (gfrLine false)).dividends == 100 && (routedOnce (gfrLine false)).rentalIncome == 40

end UsGlobal.CapitalX
