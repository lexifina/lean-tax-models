import UkGlobal.Cover
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
import UkGlobal.ChargeIds

/-!
# United Kingdom: optional inputs, second part (2025-26 and 2026-27 keys)

Statute (legislation.gov.uk, text in force for each tax year):
* **Inheritance tax.** IHTA 1984 s. 3A (a potentially exempt transfer is chargeable if the donor dies within seven
  years), s. 7 (4) (tax on it reduced to 80/60/40/20 % when made 3-4, 4-5, 5-6, 6-7 years before death), s. 19
  (annual exemption £3,000), s. 20 (small gifts £250), s. 21 (normal expenditure out of income), Sch. 1 (nil-rate band
  £325,000 used by chargeable transfers of the seven years before, 40 %); s. 6 and s. 6A (from 6 April 2025 property
  outside the UK is excluded property unless the person is long-term resident, FA 2025 Sch. 13); s. 158 (6) (estate
  duty conventions: the 1956 India and 1957 Pakistan orders keep property outside the UK of a person domiciled there
  out of charge).
* **Stamp duty land tax.** FA 2003 s. 116 (7) (six or more dwellings in one transaction: non-residential rates),
  Sch. 6B (multiple dwellings relief, omitted by FA 2024 for transactions completed from 1 June 2024), Sch. 15
  para. 10 (transfer into a partnership: market value times 100 less the sum of the lower proportions), s. 48 (2) (a)
  (a security interest is not a chargeable interest), s. 75A (the scheme taxed as a notional transaction on the
  largest consideration given by any one person).
* **Stamp duty reserve tax.** FA 1986 s. 87 (0.5 % on an agreement to transfer chargeable securities), s. 99 (a
  contract for differences is not an agreement to transfer securities); Companies Act 2006 s. 641 (2A) (no reduction
  of capital in a scheme of arrangement to acquire all the shares: the takeover is a transfer, stamp duty 0.5 %, FA
  1999 Sch. 13 para. 3).
* **Non-domestic rates.** LGFA 1988 s. 66 (1A)-(2BA) and the Non-Domestic Rating (Definition of Domestic Property)
  (England) Order 2023 (self-catering accommodation available 140 days and let 70 days is non-domestic), s. 43 (4B)
  and SI 2017/102 (small business rate relief: 100 % up to rateable value £12,000, tapering to nil at £15,000),
  s. 45 and the Non-Domestic Rating (Unoccupied Property) (England) Regulations 2008 reg. 4 (no rates for the first
  3 months of a vacancy, 6 for qualifying industrial hereditaments; a vacancy restarts after 6 weeks' occupation).
* **VAT.** VATA 1994 s. 43 (1) (a) (supplies between members of a VAT group disregarded), Sch. 9 Group 10 item 3 and
  Group 6 (sport and education by an eligible body exempt), Sch. 6 para. 1 (open market value directed on supplies
  to a connected person who cannot recover all input tax), VAT (Place of Supply of Services) Order 1992 art. 17
  (hire of means of transport used and enjoyed outside the UK).
* **Employers.** NICA 2014 ss. 1-2 (employment allowance £10,500; one company of a connected group; not where the only
  employee paid above the secondary threshold is a director); CTA 2009 s. 1290 (employee benefit contributions
  deductible only for benefits taxed within nine months), s. 46 (profits under GAAP: a provision only if GAAP allows).
* **Employment income.** ITEPA 2003 Part 7A (ss. 554A-554Z: a sum lent by a third person in connection with the
  employment is employment income; Class 1 contributions, SI 2001/1004 reg. 22B), s. 62 and Part 7 (securities
  acquired for less than market value), s. 62 (2) (a payment of the employee's own liability is earnings),
  ss. 346-350 and ITA 2007 s. 128 (employment losses against general income), ITA 2007 s. 24A (cap: £50,000 or 25 % of
  adjusted total income), ss. 131-151 (losses on subscribed shares in a qualifying trading company), ss. 809ZH-809ZR
  (tainted charity donations: no Gift Aid relief); ITTOIA 2005 Part 4 Ch. 8 (profit on a deeply discounted security
  is savings income; no relief for a loss); ss. 272A, 274A (finance costs of residential lets: basic-rate credit);
  FA 2025 Sch. 5 (furnished holiday lettings regime repealed from 6 April 2025); FA 2004 ss. 208-210 (unauthorised
  payments 40 %, surcharge 15 %), ss. 244A-244B (overseas transfer charge 25 % unless the member is resident in the
  scheme's country).
-/

namespace UkGlobal.Cover
open TaxKernel TaxKernel.Global Lean

def rawList (g : CanonGlobal) (k : String) : List Json := arr g.raw k
def coJ (g : CanonGlobal) : Json := jv g.raw TaxKernel.K.«company».name

/-! ## Inheritance tax on gifts and on property outside the UK -/
def giftKeys : List String := ["yearsBeforeDeath", "outOfIncome"]
def estateKeys : List String := ["nonUkSitusValue", "deceasedLongTermResident", "deceasedTreatyDomicile"]

def taperBp (yrs : Int) : Int :=
  if yrs ≤ 3 then 10000 else if yrs ≤ 4 then 8000 else if yrs ≤ 5 then 6000 else if yrs ≤ 6 then 4000 else 2000

def giftCharges (g : CanonGlobal) : List Charge :=
  let ts := (g.transfers.zipIdx.map (fun (t, i) => (t, (rawList g "transfers").getD i Json.null, i))).filter
    (fun (t, r, _) => t.kind == .gift && anyKey r giftKeys)
  ts.map fun (t, r, i) =>
    let yrs := TaxKernel.K.«yearsBeforeDeath».int r
    let dies := TaxKernel.K.«yearsBeforeDeath».has r && yrs ≤ 7
    let v := pos t.value
    let afterExempt :=
      if TaxKernel.K.«outOfIncome».bool r || t.relation == .spouse || t.relation == .charity || v ≤ 250 then 0
      else pos (v - (if TaxKernel.K.«annualExemptionUsed».bool r then 0 else 3000))
    let priorUsed := isum ((t.prior.filter (fun (_, y) => y ≤ 7)).map (fun (x, _) => pos x))
    let taxable := pos (afterExempt - pos (325000 - priorUsed))
    let tax := if dies then bp (bp taxable 4000) (taperBp yrs) else 0
    flatCharge .estate "Inheritance tax on a gift (death within seven years)" tax (base := v)
      (event := s!"transfer {i + 1}")
      (statute := "IHTA 1984 ss. 3A, 7 (4), 19, 20, 21, Sch. 1 (£325,000, 40 %)")

/-- Inheritances: value less property outside the UK that is excluded. -/
def excludedPart (r : Json) : Int :=
  let non := pos (TaxKernel.K.«nonUkSitusValue».int r)
  let treaty := TaxKernel.K.«deceasedTreatyDomicile».str r == "IN" || TaxKernel.K.«deceasedTreatyDomicile».str r == "PK"
  if non > 0 && (treaty || (TaxKernel.K.«deceasedLongTermResident».has r && !TaxKernel.K.«deceasedLongTermResident».bool r)) then non else 0

def estateOverride (g : CanonGlobal) : Bool := (rawList g "transfers").any (fun r => anyKey r estateKeys)
def estateG (g : CanonGlobal) : CanonGlobal :=
  let rs := rawList g "transfers"
  { g with transfers := g.transfers.zipIdx.map (fun (t, i) =>
      let r := rs.getD i Json.null
      if t.kind == .inheritance then { t with value := pos (t.value - excludedPart r) } else t) }

/-! ## Stamp duty land tax and stamp duty reserve tax -/
def sdltKeys : List String := ["dwellings", "multipleDwellingsRelief", "partnershipSlpBp", "securityInterestOnly",
  "largestSchemeConsideration", "pre2013SubSaleRule", "pre2024MultipleDwellingsRule", "linkedTransactions", "linkId"]
def shareKeys : List String := ["securityMarket", "contractForDifference", "cancellationScheme"]

/-- concept `lawAsOf` (CXX): the date whose law applies, read on the line, the household or the company (absent: the law of the tax year) -/
def lawAsOf (g : CanonGlobal) : String :=
  TaxKernel.K.«lawAsOf».str g.raw (TaxKernel.K.«lawAsOf».str g.household.raw (TaxKernel.K.«lawAsOf».str (g.raw.getObjValD TaxKernel.K.«company».name) "9999-12-31"))
def lawBeforeD (g : CanonGlobal) (d : String) : Bool := decide (lawAsOf g < d)
/-- a record carries the line's `lawAsOf` (only when the line gives one) -/
def withLaw (g : CanonGlobal) (r : Json) : Json :=
  if lawAsOf g == "9999-12-31" then r else match r with | .obj _ => r.setObjVal! TaxKernel.K.«lawAsOf».name (Json.str (lawAsOf g)) | _ => r
def recBefore (r : Json) (x : String) : Bool := decide (TaxKernel.K.«lawAsOf».str r "9999-12-31" < x)
def purchasesX (g : CanonGlobal) : List (Purchase × Json) :=
  let rs := rawList g "purchases"
  g.purchases.zipIdx.map (fun (p, i) => (p, withLaw g (rs.getD i Json.null)))

def sdltOverride (g : CanonGlobal) : Bool := (purchasesX g).any (fun (_, r) => anyKey r sdltKeys)

def sdltP (p : Purchase) (r : Json) : List Purchase :=
  if TaxKernel.K.«securityInterestOnly».bool r then [] else
  let mv := if TaxKernel.K.«marketValue».has r then TaxKernel.K.«marketValue».int r else p.price
  let price0 := if TaxKernel.K.«partnershipSlpBp».has r then bp mv (10000 - min 10000 (pos (TaxKernel.K.«partnershipSlpBp».int r))) else p.price
  let price := if TaxKernel.K.«largestSchemeConsideration».has r && !(TaxKernel.K.«pre2013SubSaleRule».bool r || recBefore r "2013-07-17") then max price0 (TaxKernel.K.«largestSchemeConsideration».int r) else price0
  let p1 := { p with price := price }
  let n := TaxKernel.K.«dwellings».int r
  if TaxKernel.K.«multipleDwellingsRelief».bool r && (TaxKernel.K.«pre2024MultipleDwellingsRule».bool r || recBefore r "2024-06-01") && n ≥ 2 && p.kind == .home then
    (List.range n.toNat).map (fun _ => { p1 with price := price / n }) else
  if TaxKernel.K.«dwellings».int r ≥ 6 && p.kind == .home then [{ p1 with kind := .realEstate, additionalHome := false, firstHome := false }]
  else [p1]

/-- model review, 2 Dec 2026 (key request UK purchases[].linkedTransactions; X-34ad2f95). FA 2003 s. 108 (1): transactions
are linked «if they form part of a single scheme, arrangement or series of transactions between the same vendor and
purchaser»; s. 55 (4): the tax on each is the tax on «the total of the chargeable consideration for all those
transactions» multiplied by its own share of that total, so together they bear the tax on the total. LBTT(S)A 2013
s. 57 and LTTA 2017 s. 8 (5) have the same rule. A purchase record with `linkedTransactions` true (one group) or
with a `linkId` (one group per id) is charged with the others of its group as one purchase of their total price,
with the kind, region and flags of the first record. -/
def linkKey (r : Json) : String := if TaxKernel.K.«linkedTransactions».bool r then "linked" else TaxKernel.K.«linkId».str r

def sdltG (g : CanonGlobal) : CanonGlobal :=
  let ps : List (Purchase × String) := (purchasesX g).flatMap (fun (p, r) => (sdltP p r).map (fun q => (q, linkKey r)))
  let keys := ((ps.map (·.2)).filter (· != "")).eraseDups
  let merged : List Purchase := keys.filterMap fun k =>
    match ps.filter (·.2 == k) with
    | [] => none
    | (p, _) :: rest => some { p with price := p.price + (rest.map (·.1.price)).foldl (· + ·) 0 }
  { g with purchases := (ps.filter (·.2 == "")).map (·.1) ++ merged }

/-- Scotland, both 2025 and 2026: SSI 2015/126 Sch. Table B, as amended by SSI 2018/372 art. 2:
"Not more than £150,000" 0%; "More than £150,000 but not more than £250,000" 1%; "More than £250,000" 5%. -/
def lbttNonResidentialSched : Schedule := Schedule.ofList [(0, 0), (150000, 100), (250000, 500)]

-- provenance: property (well-formedness of the parameter record)
theorem lbttNonResidentialSched_valid : TaxKernel.Schedule.wf lbttNonResidentialSched = true := by decide

/-- Wales, both 2025 and 2026: WSI 2018/128 Sch. Table 3, as substituted by WSI 2020/1618 reg. 6(3):
"Not more than £225,000" 0%; "More than £225,000 but not more than £250,000" 1%;
"More than £250,000 but not more than £1,000,000" 5%; "More than £1,000,000" 6%. -/
def lttNonResidentialSched : Schedule := Schedule.ofList [(0, 0), (225000, 100), (250000, 500), (1000000, 600)]

-- provenance: property (well-formedness of the parameter record)
theorem lttNonResidentialSched_valid : TaxKernel.Schedule.wf lttNonResidentialSched = true := by decide

/-- LBTT(S) Act 2013 s. 59(8) and LTT Act 2017 s. 72(9): six or more dwellings in a single purchase
of a major interest are treated as non-residential. One purchase row represents one outright transfer;
the dwelling count is supplied by the caller and lease rent and relief claims are not calculated here. -/
def devolvedMultiDwellingCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2025 && g.year != 2026 then [] else
  (purchasesX g).zipIdx.filterMap fun ((p, r), i) =>
    let scotland := UkGlobal.Property.UkNation.ofPurchase p.region == .scotland
    let wales := UkGlobal.Property.UkNation.ofPurchase p.region == .wales
    if !(scotland || wales) || p.kind != .home || TaxKernel.K.«dwellings».int r < 6 ||
        TaxKernel.K.«securityInterestOnly».bool r || TaxKernel.K.«multipleDwellingsRelief».bool r ||
        anyKey r [TaxKernel.K.«partnershipSlpBp».name, TaxKernel.K.«largestSchemeConsideration».name] then none else
    let sched := if scotland then lbttNonResidentialSched else lttNonResidentialSched
    some (charge .transactions (if scotland then "Land and buildings transaction tax" else "Land transaction tax")
      p.price id (fun v => sched.tax {} (pos v)) (event := s!"purchase {i + 1}") (level := .state)
      (statute := if scotland then "LBTT(S) Act 2013 s. 59(8); SSI 2015/126 Sch. Table B as amended by SSI 2018/372 art. 2"
        else "LTT Act 2017 s. 72(9); WSI 2018/128 Sch. Table 3 as substituted by WSI 2020/1618 reg. 6(3)"))

def sdrtCharges (g : CanonGlobal) : List Charge :=
  ((purchasesX g).zipIdx.filter (fun ((p, r), _) =>
      p.kind == .listedShares || p.kind == .unlistedShares)).map fun ((p, r), i) =>
    let exempt := TaxKernel.K.«contractForDifference».bool r || TaxKernel.K.«securityMarket».str r == "overseas" || (TaxKernel.K.«cancellationScheme».bool r && (TaxKernel.K.«pre2015CancellationRule».bool r || recBefore r "2015-03-04"))
    -- an instrument transferring unlisted shares: stamp duty 0.5 % rounded up to a multiple of £5, none on £1,000 or
    -- less (FA 1999 Sch. 13 paras. 1 (3A), 3); listed shares (paperless): SDRT 0.5 % (FA 1986 s. 87)
    let due := if exempt then 0 else if TaxKernel.K.«cancellationScheme».bool r then ((bp p.price 50 + 4) / 5) * 5
      else if p.kind == .unlistedShares then (if p.price ≤ 1000 then 0 else ((bp p.price 50 + 4) / 5) * 5) else bp p.price 50
    flatCharge .transactions "Stamp duty / stamp duty reserve tax on shares" due (base := p.price) (event := s!"purchase {i + 1}")
      (statute := "FA 1986 ss. 87, 99 (0.5 %; none on a contract for differences); FA 1999 Sch. 13 para. 3; Companies Act 2006 s. 641 (2A)")

/-! ## Non-domestic rates -/
def rateKeys : List String := ["holidayLetDaysAvailable", "unoccupiedMonths", "smallBusinessRateRelief"]
def assetsX (g : CanonGlobal) : List (Asset × Json) :=
  let rs := rawList g "assets"
  g.assets.zipIdx.map (fun (a, i) => (a, rs.getD i Json.null))
def ratesOverride (g : CanonGlobal) : Bool := (assetsX g).any (fun (_, r) => anyKey r rateKeys)

def holidayLet (r : Json) : Bool := TaxKernel.K.«holidayLetDaysAvailable».int r ≥ 140 && TaxKernel.K.«holidayLetDaysLet».int r ≥ 70

def sbrrBp (rv : Int) : Int := if rv ≤ 12000 then 10000 else if rv ≥ 15000 then 0 else (15000 - rv) * 10000 / 3000

/-- Payable share of a year's rates, bp. -/
def payableBp (r : Json) (rv : Int) : Int :=
  let occ := pos (12 - min 12 (pos (TaxKernel.K.«unoccupiedMonths».int r)))
  let reliefM := if TaxKernel.K.«industrial».bool r then 6 else 3
  let vac := 1 + pos (TaxKernel.K.«reoccupationsOfSixWeeks».int r)
  let unoccPay := pos (pos (TaxKernel.K.«unoccupiedMonths».int r) - reliefM * vac)
  let occBp := if TaxKernel.K.«smallBusinessRateRelief».bool r then occ * (10000 - sbrrBp rv) / 12 else occ * 10000 / 12
  occBp + unoccPay * 10000 / 12

def ratesCharges (f : Family) (args : List String) (g : CanonGlobal) (prev : List Charge) : List Charge :=
  let xs := assetsX g
  let keep := (xs.filter (fun (_, r) => !(g.entity != .company && holidayLet r))).map (·.1)
  let base := f.run args { g with assets := keep } prev
  let base' := if g.entity == .company then
      base.map (fun c =>
        match (xs.zipIdx.find? (fun ((a, r), i) => c.event == s!"asset {i + 1}" && anyKey r rateKeys && a.kind == .realEstate)) with
        | some ((a, r), _) =>
            let d := bp c.due (payableBp r a.annualValue)
            { c with gross := d, due := d, credit := 0, statute := c.statute ++ "; LGFA 1988 ss. 43 (4B), 45; SI 2017/102; SI 2008/386 reg. 4" }
        | none => c)
    else base
  let lets := if g.entity == .company then [] else
    (xs.zipIdx.filter (fun ((_, r), _) => holidayLet r)).flatMap fun ((a, r), i) =>
      let co : CanonGlobal :=
        { g with entity := .company, assets := [{ a with kind := .realEstate }], raw := Json.null, household := { g.household with raw := Json.null } }
      (f.run args co []).map fun c =>
        let d := bp c.due (payableBp r a.annualValue)
        { c with event := s!"asset {i + 1}", onDisposal := false, gross := d, due := d, credit := 0,
                 statute := c.statute ++ "; LGFA 1988 s. 66 and the Non-Domestic Rating (Definition of Domestic Property) (England) Order 2023 (140 / 70 days); s. 43 (4B), SI 2017/102 small business rate relief" }
  base' ++ lets

/-! ## VAT -/
def saleKeys : List String := ["toGroupMember", "eligibleBodyExempt", "openMarketValue", "useOutsideUkBp", "taxPointDate", "datedRate"]

/-! ## VAT at the rate in force at the tax point (VATA 1994 s. 2 as amended; s. 6 (4); FA 2010 Sch. 2)

The standard rate was 17,5 %, 15 % from 1 December 2008 (VAT (Change of Rate) Order 2008, SI 2008/3020), 17,5 % again
from 1 January 2010, 20 % from 4 January 2011 (F(No. 2)A 2010 s. 3). A payment or invoice before the basic tax point
creates the tax point (s. 6 (4)), so the supply bears the rate in force then. FA 2010 Sch. 2 (anti-forestalling): a
supplementary charge of the difference when the tax point falls before 4 January 2011, the basic tax point on or
after it, the customer cannot recover all its input tax, and the parties are connected or the supply exceeds
£100,000. The date is the sale's `taxPointDate`, else the line's `lawDate` or `date`. -/
def rateAt (d : String) : Int :=
  if decide (d < "2008-12-01") then 1750 else if decide (d < "2010-01-01") then 1500
  else if decide (d < "2011-01-04") then 1750 else 2000
def datedSale (r : Json) : Bool := TaxKernel.K.«taxPointDate».has r || TaxKernel.K.«datedRate».bool r
def datedVat (g : CanonGlobal) : List Charge :=
  let rs := (TaxKernel.K.«sales».arr (coJ g)).toList
  let lineDate := if lawAsOf g != "9999-12-31" then lawAsOf g else if TaxKernel.K.«lawDate».has g.raw then TaxKernel.K.«lawDate».str g.raw else TaxKernel.K.«date».str g.raw
  (g.company.sales.zipIdx.filter (fun (_, i) => datedSale (rs.getD i Json.null))).map fun (s, i) =>
    let r := rs.getD i Json.null
    let d := if TaxKernel.K.«taxPointDate».has r then TaxKernel.K.«taxPointDate».str r else lineDate
    let rate := rateAt d
    let basic := if TaxKernel.K.«basicTaxPointDate».has r then TaxKernel.K.«basicTaxPointDate».str r else d
    let forestall := !TaxKernel.K.«pre2010AntiForestallingRule».bool r && decide (d < "2011-01-04") && !decide (basic < "2011-01-04")
      && TaxKernel.K.«recipientNotFullyTaxable».bool r && (TaxKernel.K.«toConnectedPerson».bool r || s.net > 100000)
    let vat := if s.exported then 0 else bp s.net rate
    let sup := if forestall && !s.exported then bp s.net (2000 - rate) else 0
    flatCharge .vat "Value added tax (rate at the tax point)" (vat + sup) (base := s.net) (event := s!"sale {i + 1}") (bearer := .consumer)
      (statute := s!"VATA 1994 s. 2 (rate {rate / 100}.{rate % 100 / 10} % at {d}), s. 6 (4); FA 2010 Sch. 2 (supplementary charge {sup})")
def salesX (g : CanonGlobal) : List (Supply × Json) :=
  let rs := (TaxKernel.K.«sales».arr (coJ g)).toList
  g.company.sales.zipIdx.map (fun (s, i) => (s, rs.getD i Json.null))
def lvcr (r : Json) : Bool := (TaxKernel.K.«pre2021LowValueConsignmentRule».bool r || (recBefore r "2021-01-01" && TaxKernel.K.«imported».bool r)) && TaxKernel.K.«amount».int r ≤ 15
/-- Goods bought abroad for own use and brought in within the travellers' allowances (The Travellers' Allowances Order
1994 as amended by SI 2020/1412: 200 cigarettes, 42 l beer, 18 l still wine, 4 l spirits), and fuel in a vehicle's
normal tank, bear no UK VAT or duty; above the allowance the whole line is charged. -/
def ownUseAbroad (r : Json) : Bool :=
  TaxKernel.K.«boughtAbroadIn».has r &&
    (let q := TaxKernel.K.«quantity».int r
     let gd := TaxKernel.K.«good».str r
     if gd == "cigarettes" then q ≤ 200000 else if gd == "beer" then q ≤ 42000 else if gd == "wine" then q ≤ 18000
     else if gd == "spirits" then q ≤ 4000 else if gd == "petrol" || gd == "diesel" then TaxKernel.K.«inVehicleTank».bool r else false)
def vatOverride (g : CanonGlobal) : Bool :=
  (g.entity == .company && (salesX g).any (fun (_, r) => anyKey r saleKeys)) || ((TaxKernel.K.«consumption».arr g.raw).toList).any (fun r => lvcr (withLaw g r) || ownUseAbroad r)

def saleX (s : Supply) (r : Json) : List Supply :=
  if TaxKernel.K.«toGroupMember».bool r then []
  else
    let s1 := if TaxKernel.K.«eligibleBodyExempt».bool r then { s with good := .education } else s
    let s2 := if TaxKernel.K.«valuationDirection».bool r && TaxKernel.K.«openMarketValue».has r then { s1 with net := max s1.net (TaxKernel.K.«openMarketValue».int r) } else s1
    let outBp := min 10000 (pos (TaxKernel.K.«useOutsideUkBp».int r))
    if outBp > 0 then [{ s2 with net := bp s2.net (10000 - outBp) }, { s2 with net := bp s2.net outBp, exported := true }]
    else [s2]

def vatG (g : CanonGlobal) : CanonGlobal :=
  let rs := (TaxKernel.K.«consumption».arr g.raw).toList
  { g with company := { g.company with sales := ((salesX g).filter (fun (_, r) => !datedSale r)).flatMap (fun (s, r) => saleX s r) },
           consumption := (g.consumption.zipIdx.filter (fun (_, i) => !lvcr (withLaw g (rs.getD i Json.null)) && !ownUseAbroad (rs.getD i Json.null))).map (·.1) }

/-! ## Employers: employment allowance; corporation tax add-backs -/
def eaKeys : List String := ["employmentAllowanceClaim"]
def eaCharges (g : CanonGlobal) (prev : List Charge) : List Charge :=
  let j := coJ g
  if g.entity != .company || !TaxKernel.K.«employmentAllowanceClaim».has j then [] else
  -- L057 (reviewer D13): the employer NIC on the payroll by its typed id (Social.companyCharges, the only maker of a
  -- 2200 charge with event "payroll"), not by the event text
  let nic := isum ((prev.filter (fun c => c.oecd == .sscEmployer && c.isId UkGlobal.ChargeIds.EmployerPayrollContribution)).map (·.due))
  let ok := TaxKernel.K.«employmentAllowanceClaim».bool j && !TaxKernel.K.«connectedCompanyClaims».bool j && !TaxKernel.K.«soleEmployeeDirector».bool j
  let ea := if ok then min 10500 (pos nic) else 0
  [charge .sscEmployer "Employment allowance" nic id (fun _ => 0) (credit := ea) (refundable := true) (event := "payroll")
     (level := .social) (statute := "NICA 2014 ss. 1-2 (£10,500 a year; one company of a connected group; not a director as the only employee above the secondary threshold)")]

def ctKeys : List String := ["employeeBenefitContribution", "provisionForFines"]
def ctAddBack (g : CanonGlobal) : Int :=
  let j := coJ g
  let ebc := pos (pos (TaxKernel.K.«employeeBenefitContribution».int j) - pos (TaxKernel.K.«benefitsTaxedWithinNineMonths».int j))
  let prov := if TaxKernel.K.«provisionForFines».has j && !TaxKernel.K.«provisionMeetsGaap».bool j then pos (TaxKernel.K.«provisionForFines».int j) else 0
  ebc + prov
def ctOverride (g : CanonGlobal) : Bool := g.entity == .company && anyKey (coJ g) ctKeys
def ctG (g : CanonGlobal) : CanonGlobal :=
  { g with company := { g.company with addBacks := g.company.addBacks + ctAddBack g } }

/-! ## Employment income, losses, reliefs (household) -/
def empKeys : List String := ["thirdPartyEmploymentSum", "agentFeePaidByEmployer", "employmentSecuritiesValue",
  "employmentLoss", "unauthorisedPensionPayment", "overseasPensionTransfer"]

def addWages (h : Json) (i : Nat) (x : Int) : Json := mapAdults h (fun k a => if k == i then TaxKernel.K.«wages».addInt a x else a)

/-- ITA 2007 s. 24A(5)-(6): Step 2 deduction cap is the greater of £50,000 and 25 % of adjusted total income
(including ITEPA 2003 ss. 120, 149, 154(1), 155(1B)(b), 160(1), 161(b) car/van/fuel cash equivalents treated as earnings). -/
def lossCap (pj : Json) (i : Nat) : Int := max 50000 (bp (TaxKernel.K.«totalIncome».int (person pj i)) 2500)

/-- ITA 2007 ss. 23 Step 2, 24(1)(a), 25(2), 128, 129: deduct a capped Step 2 general-income loss from adult `i`'s
non-savings income (`pension`, preserving `wages` for Class 1 NICs and FA 2004 s. 189(2) relevant UK earnings) and,
for a single-adult household where the loss exceeds non-savings income, from savings then dividend income. -/
def applyStep2Loss (h : Json) (i : Nat) (loss : Int) : Json :=
  if loss ≤ 0 then h else
  let as := (TaxKernel.K.«adults».arr h).toList
  let a := as.getD i Json.null
  let propShare := if as.length ≤ 1 then pos (TaxKernel.K.«rentalIncome».int h) else 0
  let nsAvail := pos (TaxKernel.K.«wages».int a + TaxKernel.K.«selfEmployment».int a + TaxKernel.K.«pension».int a + propShare)
  let dNs := min loss nsAvail
  let h1 := addPension h i (-dNs)
  let rem1 := loss - dNs
  if rem1 ≤ 0 || as.length > 1 then h1 else
  let dSav := min rem1 (pos (TaxKernel.K.«interest».int h1))
  let h2 := TaxKernel.K.«interest».addInt h1 (-dSav)
  let rem2 := rem1 - dSav
  let dDiv := min rem2 (pos (TaxKernel.K.«dividends».int h2))
  TaxKernel.K.«dividends».addInt h2 (-dDiv)

/-- Stack Part 7A / ERS employment earnings and ITA 2007 ss. 128-129 Step 2 employment loss relief sequentially on
`h0` (which already carries ITEPA 2003 ss. 120-164 car/van/fuel benefits, arising foreign income, Carer's Allowance
and taxable PCLS from `Cover.hAfterOptionalIncome`), so combined benefits and losses across one or two adults telescope
exact ITA 2007 s. 23 Steps 1-7 liabilities without independent-baseline drift. -/
def empStep (Y : Yr) (args : List String) (h0 : Json) : Json × List Charge :=
  let xs := ((TaxKernel.K.«adults».arr h0).toList).zipIdx.filter (fun (a, _) => anyKey a empKeys)
  if xs.isEmpty then (h0, []) else
  xs.foldl (fun (accH, accCs) (a, i) =>
    let ev := s!"adult {i + 1}"
    let w := TaxKernel.K.«wages».int a
    let earn := (if TaxKernel.K.«pre2011ThirdPartyRule».bool a then 0 else pos (TaxKernel.K.«thirdPartyEmploymentSum».int a)) + bp (pos (TaxKernel.K.«agentFeePaidByEmployer».int a)) (TaxKernel.K.«agentFeeEmployeeShareBp».int a)
    let erNic := UkGlobal.Social.c0.amount (w + earn) - UkGlobal.Social.c0.amount w
    -- ITEPA 2003 ss. 681B-681D: the charge rises with adjusted net income (ITA 2007 s. 58), which includes this
    -- employment income
    let hicbcRow := fun (hPrev hNext : Json) (base : Int) =>
      let d := num (jv (Y.pit args hNext) TaxKernel.K.«detail».name) "hicbc" - num (jv (Y.pit args hPrev) TaxKernel.K.«detail».name) "hicbc"
      if d == 0 then [] else
        [flatCharge .pit "High income child benefit charge on that income" d (base := base) (event := ev)
          (statute := "ITEPA 2003 ss. 681B-681D; ITA 2007 s. 58 (adjusted net income includes the employment income)")]
    let (accH1, c1) := if earn = 0 then (accH, []) else
      let h1 := addWages accH i earn
      let pj0 := Y.pit args accH
      let pj1 := Y.pit args h1
      (h1, hicbcRow accH h1 earn ++
        [flatCharge .pit "Income tax on employment income from third-party loans and payments" (dIt Y.pit args accH h1) (base := earn) (event := ev)
           (statute := "ITEPA 2003 Part 7A (ss. 554A, 554Z2), s. 62 (2)"),
         flatCharge .sscEmployee "Class 1 primary on that income" (TaxKernel.K.«employeeSocial».int pj1 - TaxKernel.K.«employeeSocial».int pj0) (base := earn)
           (event := ev) (level := .social) (statute := "SSCBA 1992 ss. 6, 8; SI 2001/1004 reg. 22B"),
         flatCharge .sscEmployer "Class 1 secondary on that income" erNic (base := earn) (event := ev) (level := .social) (bearer := .employer)
           (statute := "SSCBA 1992 s. 9 (15 %)")])
    let ers := pos (TaxKernel.K.«employmentSecuritiesValue».int a - TaxKernel.K.«employmentSecuritiesPaid».int a)
    let (accH2, c2) := if !TaxKernel.K.«employmentSecuritiesValue».has a then (accH1, []) else
      let h2 := addPension accH1 i ers
      (h2, [flatCharge .pit "Income tax on securities acquired below market value" (dIt Y.pit args accH1 h2) (base := ers) (event := ev)
              (statute := "ITEPA 2003 s. 62, Part 7 (market value at acquisition less the amount paid)")] ++ hicbcRow accH1 h2 ers)
    let (accH3, c3) := if !TaxKernel.K.«employmentLoss».has a then (accH2, []) else
      let pj2 := Y.pit args accH2
      let loss := min (pos (TaxKernel.K.«employmentLoss».int a)) (lossCap pj2 i)
      let h3 := applyStep2Loss accH2 i loss
      (h3, [flatCharge .pit "Employment loss relief against general income" (dIt Y.pit args accH2 h3) (base := TaxKernel.K.«employmentLoss».int a)
              (event := ev) (statute := "ITEPA 2003 ss. 346-350; ITA 2007 ss. 23, 24A(5)-(6), 128, 129 (cap £50,000 or 25 % of adjusted total income including BIK earnings)")])
    let up := pos (TaxKernel.K.«unauthorisedPensionPayment».int a)
    let fund := TaxKernel.K.«pensionFundValue».int a
    let c4 := if up = 0 then [] else
      [flatCharge .pit "Unauthorised payments charge" (bp up 4000 + (if fund > 0 && up * 4 ≥ fund then bp up 1500 else 0)) (base := up) (event := ev)
         (statute := "FA 2004 ss. 208-210 (40 %; surcharge 15 % at 25 % of the fund)")]
    let ot := pos (TaxKernel.K.«overseasPensionTransfer».int a)
    let res := if TaxKernel.K.«residenceCountry».has a then TaxKernel.K.«residenceCountry».str a else "GB"
    let c5 := if ot = 0 then [] else
      [flatCharge .pit "Overseas transfer charge" (if TaxKernel.K.«transferSchemeCountry».str a == res then 0 else bp ot 2500) (base := ot) (event := ev)
         (statute := "FA 2004 ss. 244A-244B (25 %; excluded when the member is resident in the scheme's country)")]
    (accH3, accCs ++ c1 ++ c2 ++ c3 ++ c4 ++ c5)) (h0, [])

def empCharges (Y : Yr) (args : List String) (g : CanonGlobal) : List Charge :=
  if !((adults g).any (fun a => anyKey a empKeys)) then []
  else (empStep Y args (hAfterOptionalIncome Y args (hh g))).2

def hhKeys : List String := ["charitableTainted", "residentialFinanceCosts"]
def hhStep (Y : Yr) (args : List String) (h0 : Json) : Json × List Charge :=
  if !anyKey h0 hhKeys then (h0, []) else
  let (h1, c1) := if TaxKernel.K.«charitableTainted».bool h0 then
      let hNext := TaxKernel.K.«charitable».setInt h0 0
      (hNext, [flatCharge .pit "Gift Aid relief withdrawn (tainted donation)" (dIt Y.pit args h0 hNext)
                 (base := TaxKernel.K.«charitable».int h0) (statute := "ITA 2007 ss. 809ZH-809ZR")])
    else (h0, [])
  let (h2, c2) := if TaxKernel.K.«residentialFinanceCosts».has h1 && !(TaxKernel.K.«furnishedHolidayLet».bool h1 && TaxKernel.K.«pre2025HolidayLetRegime».bool h1) then
      let fc := pos (TaxKernel.K.«residentialFinanceCosts».int h1)
      let hNext := TaxKernel.K.«rentalIncome».addInt h1 fc
      let added := dIt Y.pit args h1 hNext
      let credit := bp (min fc (pos (TaxKernel.K.«rentalIncome».int h1) + fc)) 2000
      (hNext, [charge .pit "Income tax: residential finance costs restricted" fc id (fun _ => added) (credit := credit)
                 (statute := "ITTOIA 2005 ss. 272A, 274A-274C (basic-rate credit); FA 2025 Sch. 5 (no furnished holiday lettings regime from 6 April 2025)")])
    else (h1, [])
  (h2, c1 ++ c2)

def hhCharges (Y : Yr) (args : List String) (g : CanonGlobal) : List Charge :=
  if !anyKey (hh g) hhKeys then [] else
  let h1 := if (adults g).any (fun a => anyKey a empKeys) then (empStep Y args (hAfterOptionalIncome Y args (hh g))).1
            else hAfterOptionalIncome Y args (hh g)
  (hhStep Y args h1).2

/-! ## Capital gains: shares, securities -/
def dispKeys2 : List String := ["shareLossReliefClaim", "deeplyDiscountedSecurity"]

def lossIncomeStep (Y : Yr) (args : List String) (g : CanonGlobal) (h : Json) : Json × List Charge :=
  let ds := rawDisposals g
  if !(ds.any (fun (_, r) => anyKey r dispKeys2)) then (h, []) else
  let pj := Y.pit args h
  let sl := isum ((ds.filter (fun (d, r) => TaxKernel.K.«shareLossReliefClaim».bool r && d.kind == .unlistedShares)).map (fun (d, _) => pos (-d.gain)))
  let dds := ds.filter (fun (_, r) => TaxKernel.K.«deeplyDiscountedSecurity».bool r)
  let ddsProfit := isum (dds.map (fun (d, _) => pos d.gain))
  let (hAfterSl, cSl) := if sl > 0 then
     let r := min sl (lossCap pj 0)
     let hSl := applyStep2Loss h 0 r
     (hSl, [flatCharge .pit "Share loss relief against income" (dIt Y.pit args h hSl) (base := sl)
              (event := "disposals") (onDisposal := true) (statute := "ITA 2007 ss. 131-151, 24A")])
   else (h, [])
  let hAfterDds := if dds.isEmpty then hAfterSl else TaxKernel.K.«interest».addInt hAfterSl ddsProfit
  let cDds := if dds.isEmpty then [] else
       [flatCharge .pit "Income tax on deeply discounted securities" (dIt Y.pit args hAfterSl hAfterDds) (base := ddsProfit)
          (event := "disposals") (onDisposal := true) (statute := "ITTOIA 2005 ss. 427-460 (profit is savings income; a loss gives no relief)")]
  (hAfterDds, cSl ++ cDds)

def lossIncomeCharges (Y : Yr) (args : List String) (g : CanonGlobal) : List Charge :=
  let ds := rawDisposals g
  if !(ds.any (fun (_, r) => anyKey r dispKeys2)) then [] else
  let hBase0 := hAfterOptionalIncome Y args (hh g)
  let hBase1 := if (adults g).any (fun a => anyKey a empKeys) then (empStep Y args hBase0).1 else hBase0
  let h := if anyKey (hh g) hhKeys then (hhStep Y args hBase1).1 else hBase1
  (lossIncomeStep Y args g h).2

/-- True when any optional household income/relief key is present so TCGA 1992 s. 1I(1)-(2) unused basic-rate band
must be evaluated on the household after all optional income and Step 2 deductions. -/
def hasOptionalHouseholdIncome (g : CanonGlobal) : Bool :=
  let as := adults g
  as.any (fun a => anyKey a bikKeys || anyKey a figKeys || TaxKernel.K.«carersAllowanceClaim».bool a || pclsTaxable a > 0 || anyKey a empKeys)
    || anyKey (hh g) hhKeys
    || (rawDisposals g).any (fun (_, r) => anyKey r dispKeys2)

/-- Household JSON after BIK (ITEPA 2003 ss. 114-164), FIG, Carer's Allowance (ITEPA 2003 ss. 660-661), taxable PCLS,
Part 7A/ERS/employment loss relief (ITA 2007 ss. 23, 24A, 128-129), tainted Gift Aid / residential finance costs,
and share loss relief / deeply discounted securities. -/
def hAfterAllIncome (Y : Yr) (args : List String) (g : CanonGlobal) : Json :=
  let h0 := hAfterOptionalIncome Y args (hh g)
  let h1 := if (adults g).any (fun a => anyKey a empKeys) then (empStep Y args h0).1 else h0
  let h2 := if anyKey (hh g) hhKeys then (hhStep Y args h1).1 else h1
  (lossIncomeStep Y args g h2).1

/-- TCGA 1992 ss. 1H(2)-(3), 1I(1)-(2), 1K (as amended by FA 2025 s. 7 for 2025-26/2026-27: 18 % basic-rate band,
24 % above, £3,000 annual exempt amount): stack `disposals` on `hAfterAllIncome` whenever optional household income
or `coverDisposals` keys are present so Step 3 taxable income includes BIK, Carer's Allowance and Step 2 reliefs. -/
def cgtChargesFull (Y : Yr) (args : List String) (g : CanonGlobal) : List Charge :=
  let h := hAfterAllIncome Y args g
  if !coverDisposals g then
    let x := UkGlobal.Capital.gains g.disposals
    [charge .pit "Capital gains tax (disposals, stacked on the 1.x model)" (isum (g.disposals.map (·.gain))) (fun _ => x)
       (fun _ => dIt Y.pit args h (TaxKernel.K.«capitalGains».addInt h x)) (event := "disposals") (onDisposal := true) (chargeId := some UkGlobal.ChargeIds.CapitalGainsTax)
       (statute := "TCGA 1992 ss. 1H, 1I, 1K, 222-223; rates, bands and annual exempt amount stacked on post-benefit Step 3 income")]
  else
    let ds := rawDisposals g
    let used := isum ((adults g).map (fun a => TaxKernel.K.«businessAssetDisposalReliefUsed».int a))
    let bGross := pos (isum ((ds.filter (fun (d, r) => badrGain r d)).map (fun (d, r) => chargeableMain Y d r)))
    let b := min bGross (pos (1000000 - used))
    let other := isum ((ds.filter (fun (d, r) => !badrGain r d)).map (fun (d, r) => chargeableMain Y d r)) + (bGross - b)
    let pit := fun (x : Int) => jsonIncomeTax (Y.pit args (TaxKernel.K.«capitalGains».addInt h x))
    let withB := pit b
    let aeaLeft := pos (3000 - pos (TaxKernel.K.«capitalGains».int h))
    let badrTax := bp (pos (b - aeaLeft)) Y.badrBp
    let otherTax := if other ≤ 0 then 0 else pit (b + pos other) - withB
    let dist := isum ((ds.filter (fun (d, r) => taar d r)).map (fun (d, _) => pos d.gain))
    [flatCharge .pit "Capital gains tax (disposals)" (badrTax + otherTax) (base := isum (ds.map (fun (d, _) => d.gain)))
       (event := "disposals") (onDisposal := true) (chargeId := some UkGlobal.ChargeIds.CapitalGainsTax)
       (statute := s!"TCGA 1992 ss. 1H, 1I, 1K, 169H-169S (rate {Y.badrBp / 100} %, £1,000,000 lifetime), 222-223 (residence and final 9 months), 236H, 51 (1); annual exempt amount set first against the relieved gains")]
    ++ (if dist > 0 then
          [flatCharge .pit "Income tax on winding-up distributions treated as dividends"
             (dIt Y.pit args h (TaxKernel.K.«dividends».addInt h dist)) (base := dist) (event := "disposals") (onDisposal := true)
             (statute := "ITTOIA 2005 s. 396B (conditions A-D)")] else [])

def extraFamily2 (Y : Yr) : Family :=
  { name := "optional inputs (second part)", covers := [],
    run := fun args g prev =>
      if g.entity == .company then eaCharges g prev ++ sdrtCharges g
      else giftCharges g ++ sdrtCharges g ++ empCharges Y args g ++ hhCharges Y args g ++ lossIncomeCharges Y args g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard taperBp 3 == 10000
#guard taperBp 5 == 6000
#guard sbrrBp 12000 == 10000
#guard sbrrBp 13500 == 5000
#guard payableBp (Json.mkObj [("unoccupiedMonths", toJson (12 : Int)), ("reoccupationsOfSixWeeks", toJson (3 : Int))]) 50000 == 0
-- ITEPA 2003 ss. 154(1), 155(1B)(b), 160(1), 161(b) & ITA 2007 ss. 23, 24A(5)-(6), 128, 129:
-- two adults in England, £55,982 wages each, adult 1 full-year van + fuel:
-- 2026-27 losses (11300, 0) -> £17,240.80 (£17,241); (5651, 5649) -> £17,116.80 (£17,117)
-- 2025-26 losses (86894, 0) -> £9,824.80 (£9,825); (43447, 43447) -> £950.80 (£951)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard
  let h := Json.mkObj [("adults", Json.arr #[Json.mkObj [("age", toJson (45 : Int)), ("wages", toJson (55982 : Int)), ("vanProvided", Json.bool true), ("vanFuelProvided", Json.bool true), ("employmentLoss", toJson (11300 : Int))], Json.mkObj [("age", toJson (45 : Int)), ("wages", toJson (55982 : Int))]]), ("married", Json.bool false), ("year", toJson (2026 : Int))]
  jsonIncomeTax (y26.pit [] (empStep y26 [] (hAfterOptionalIncome y26 [] h)).1) == 17241
#guard
  let h := Json.mkObj [("adults", Json.arr #[Json.mkObj [("age", toJson (45 : Int)), ("wages", toJson (55982 : Int)), ("vanProvided", Json.bool true), ("vanFuelProvided", Json.bool true), ("employmentLoss", toJson (5651 : Int))], Json.mkObj [("age", toJson (45 : Int)), ("wages", toJson (55982 : Int)), ("employmentLoss", toJson (5649 : Int))]]), ("married", Json.bool false), ("year", toJson (2026 : Int))]
  jsonIncomeTax (y26.pit [] (empStep y26 [] (hAfterOptionalIncome y26 [] h)).1) == 17117
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard
  let h := Json.mkObj [("adults", Json.arr #[Json.mkObj [("age", toJson (45 : Int)), ("wages", toJson (55982 : Int)), ("vanProvided", Json.bool true), ("vanFuelProvided", Json.bool true), ("employmentLoss", toJson (86894 : Int))], Json.mkObj [("age", toJson (45 : Int)), ("wages", toJson (55982 : Int))]]), ("married", Json.bool false), ("year", toJson (2025 : Int))]
  jsonIncomeTax (y25.pit [] (empStep y25 [] (hAfterOptionalIncome y25 [] h)).1) == 9825
#guard
  let h := Json.mkObj [("adults", Json.arr #[Json.mkObj [("age", toJson (45 : Int)), ("wages", toJson (55982 : Int)), ("vanProvided", Json.bool true), ("vanFuelProvided", Json.bool true), ("employmentLoss", toJson (43447 : Int))], Json.mkObj [("age", toJson (45 : Int)), ("wages", toJson (55982 : Int)), ("employmentLoss", toJson (43447 : Int))]]), ("married", Json.bool false), ("year", toJson (2025 : Int))]
  jsonIncomeTax (y25.pit [] (empStep y25 [] (hAfterOptionalIncome y25 [] h)).1) == 951
-- FA 2025 s. 3(2) & s. 7; TCGA 1992 ss. 1H(3)-(4), 1I(1)-(2), 1K (£3,000 AEA, 24 % higher CGT rate); ITA 2007 s. 12B (45 % savings additional rate):
-- England 2025-26 single adult with employer van (£4,020) and Carer's Allowance (£4,331):
-- interest £137,652 -> £51,904; interest £125,138 + £12,514 share gain -> £48,556 (reduction £3,348 = round(£5,631.30 - £2,283.36))
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard
  let hA := Json.mkObj [("adults", Json.arr #[Json.mkObj [("age", toJson (45 : Int)), ("carersAllowanceClaim", Json.bool true), ("vanProvided", Json.bool true)]]), ("interest", toJson (137652 : Int)), ("year", toJson (2025 : Int))]
  let hB := Json.mkObj [("adults", Json.arr #[Json.mkObj [("age", toJson (45 : Int)), ("carersAllowanceClaim", Json.bool true), ("vanProvided", Json.bool true)]]), ("interest", toJson (125138 : Int)), ("capitalGains", toJson (12514 : Int)), ("year", toJson (2025 : Int))]
  jsonIncomeTax (y25.pit [] (hAfterCarer y25 [] hA)) == 51904 &&
  jsonIncomeTax (y25.pit [] (hAfterCarer y25 [] hB)) == 48556 &&
  jsonIncomeTax (y25.pit [] (hAfterCarer y25 [] hA)) - jsonIncomeTax (y25.pit [] (hAfterCarer y25 [] hB)) == 3348

end UkGlobal.Cover
