import UkGlobal.Cover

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
def coJ (g : CanonGlobal) : Json := jv g.raw "company"

/-! ## Inheritance tax on gifts and on property outside the UK -/
def giftKeys : List String := ["yearsBeforeDeath", "outOfIncome"]
def estateKeys : List String := ["nonUkSitusValue", "deceasedLongTermResident", "deceasedTreatyDomicile"]

def taperBp (yrs : Int) : Int :=
  if yrs ≤ 3 then 10000 else if yrs ≤ 4 then 8000 else if yrs ≤ 5 then 6000 else if yrs ≤ 6 then 4000 else 2000

def giftCharges (g : CanonGlobal) : List Charge :=
  let ts := (g.transfers.zipIdx.map (fun (t, i) => (t, (rawList g "transfers").getD i Json.null, i))).filter
    (fun (t, r, _) => t.kind == .gift && anyKey r giftKeys)
  ts.map fun (t, r, i) =>
    let yrs := num r "yearsBeforeDeath"
    let dies := has r "yearsBeforeDeath" && yrs ≤ 7
    let v := pos t.value
    let afterExempt :=
      if flag r "outOfIncome" || t.relation == .spouse || t.relation == .charity || v ≤ 250 then 0
      else pos (v - (if flag r "annualExemptionUsed" then 0 else 3000))
    let priorUsed := isum ((t.prior.filter (fun (_, y) => y ≤ 7)).map (fun (x, _) => pos x))
    let taxable := pos (afterExempt - pos (325000 - priorUsed))
    let tax := if dies then bp (bp taxable 4000) (taperBp yrs) else 0
    flatCharge .estate "Inheritance tax on a gift (death within seven years)" tax (base := v)
      (event := s!"transfer {i + 1}")
      (statute := "IHTA 1984 ss. 3A, 7 (4), 19, 20, 21, Sch. 1 (£325,000, 40 %)")

/-- Inheritances: value less property outside the UK that is excluded. -/
def excludedPart (r : Json) : Int :=
  let non := pos (num r "nonUkSitusValue")
  let treaty := str r "deceasedTreatyDomicile" == "IN" || str r "deceasedTreatyDomicile" == "PK"
  if non > 0 && (treaty || (has r "deceasedLongTermResident" && !flag r "deceasedLongTermResident")) then non else 0

def estateOverride (g : CanonGlobal) : Bool := (rawList g "transfers").any (fun r => anyKey r estateKeys)
def estateG (g : CanonGlobal) : CanonGlobal :=
  let rs := rawList g "transfers"
  { g with transfers := g.transfers.zipIdx.map (fun (t, i) =>
      let r := rs.getD i Json.null
      if t.kind == .inheritance then { t with value := pos (t.value - excludedPart r) } else t) }

/-! ## Stamp duty land tax and stamp duty reserve tax -/
def sdltKeys : List String := ["dwellings", "multipleDwellingsRelief", "partnershipSlpBp", "securityInterestOnly",
  "largestSchemeConsideration", "pre2013SubSaleRule", "pre2024MultipleDwellingsRule"]
def shareKeys : List String := ["securityMarket", "contractForDifference", "cancellationScheme"]

/-- concept `lawAsOf` (CXX): the date whose law applies, read on the line, the household or the company (absent: the law of the tax year) -/
def lawAsOf (g : CanonGlobal) : String :=
  strField g.raw "lawAsOf" (strField g.household.raw "lawAsOf" (strField (g.raw.getObjValD "company") "lawAsOf" "9999-12-31"))
def lawBeforeD (g : CanonGlobal) (d : String) : Bool := decide (lawAsOf g < d)
/-- a record carries the line's `lawAsOf` (only when the line gives one) -/
def withLaw (g : CanonGlobal) (r : Json) : Json :=
  if lawAsOf g == "9999-12-31" then r else match r with | .obj _ => r.setObjVal! "lawAsOf" (Json.str (lawAsOf g)) | _ => r
def recBefore (r : Json) (x : String) : Bool := decide (strField r "lawAsOf" "9999-12-31" < x)
def purchasesX (g : CanonGlobal) : List (Purchase × Json) :=
  let rs := rawList g "purchases"
  g.purchases.zipIdx.map (fun (p, i) => (p, withLaw g (rs.getD i Json.null)))

def sdltOverride (g : CanonGlobal) : Bool := (purchasesX g).any (fun (_, r) => anyKey r sdltKeys)

def sdltP (p : Purchase) (r : Json) : List Purchase :=
  if flag r "securityInterestOnly" then [] else
  let mv := if has r "marketValue" then num r "marketValue" else p.price
  let price0 := if has r "partnershipSlpBp" then bp mv (10000 - min 10000 (pos (num r "partnershipSlpBp"))) else p.price
  let price := if has r "largestSchemeConsideration" && !(flag r "pre2013SubSaleRule" || recBefore r "2013-07-17") then max price0 (num r "largestSchemeConsideration") else price0
  let p1 := { p with price := price }
  let n := num r "dwellings"
  if flag r "multipleDwellingsRelief" && (flag r "pre2024MultipleDwellingsRule" || recBefore r "2024-06-01") && n ≥ 2 && p.kind == .home then
    (List.range n.toNat).map (fun _ => { p1 with price := price / n }) else
  if num r "dwellings" ≥ 6 && p.kind == .home then [{ p1 with kind := .realEstate, additionalHome := false, firstHome := false }]
  else [p1]

def sdltG (g : CanonGlobal) : CanonGlobal :=
  { g with purchases := (purchasesX g).flatMap (fun (p, r) => sdltP p r) }

def sdrtCharges (g : CanonGlobal) : List Charge :=
  ((purchasesX g).zipIdx.filter (fun ((p, r), _) =>
      p.kind == .listedShares || p.kind == .unlistedShares)).map fun ((p, r), i) =>
    let exempt := flag r "contractForDifference" || str r "securityMarket" == "overseas" || (flag r "cancellationScheme" && (flag r "pre2015CancellationRule" || recBefore r "2015-03-04"))
    -- an instrument transferring unlisted shares: stamp duty 0.5 % rounded up to a multiple of £5, none on £1,000 or
    -- less (FA 1999 Sch. 13 paras. 1 (3A), 3); listed shares (paperless): SDRT 0.5 % (FA 1986 s. 87)
    let due := if exempt then 0 else if flag r "cancellationScheme" then ((bp p.price 50 + 4) / 5) * 5
      else if p.kind == .unlistedShares then (if p.price ≤ 1000 then 0 else ((bp p.price 50 + 4) / 5) * 5) else bp p.price 50
    flatCharge .transactions "Stamp duty / stamp duty reserve tax on shares" due (base := p.price) (event := s!"purchase {i + 1}")
      (statute := "FA 1986 ss. 87, 99 (0.5 %; none on a contract for differences); FA 1999 Sch. 13 para. 3; Companies Act 2006 s. 641 (2A)")

/-! ## Non-domestic rates -/
def rateKeys : List String := ["holidayLetDaysAvailable", "unoccupiedMonths", "smallBusinessRateRelief"]
def assetsX (g : CanonGlobal) : List (Asset × Json) :=
  let rs := rawList g "assets"
  g.assets.zipIdx.map (fun (a, i) => (a, rs.getD i Json.null))
def ratesOverride (g : CanonGlobal) : Bool := (assetsX g).any (fun (_, r) => anyKey r rateKeys)

def holidayLet (r : Json) : Bool := num r "holidayLetDaysAvailable" ≥ 140 && num r "holidayLetDaysLet" ≥ 70

def sbrrBp (rv : Int) : Int := if rv ≤ 12000 then 10000 else if rv ≥ 15000 then 0 else (15000 - rv) * 10000 / 3000

/-- Payable share of a year's rates, bp. -/
def payableBp (r : Json) (rv : Int) : Int :=
  let occ := pos (12 - min 12 (pos (num r "unoccupiedMonths")))
  let reliefM := if flag r "industrial" then 6 else 3
  let vac := 1 + pos (num r "reoccupationsOfSixWeeks")
  let unoccPay := pos (pos (num r "unoccupiedMonths") - reliefM * vac)
  let occBp := if flag r "smallBusinessRateRelief" then occ * (10000 - sbrrBp rv) / 12 else occ * 10000 / 12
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
        { c with event := s!"asset {i + 1}", gross := d, due := d, credit := 0,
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
def datedSale (r : Json) : Bool := has r "taxPointDate" || flag r "datedRate"
def datedVat (g : CanonGlobal) : List Charge :=
  let rs := arr (coJ g) "sales"
  let lineDate := if lawAsOf g != "9999-12-31" then lawAsOf g else if has g.raw "lawDate" then str g.raw "lawDate" else str g.raw "date"
  (g.company.sales.zipIdx.filter (fun (_, i) => datedSale (rs.getD i Json.null))).map fun (s, i) =>
    let r := rs.getD i Json.null
    let d := if has r "taxPointDate" then str r "taxPointDate" else lineDate
    let rate := rateAt d
    let basic := if has r "basicTaxPointDate" then str r "basicTaxPointDate" else d
    let forestall := !flag r "pre2010AntiForestallingRule" && decide (d < "2011-01-04") && !decide (basic < "2011-01-04")
      && flag r "recipientNotFullyTaxable" && (flag r "toConnectedPerson" || s.net > 100000)
    let vat := if s.exported then 0 else bp s.net rate
    let sup := if forestall && !s.exported then bp s.net (2000 - rate) else 0
    flatCharge .vat "Value added tax (rate at the tax point)" (vat + sup) (base := s.net) (event := s!"sale {i + 1}") (bearer := .consumer)
      (statute := s!"VATA 1994 s. 2 (rate {rate / 100}.{rate % 100 / 10} % at {d}), s. 6 (4); FA 2010 Sch. 2 (supplementary charge {sup})")
def salesX (g : CanonGlobal) : List (Supply × Json) :=
  let rs := arr (coJ g) "sales"
  g.company.sales.zipIdx.map (fun (s, i) => (s, rs.getD i Json.null))
def lvcr (r : Json) : Bool := (flag r "pre2021LowValueConsignmentRule" || (recBefore r "2021-01-01" && flag r "imported")) && num r "amount" ≤ 15
/-- Goods bought abroad for own use and brought in within the travellers' allowances (The Travellers' Allowances Order
1994 as amended by SI 2020/1412: 200 cigarettes, 42 l beer, 18 l still wine, 4 l spirits), and fuel in a vehicle's
normal tank, bear no UK VAT or duty; above the allowance the whole line is charged. -/
def ownUseAbroad (r : Json) : Bool :=
  has r "boughtAbroadIn" &&
    (let q := num r "quantity"
     let gd := str r "good"
     if gd == "cigarettes" then q ≤ 200000 else if gd == "beer" then q ≤ 42000 else if gd == "wine" then q ≤ 18000
     else if gd == "spirits" then q ≤ 4000 else if gd == "petrol" || gd == "diesel" then flag r "inVehicleTank" else false)
def vatOverride (g : CanonGlobal) : Bool :=
  (g.entity == .company && (salesX g).any (fun (_, r) => anyKey r saleKeys)) || (arr g.raw "consumption").any (fun r => lvcr (withLaw g r) || ownUseAbroad r)

def saleX (s : Supply) (r : Json) : List Supply :=
  if flag r "toGroupMember" then []
  else
    let s1 := if flag r "eligibleBodyExempt" then { s with good := .education } else s
    let s2 := if flag r "valuationDirection" && has r "openMarketValue" then { s1 with net := max s1.net (num r "openMarketValue") } else s1
    let outBp := min 10000 (pos (num r "useOutsideUkBp"))
    if outBp > 0 then [{ s2 with net := bp s2.net (10000 - outBp) }, { s2 with net := bp s2.net outBp, exported := true }]
    else [s2]

def vatG (g : CanonGlobal) : CanonGlobal :=
  let rs := arr g.raw "consumption"
  { g with company := { g.company with sales := ((salesX g).filter (fun (_, r) => !datedSale r)).flatMap (fun (s, r) => saleX s r) },
           consumption := (g.consumption.zipIdx.filter (fun (_, i) => !lvcr (withLaw g (rs.getD i Json.null)) && !ownUseAbroad (rs.getD i Json.null))).map (·.1) }

/-! ## Employers: employment allowance; corporation tax add-backs -/
def eaKeys : List String := ["employmentAllowanceClaim"]
def eaCharges (g : CanonGlobal) (prev : List Charge) : List Charge :=
  let j := coJ g
  if g.entity != .company || !has j "employmentAllowanceClaim" then [] else
  let nic := isum ((prev.filter (fun c => c.oecd == .sscEmployer && c.event == "payroll")).map (·.due))
  let ok := flag j "employmentAllowanceClaim" && !flag j "connectedCompanyClaims" && !flag j "soleEmployeeDirector"
  let ea := if ok then min 10500 (pos nic) else 0
  [charge .sscEmployer "Employment allowance" nic id (fun _ => 0) (credit := ea) (refundable := true) (event := "payroll")
     (level := .social) (statute := "NICA 2014 ss. 1-2 (£10,500 a year; one company of a connected group; not a director as the only employee above the secondary threshold)")]

def ctKeys : List String := ["employeeBenefitContribution", "provisionForFines"]
def ctAddBack (g : CanonGlobal) : Int :=
  let j := coJ g
  let ebc := pos (pos (num j "employeeBenefitContribution") - pos (num j "benefitsTaxedWithinNineMonths"))
  let prov := if has j "provisionForFines" && !flag j "provisionMeetsGaap" then pos (num j "provisionForFines") else 0
  ebc + prov
def ctOverride (g : CanonGlobal) : Bool := g.entity == .company && anyKey (coJ g) ctKeys
def ctG (g : CanonGlobal) : CanonGlobal :=
  { g with company := { g.company with addBacks := g.company.addBacks + ctAddBack g } }

/-! ## Employment income, losses, reliefs (household) -/
def empKeys : List String := ["thirdPartyEmploymentSum", "agentFeePaidByEmployer", "employmentSecuritiesValue",
  "employmentLoss", "unauthorisedPensionPayment", "overseasPensionTransfer"]

def addWages (h : Json) (i : Nat) (x : Int) : Json := mapAdults h (fun k a => if k == i then addI a "wages" x else a)

def lossCap (pj : Json) (i : Nat) : Int := max 50000 (bp (num (person pj i) "totalIncome") 2500)

def empCharges (Y : Yr) (args : List String) (g : CanonGlobal) : List Charge :=
  let h := hh g
  let xs := (adults g).zipIdx.filter (fun (a, _) => anyKey a empKeys)
  if xs.isEmpty then [] else
  let pj := Y.pit args h
  xs.flatMap fun (a, i) =>
    let ev := s!"adult {i + 1}"
    let w := num a "wages"
    let earn := (if flag a "pre2011ThirdPartyRule" then 0 else pos (num a "thirdPartyEmploymentSum")) + bp (pos (num a "agentFeePaidByEmployer")) (num a "agentFeeEmployeeShareBp")
    let erNic := UkGlobal.Social.c0.amount (w + earn) - UkGlobal.Social.c0.amount w
    let h1 := addWages h i earn
    -- ITEPA 2003 ss. 681B-681D: the charge rises with adjusted net income (ITA 2007 s. 58), which includes this
    -- employment income
    let hicbcRow := fun (h1 : Json) (base : Int) =>
      let d := num (jv (Y.pit args h1) "detail") "hicbc" - num (jv pj "detail") "hicbc"
      if d == 0 then [] else
        [flatCharge .pit "High income child benefit charge on that income" d (base := base) (event := ev)
          (statute := "ITEPA 2003 ss. 681B-681D; ITA 2007 s. 58 (adjusted net income includes the employment income)")]
    let c1 := if earn = 0 then [] else hicbcRow h1 earn ++
      [flatCharge .pit "Income tax on employment income from third-party loans and payments" (dIt Y.pit args h h1) (base := earn) (event := ev)
         (statute := "ITEPA 2003 Part 7A (ss. 554A, 554Z2), s. 62 (2)"),
       flatCharge .sscEmployee "Class 1 primary on that income" (num (Y.pit args h1) "employeeSocial" - num pj "employeeSocial") (base := earn)
         (event := ev) (level := .social) (statute := "SSCBA 1992 ss. 6, 8; SI 2001/1004 reg. 22B"),
       flatCharge .sscEmployer "Class 1 secondary on that income" erNic (base := earn) (event := ev) (level := .social) (bearer := .employer)
         (statute := "SSCBA 1992 s. 9 (15 %)")]
    let ers := pos (num a "employmentSecuritiesValue" - num a "employmentSecuritiesPaid")
    let c2 := if !has a "employmentSecuritiesValue" then [] else
      [flatCharge .pit "Income tax on securities acquired below market value" (dIt Y.pit args h (addPension h i ers)) (base := ers) (event := ev)
         (statute := "ITEPA 2003 s. 62, Part 7 (market value at acquisition less the amount paid)")] ++ hicbcRow (addPension h i ers) ers
    let loss := min (pos (num a "employmentLoss")) (lossCap pj i)
    let c3 := if !has a "employmentLoss" then [] else
      [flatCharge .pit "Employment loss relief against general income" (it (Y.pit args (addWages h i (-loss))) - it pj) (base := num a "employmentLoss")
         (event := ev) (statute := "ITEPA 2003 ss. 346-350; ITA 2007 ss. 128, 24A (cap £50,000 or 25 % of adjusted total income)")]
    let up := pos (num a "unauthorisedPensionPayment")
    let fund := num a "pensionFundValue"
    let c4 := if up = 0 then [] else
      [flatCharge .pit "Unauthorised payments charge" (bp up 4000 + (if fund > 0 && up * 4 ≥ fund then bp up 1500 else 0)) (base := up) (event := ev)
         (statute := "FA 2004 ss. 208-210 (40 %; surcharge 15 % at 25 % of the fund)")]
    let ot := pos (num a "overseasPensionTransfer")
    let res := if has a "residenceCountry" then str a "residenceCountry" else "GB"
    let c5 := if ot = 0 then [] else
      [flatCharge .pit "Overseas transfer charge" (if str a "transferSchemeCountry" == res then 0 else bp ot 2500) (base := ot) (event := ev)
         (statute := "FA 2004 ss. 244A-244B (25 %; excluded when the member is resident in the scheme's country)")]
    c1 ++ c2 ++ c3 ++ c4 ++ c5

def hhKeys : List String := ["charitableTainted", "residentialFinanceCosts"]
def hhCharges (Y : Yr) (args : List String) (g : CanonGlobal) : List Charge :=
  let h := hh g
  if !anyKey h hhKeys then [] else
  let pj := Y.pit args h
  (if flag h "charitableTainted" then
     [flatCharge .pit "Gift Aid relief withdrawn (tainted donation)" (jsonIncomeTax (Y.pit args (setI h "charitable" 0)) - jsonIncomeTax pj)
        (base := num h "charitable") (statute := "ITA 2007 ss. 809ZH-809ZR")] else [])
  ++ (if has h "residentialFinanceCosts" && !(flag h "furnishedHolidayLet" && flag h "pre2025HolidayLetRegime") then
        let fc := pos (num h "residentialFinanceCosts")
        let added := jsonIncomeTax (Y.pit args (addI h "rentalIncome" fc)) - jsonIncomeTax pj
        let credit := bp (min fc (pos (num h "rentalIncome") + fc)) 2000
        [charge .pit "Income tax: residential finance costs restricted" fc id (fun _ => added) (credit := credit)
           (statute := "ITTOIA 2005 ss. 272A, 274A-274C (basic-rate credit); FA 2025 Sch. 5 (no furnished holiday lettings regime from 6 April 2025)")]
      else [])

/-! ## Capital gains: shares, securities -/
def dispKeys2 : List String := ["shareLossReliefClaim", "deeplyDiscountedSecurity"]

def lossIncomeCharges (Y : Yr) (args : List String) (g : CanonGlobal) : List Charge :=
  let h := hh g
  let ds := rawDisposals g
  if !(ds.any (fun (_, r) => anyKey r dispKeys2)) then [] else
  let pj := Y.pit args h
  let sl := isum ((ds.filter (fun (d, r) => flag r "shareLossReliefClaim" && d.kind == .unlistedShares)).map (fun (d, _) => pos (-d.gain)))
  let dds := ds.filter (fun (_, r) => flag r "deeplyDiscountedSecurity")
  let ddsProfit := isum (dds.map (fun (d, _) => pos d.gain))
  (if sl > 0 then
     let r := min sl (lossCap pj 0)
     [flatCharge .pit "Share loss relief against income" (it (Y.pit args (addWages h 0 (-r))) - it pj) (base := sl)
        (event := "disposals") (statute := "ITA 2007 ss. 131-151, 24A")] else [])
  ++ (if dds.isEmpty then [] else
       [flatCharge .pit "Income tax on deeply discounted securities" (dIt Y.pit args h (addI h "interest" ddsProfit)) (base := ddsProfit)
          (event := "disposals") (statute := "ITTOIA 2005 ss. 427-460 (profit is savings income; a loss gives no relief)")])

def extraFamily2 (Y : Yr) : Family :=
  { name := "optional inputs (second part)", covers := [],
    run := fun args g prev =>
      if g.entity == .company then eaCharges g prev ++ sdrtCharges g
      else giftCharges g ++ sdrtCharges g ++ empCharges Y args g ++ hhCharges Y args g ++ lossIncomeCharges Y args g }

#guard taperBp 3 == 10000
#guard taperBp 5 == 6000
#guard sbrrBp 12000 == 10000
#guard sbrrBp 13500 == 5000
#guard payableBp (Json.mkObj [("unoccupiedMonths", toJson (12 : Int)), ("reoccupationsOfSixWeeks", toJson (3 : Int))]) 50000 == 0

end UkGlobal.Cover
