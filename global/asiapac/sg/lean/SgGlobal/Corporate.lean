import SgGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Singapore income year 2025 (YA 2026): corporate income tax and withholding (1200)

Income Tax Act 1947: the SSO historical text was not fetched for this package (laptop route works; deferred to the upgrade
pass); rates from IRAS tables (B).
* **s. 43 (1) (a)**: 17 %. **s. 43 (6)**: partial exemption, 75 % of the first $10,000 and 50 % of the next $190,000 of
  chargeable income exempt: modelled as effective bands 4.25 % / 8.5 % / 17 %.
* **s. 45, s. 12 (7)**: interest 15 %, royalties 10 % (s. 43 (3A)), services 17 % to non-residents; no tax on dividends.
-/

namespace SgGlobal.Corporate
open TaxKernel TaxKernel.Global

def cit : CorpRegime :=
  { name := "Corporate income tax",
    sched := Schedule.ofList [(0, 425), (10000, 850), (200000, 1700)] }

-- provenance: property (well-formedness of the parameter record)
theorem cit_valid : TaxKernel.Global.CorpRegime.wf cit = true := by decide

def citStatute : String := "ITA 1947 s. 43 (1) (a), s. 43 (6)"

def wht : Wht :=
  { name := "Withholding tax on payments to non-residents", rules := [
      { kind := .dividend, rateBp := 0, statute := "ITA 1947 s. 13 (1) (za): dividends paid by a Singapore-resident company are exempt" },
      { kind := .interest, rateBp := 1500, statute := "ITA 1947 s. 12 (6), s. 43 (3) (a), s. 45 (1) (a) (iii) (15 %)" },
      { kind := .royalty, rateBp := 1000, statute := "ITA 1947 s. 12 (7) (a), (b), s. 43 (3A), s. 45A (10 %)" },
      { kind := .services, toCompany := some false, rateBp := 2400, statute := "ITA 1947 s. 12 (7) (c) management fees, s. 45A, s. 45 (1) (a) (i) (24 % for individuals)" },
      { kind := .services, rateBp := 1700, statute := "ITA 1947 s. 12 (7) (c) management fees, s. 45A, s. 45 (1) (a) (ii) (17 %)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

/-- Income Tax Act 1947 s. 33 (1)-(2) (Singapore Statutes Online, current version 3 December 2026): where "the purpose or
effect of any arrangement is directly or indirectly ... to reduce or avoid any liability imposed or which would
otherwise have been imposed on any person by this Act", "the Comptroller must disregard or vary the arrangement and
make any adjustment that the Comptroller considers appropriate, including ... the computation or recomputation of
gains or profits ... so as to counteract any tax advantage". One business divided among associated companies to take
the partial exemption of s. 43 (6) more than once is such an arrangement. The 50 % surcharge of s. 33A is not charged.
Company key `associatedCompanies`: a list of records {`profit`, `artificialSplit`}. The profit of the records with
`artificialSplit` true (the finding that one business was divided among associated companies to reduce tax) is added
to the company's own profit, the tax is computed on the total, and the company bears its share by profit; the excess
over its own tax is booked here. Without a flagged record nothing changes: association alone moves nothing. -/
def associatedSplit (g : CanonGlobal) : List Charge :=
  if g.entity != .company then [] else
  let co := match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Lean.Json.null
  let other := isum ((TaxKernel.K.«associatedCompanies».arr co).toList.map fun r =>
    if TaxKernel.K.«artificialSplit».bool r then max (TaxKernel.K.«profit».int r 0) 0 else 0)
  let own := max g.company.profit 0
  if other ≤ 0 || own ≤ 0 then [] else
  let t (p : Int) : Int := (cit.citCharge { g.company with profit := p } citStatute).due
  let d := t (own + other) * own / (own + other) - t own
  if d ≤ 0 then [] else
  [flatCharge .cit "Corporate income tax: one business divided among associated companies (s. 33)" d (base := own + other)
    (statute := "ITA 1947 s. 33 (1) (c), (2): the arrangement is disregarded and the tax recomputed on the combined profit (the s. 43 (6) partial exemption once), borne by profit share")]

def families : List Family :=
  [{ name := "1200 corporate income tax and withholding", covers := [.cit],
     run := fun _ g _ => if g.entity != .company then [] else
       ([cit.citCharge g.company citStatute] ++ associatedSplit g)
       ++ wht.charges g.company }]

def absent : List Absent :=
  []

def notes : List String := []

/-! YA 2026 is assessed on 2025 income. IRAS, Corporate Income Tax Rate, Rebates & Tax
Exemption Schemes, last updated 7 August 2026, says "the enhanced CIT Rebate will be
50% of the corporate tax payable" and "The total maximum benefits ... for YA 2026
is $40,000". Eligibility for the separate cash grant and tax set-offs is not read
from the company input; the rebate itself is not computed here. The 2026 model key
is YA 2027, for which this source gives no rebate figure. -/

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  (if true then ["YA 2026 50 % CIT rebate (cap $40,000), start-up exemption (s. 43 (6A)) and the MNE minimum tax not modelled"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cit.citTax { profit := 1000000 } == 152575
#guard wht.amount { kind := .interest, amount := 1000 } == 150
#guard wht.amount { kind := .royalty, amount := 1000 } == 100
#guard wht.amount { kind := .services, amount := 1000 } == 170
#guard wht.amount { kind := .services, amount := 1000, toCompany := false } == 240
#guard wht.amount { kind := .services, amount := 1000 } == 170
#guard wht.amount { kind := .dividend, amount := 1000 } == 0
-- provenance: statute (ITA 1947 s. 43(3) "tax at the rate of 15% is to be levied and paid on the gross amount of" s. 12(6) interest; s. 43(3A) "tax at the rate of 10%" on s. 12(7)(a),(b) royalties; s. 45(1)(a)(i) "an individual ... at the rate of 24%", (ii) "any other person, at the rate of 17%"; held SSO 1-14 Nov 2024 sha256 6551e0c0…; in force 2026)
-- arithmetic: 1000000 * 15% = 150000; * 10% = 100000; * 24% = 240000; * 17% = 170000
#guard wht.amount { kind := .interest, amount := 1000000 } == 150000
#guard wht.amount { kind := .royalty, amount := 1000000 } == 100000
#guard wht.amount { kind := .services, amount := 1000000, toCompany := false } == 240000
#guard wht.amount { kind := .services, amount := 1000000 } == 170000

end SgGlobal.Corporate
