import UsGlobal.Place
import UsGlobal.Transfers
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# United States 2026: 4400 documentary transfer taxes

* **LA County documentary transfer tax**, Cal. R&TC § 11911 (a) ($0.55 per $500): not amended 2025-01-01..2026-11-22
  (united-states-california-law, chaptered statutes to Stats. 2026 ch. 1036; repodiff touches of rtc 11911, 11912:
  none). Charged as in 2025.
* **City of Los Angeles real property transfer tax and Measure ULA** (LAMC Art. 1.9): base $2.25 per $500 and ULA rates
  4 % / 5.5 % unchanged; the ULA thresholds are indexed every 1 July: $5,300,000 / $10,600,000 for FY 2025-26 and
  $5,400,000 / $10,900,000 for transactions closing after 30 June 2026 (LA Office of Finance, Measure ULA FAQ, read
  2026-11-22; research reviewer H, A). By the event date (builder 4).
-/

namespace UsGlobal.Y2026.Transfers
open TaxKernel TaxKernel.Global AmerCommon UsGlobal UsGlobal.Transfers

/-- Measure ULA on the whole consideration: 4 % above `lo`, 5.5 % from `hi`. -/
def ula26 (lo hi p : Int) : Int := if p ≥ hi then divR .down (550 * p) BP else if p > lo then divR .down (400 * p) BP else 0

def dttWith (lo hi : Int) (ulaStatute : String) : Family :=
  { name := "4400 documentary transfer taxes (LA County, City of LA, Measure ULA)", covers := [.transactions],
    run := fun _ g _ =>
      (g.purchases.zipIdx.filter fun (p, _) => p.kind.isRealEstate && ((UsGlobal.UsPlace.ofText p.region == UsGlobal.UsPlace.unstated && !UsGlobal.Transfers.otherState g) || UsGlobal.UsPlace.ofText p.region == UsGlobal.UsPlace.«CA-LA»)).flatMap fun (p, i) =>
        [charge .transactions "Documentary transfer tax (LA County)" p.price id countyDtt (event := s!"purchase {i + 1}") (level := .local)
           (statute := "Cal. R&TC § 11911 (a): $0.55 per $500 or fractional part; 2026: not amended (united-states-california-law to Stats. 2026 ch. 1036)"),
         charge .transactions "Real property transfer tax (City of LA, base)" p.price id cityBase (event := s!"purchase {i + 1}") (level := .local)
           (statute := "LAMC21.9.2(a): City of Los Angeles municipal base tax,$2.25 per $500 or fractional part only when value excluding remaining liens exceeds $100;ordinary no-remaining-lien sale scope,wholeUSD component floor display; 2026: unchanged (Measure ULA FAQ read 2026-11-22)"),
         charge .transactions "Measure ULA (City of LA)" p.price id (ula26 lo hi) (event := s!"purchase {i + 1}") (level := .local)
           (statute := ulaStatute)] }

def dttF : Family :=
  Family.dated "4400 documentary transfer taxes (LA County, City of LA, Measure ULA)" [.transactions]
    (versions [((TaxKernel.Global.CalDay.ymd 2026 1 1), dttWith 5300000 10600000 "LAMC Art. 1.9 Measure ULA (Office of Finance FAQ): 4 % over $5,300,000, 5.5 % from $10,600,000 (FY 2025-26, to 30 June 2026)"),
               ((TaxKernel.Global.CalDay.ymd 2026 7 1), dttWith 5400000 10900000 "LAMC Art. 1.9 Measure ULA (Office of Finance FAQ, read 2026-11-22): 4 % over $5,400,000, 5.5 % from $10,900,000 (transactions closing after 30 June 2026)")])

/-- San Mateo County documentary transfer tax: Cal. R&TC § 11911 and San Mateo County Ordinance Code ch. 2.93 (County
Assessor-Clerk-Recorder, read 3 Dec 2026: "levied at the rate of 55 cents per $500, or fraction thereof", when the value
exclusive of remaining liens "exceeds one hundred dollars ($100)"). Purchases of realty with region CA-San-Mateo. The City
of San Mateo's additional conveyance tax is not modelled. -/
def sanMateoF : Family :=
  { name := "4400 documentary transfer tax (San Mateo County)", covers := [.transactions],
    run := fun _ g _ =>
      if g.year != 2026 then [] else
      (g.purchases.zipIdx.filter fun (p, _) => p.kind.isRealEstate && UsGlobal.UsPlace.ofText p.region == UsGlobal.UsPlace.«CA-San-Mateo»).map fun (p, i) =>
        charge .transactions "Documentary transfer tax (San Mateo County)" p.price id countyDtt (event := s!"purchase {i + 1}")
          (level := .local) (statute := "Cal. R&TC § 11911; San Mateo County Ordinance Code ch. 2.93: $0.55 per $500 or fraction above $100") }

/-- Legal-entity change in control: R&TC § 64 (c) (1) and Property Tax Rule 462.180 (d) (1) (Board of Equalization pages
read 3 Dec 2026): when a person obtains control of more than 50 % of a legal entity, the entity's California real property
changes ownership; under 926 North Ardmore Ave., LLC v. County of Los Angeles (2017) 3 Cal.5th 319 such a transfer is
"realty sold" for the county documentary transfer tax of § 11911. A purchases[] record of kind listedShares or
unlistedShares with caChangeInControl true and caEntityRealtyValue (the value of the entity's realty in Los Angeles
County, net of remaining liens) bears the LA County tax on that value. The City of LA tax and Measure ULA on entity
transfers are not modelled. -/
def entityControlF : Family :=
  { name := "4400 documentary transfer tax on a legal-entity change in control (LA County)", covers := [.transactions],
    run := fun _ g _ =>
      if g.year != 2026 then [] else
      ((match g.raw.getObjValD TaxKernel.K.«purchases».name with | .arr a => a.toList | _ => [])).zipIdx.filterMap fun (j, i) =>
        let k := TaxKernel.K.«kind».str j
        if !(k == "listedShares" || k == "unlistedShares") || !TaxKernel.K.«caChangeInControl».bool j then none else
        let v := pos (TaxKernel.K.«caEntityRealtyValue».int j)
        if v == 0 then none else
        some (charge .transactions "Documentary transfer tax (LA County, legal-entity change in control)" v id countyDtt
          (event := s!"purchase {i + 1}") (level := .local)
          (statute := "Cal. R&TC §§ 11911, 64 (c) (1); Property Tax Rule 462.180 (d) (1); 926 North Ardmore Ave. v. County of Los Angeles (2017) 3 Cal.5th 319: $0.55 per $500 on the entity's realty")) }

def families : List Family := [dttF, sanMateoF, entityControlF]

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if g.purchases.any (fun p => p.kind.isRealEstate && ((UsGlobal.UsPlace.ofText p.region == UsGlobal.UsPlace.unstated && !UsGlobal.Transfers.otherState g) || UsGlobal.UsPlace.ofText p.region == UsGlobal.UsPlace.«CA-LA»)) then
    ["transfer taxes: ULA thresholds by the event date ($5,300,000 / $10,600,000 to 30 June 2026, $5,400,000 / $10,900,000 from 1 July 2026); ULA exemptions (affordable-housing and nonprofit buyers) not modelled"]
   else [])
  ++ UsGlobal.Transfers.waUnsupported g

-- unchanged county rate: $0.55 per $500 or part: $1,000,000 -> 1,100; city base $2.25 per $500: 4,500
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard countyDtt 1000000 == 1100
#guard cityBase 1000000 == 4500
-- ULA thresholds: 5,350,000 is above the FY 2025-26 threshold only; 10,700,000 is 5.5 % before 1.7.2026, 4 % after
#guard ula26 5300000 10600000 5350000 == 214000
#guard ula26 5400000 10900000 5350000 == 0
#guard ula26 5400000 10900000 5400000 == 0
#guard ula26 5400000 10900000 5400001 == 216000
#guard ula26 5300000 10600000 10700000 == 588500
#guard ula26 5400000 10900000 10700000 == 428000
#guard ula26 5400000 10900000 10900000 == 599500
-- year boundary: the 2025 definition is the FY 2025-26 version
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [5350000, 6000000, 10700000].map ula == [5350000, 6000000, 10700000].map (ula26 5300000 10600000)

end UsGlobal.Y2026.Transfers
