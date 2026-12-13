import LkGlobal.ChargeIds
import LkTax.Legacy
import LkGlobal.Capital
import TaxKernel.Global2.Dated
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! # Sri Lanka, key 2026 = year of assessment 2026/27 (1 April 2026 - 31 March 2027)

The 2025 model is YA 2025/26; key 2026 is YA 2026/27, the year in force on 2026-11-22 (PLAN.md fiscal-year rule).
Inland Revenue (Amendment) Act No. 11 of 2026 (certified 3 June 2026; research lk.json pit and entry 1, A) is the only
2026 amendment of the IRA: it leaves First Schedule para 1 (1) rates and the personal relief untouched and raises the
rate on gains from the realisation of investment assets of individuals (para 1 (2) (a)) from 10 % to 15 % from the date
the Bill became an Act, 3 June 2026. A gain is taxed at 15 % when the line's `"date"` is 2026-06-03 or later or absent
(the kernel's default event date is 1 July), else at 10 % (builder 3). Dividend WHT 15 % and EPF 8 % not re-read: kept.
The surtax key `gainsInvestmentAssets10` is the 1.x output's name, kept for the schema. Builder 3. -/

namespace LkGlobal.Y2026.Pit
open TaxKernel TaxKernel.Global LkTax

def gainsRateOn (date : String) : Int := if date < "2026-06-03" then 1000 else 1500

def person26 (rate : Int) (wages se pension rent interest div gains donation : Int) : PersonOut :=
  let p := person wages se pension rent interest div gains donation
  { p with gainsTax := divR .halfUp (rate * pos gains) BP }

def compute26 (c : HouseholdLine) : Out :=
  let rate := gainsRateOn ((c.str? "date").getD "2026-07-01")
  let n := c.adults.length
  let share (x : Int) (i : Nat) : Int := if n = 1 then x else if i = 0 then half1 x else half2 x
  let rs := (c.adults.zip (List.range n)).map fun (a, i) =>
    person26 rate a.wages a.selfEmployment a.pension (share c.rentalIncome i) (share c.interest i) (share c.dividends i)
      (share c.capitalGains i) (if i = 0 then c.charitable else 0)
  let s (f : PersonOut → Int) := sumInts (rs.map f)
  Out.make c "LK" "LKR" (s (·.tax))
    (surtaxes := [("gainsInvestmentAssets10", s (·.gainsTax)), ("dividendFinalWHT15", s (·.divTax))])
    (employeeSocial := s (·.epf))
    (detail := [Out.d "taxableIncome" (s (·.ti)), Out.dStr "epf" "8 % employee (EPF Department, official secondary)",
      Out.dStr "gainsRate" (if rate == 1500 then "15 % (IRA No. 11 of 2026 s. 36, from 3 June 2026)" else "10 % (before 3 June 2026)")])
    (unsupported := ["terminal benefits (First Schedule para 1(2)(b)), foreign-currency service income at 15 % (para 1(6)) and betting/liquor/tobacco business income at 45 % not modelled",
      "interest: WHT 10 % (para 10 (1)(d)(ii)(b)) is an advance tax credited against the annual tax; included at normal rates",
      "YA 2026/27: dividend WHT 15 % and EPF 8 % not re-read (2025/26 values kept)"])

def k26 : Country :=
  { LkTax.country with
    year := "2026/27"
    compute := compute26
    computeWith := fun _ c => compute26 c }

def evidence : String :=
  "YA 2026/27 (key 2026): IRA No. 11 of 2026 leaves First Schedule para 1 (1) and the personal relief untouched (A); investment-asset gains of individuals 15 % from 3 June 2026 (s. 36; 10 % for lines dated before); dividend WHT and EPF not re-read; Y2026/Pit.lean (builder 3)"

/-- The capital-gains family on disposals, by the event date (10 % before 3 June 2026, 15 % from). -/
def gains26 : Family :=
  { LkGlobal.Capital.fam1 with
    run := fun _ g _ => if g.entity == .company then [] else
      -- 2026-11-30: IRA 2017 s. 7 (2) (b) and s. 195: a gain from the realisation of an investment asset (a security
      -- or other financial instrument among them) is investment income taxed at the para 1 (2) (a) rate; the Third
      -- Schedule (h) exempts only shares quoted on a licensed stock exchange, so bond disposals are charged too.
      -- s. 195 "capital asset" (a) (iii): "a security or other financial asset"; "investment asset": "a capital asset
      -- held as part of an investment". A disposal record whose kind is written "crypto" (a crypto-asset held as an
      -- investment, read here as such another financial asset) is charged like the other investment assets.
      ((g.disposals.zipIdx.filter fun (d, k) => [.realEstate, .land, .unlistedShares, .bonds].contains d.kind
          || strField ((TaxKernel.K.«disposals».arr g.raw).getD k Lean.Json.null) "kind" == "crypto").map fun (d, k) =>
        -- IRA No. 11 of 2026 ss. 1 (2), 36 (1): the rate follows each realisation.
        let item := (TaxKernel.K.«disposals».arr g.raw).getD k Lean.Json.null
        let date := TaxKernel.K.«date».str item
        let r := gainsRateOn (if date == "" then eventDate g else date)
        charge .pit (if r == 1500 then "Capital gains tax (15 %)" else "Capital gains tax (10 %)") d.gain pos
          (fun b => divR .down (r * b) BP) (event := s!"disposal {k + 1}") (onDisposal := true) (level := .central) (chargeId := some LkGlobal.ChargeIds.CapitalGainsTax)
          (statute := if r == 1500 then "IRA 2017 s. 37, Third Schedule; First Schedule para 1 (2) (a) as amended by IRA (Amendment) Act No. 11 of 2026 s. 36 (15 % from 2026-06-03)"
            else "IRA 2017 s. 37, Third Schedule; First Schedule para 1 (2) (a) (10 % before 2026-06-03)")) }

def capitalFamilies26 : List Family := [gains26]

/- Guards: the rate by date, and a gain of 1 000 000 at both rates (2025 model: 100 000). -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard gainsRateOn "2026-06-02" = 1000 ∧ gainsRateOn "2026-06-03" = 1500 ∧ gainsRateOn "2026-07-01" = 1500
def hG : HouseholdLine := { id := "a", adults := [{ age := 40 }], capitalGains := 1000000 }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((k26.computeWith [] hG).surtaxes.lookup "gainsInvestmentAssets10") = some 150000
#guard ((LkTax.country.computeWith [] hG).surtaxes.lookup "gainsInvestmentAssets10") = some 100000
#guard (gains26.run [] { id := "t", year := 2026, household := { id := "t" }, disposals := [{ kind := .land, proceeds := 2000000, cost := 1000000 }] } []).map (·.due) == [150000]
#guard (LkGlobal.Capital.fam1.run [] { id := "t", household := { id := "t" }, disposals := [{ kind := .land, proceeds := 2000000, cost := 1000000 }] } []).map (·.due) == [100000]
-- a bond realised at a gain of 29 800 000 bears 15 % = 4 470 000 (2026 key, undated)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (gains26.run [] { id := "t", year := 2026, household := { id := "t" }, disposals := [{ kind := .bonds, proceeds := 29800001, cost := 1 }] } []).map (·.due) == [4470000]
/- Income tax unchanged: wages 4 000 000 give the same tax in both years. -/
def hW : HouseholdLine := { id := "a", adults := [{ age := 40, wages := 4000000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] hW).incomeTax = (LkTax.country.computeWith [] hW).incomeTax

end LkGlobal.Y2026.Pit
