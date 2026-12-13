import FjGlobal.MF
import TaxKernel.Keys
import TaxKernel.KeyRead
import FjGlobal.ChargeIds

/-!
# Fiji: company capital-account share gains, 2025 and 2026

Income Tax Act 2015 ss 2, 18, 64–67; Rates Regulations Schedule (7).
FRCS consolidated Act revised 1 August 2025:
https://frcs.org.fj/files/2026/06/INCOME-TAX-ACT-2015-Revised-to-1-August-2025.pdf
SHA256 87855fedb8d9b58c8b4a64a25d40ba48fc1f7f4fd6a2335fd2c1b7378d3bf4c4.
Original English: "The rate of Capital Gains Tax is ... 10%";
s 67(1)(c): "shares listed on the South Pacific Stock Exchange".
These provisions are unchanged for 2026. Act 14/2026 s 5 adds a separate
Access to Business Funding Act exemption from 1 August 2026, not priced here.

The composer's shareGain/liquidationGain are gains included in accounts profit.
Each scalar represents one capital disposal, not a net portfolio result. A
revenue-account disposal remains in ordinary taxable profit (ss 17, 18, 66(3)).
An exchange name is necessary for the SPSE exception: a generic listed fact is
insufficient. Foreign tax credits and other conditional exemptions are not priced.

Listed-company rates: LN 55/2023, 31 July 2023, reg 2 replacing reg 10:
"The tax rate of 15% applies ... until the end of the company's 7th tax year
from the date of listing"; "The tax rate of 25% applies ... more than 7 tax years".
https://www.laws.gov.fj/api/show_pdf_lawsaspublished/1555
SHA256 413c61a7f15c16e692003f62ee5d46359e8213e309a3e0de541dda2b5900c6e9.
The existing company flag listed denotes the SPSE class. Its tax-year index
from listing is required; the unsupported class never receives the old 20% rate.
-/

namespace FjGlobal.CxeConcepts
open TaxKernel TaxKernel.Global Lean

def companyJson (g : CanonGlobal) : Json := g.raw.getObjValD TaxKernel.K.«company».name

def text (j : Json) (k : String) : String :=
  match j.getObjVal? k with | .ok (.str s) => s | _ => ""

def revenueAccount (g : CanonGlobal) : Bool :=
  TaxKernel.K.«shareGainsRevenueAccount».bool (companyJson g)

def gains (g : CanonGlobal) : List (String × Int) :=
  [ ("shareGain", TaxKernel.K.«shareGain».int (companyJson g)),
    ("liquidationGain", TaxKernel.K.«liquidationGain».int (companyJson g)) ]

def exchange (g : CanonGlobal) : String := text (companyJson g) "participationExchange"

def spse (g : CanonGlobal) : Bool :=
  TaxKernel.K.«participationListed».bool (companyJson g) &&
  (exchange g == "SPSE" || exchange g == "South Pacific Stock Exchange")

def unpriced (g : CanonGlobal) : Bool :=
  let j := companyJson g
  (TaxKernel.K.«participationListed».bool j && exchange g == "") ||
  TaxKernel.K.«shareGainsMultipleDisposals».bool j ||
  (TaxKernel.K.«nonResident».bool j && !TaxKernel.K.«participationFijiAsset».bool j) ||
  TaxKernel.K.«shareGainsConditionalExemption».bool j ||
  (0 < TaxKernel.K.«shareGainsForeignTaxPaid».int j)

def statute : String :=
  "Income Tax Act 2015 ss 2, 64-67; Income Tax (Rates of Tax and Levies) Regulations 2016 Schedule (7): capital share gains 10%; s 67(1)(c): SPSE shares exempt; 2025 and 2026"

def listingIndex (g : CanonGlobal) : Int := TaxKernel.K.«listingTaxYearIndex».int (companyJson g)

def listingUnpriced (g : CanonGlobal) : Bool :=
  let e := text (companyJson g) "listingExchange"
  listingIndex g <= 0 || (e != "" && e != "SPSE" && e != "South Pacific Stock Exchange")

/-- Income Tax (Rates of Tax and Levies) Regulations 2016 Schedule para (3)(b), law/rates_schedule_20261126.txt
    (sha256 d36a011fa6b68928), 2026: "in respect of a company listed on the South Pacific Stock Exchange for a period of
    7 tax years from the date of listing ... 15% for tax year 2023 onwards"; para (3)(c) "in respect of any other company
    ... 25% for tax year 2023 onwards". -/
def listedYears : Int := 7
def listedRate : Int := 1500
def laterRate : Int := 2500
/-- Rates Schedule para (7), same file: "The rate of Capital Gains Tax is ... 10%". -/
def cgtRate : Int := 1000
-- provenance: statute (Rates Regulations 2016 Schedule para (3)(b),(c),(7), law/rates_schedule_20261126.txt, 2026)
theorem anchor_listed : listedYears = 7 ∧ listedRate = 15 * 100 ∧ laterRate = 25 * 100 ∧ cgtRate = 10 * 100 := by decide

/-- Replace the former listed-class rate after the year's existing profit and
loss computation. Withholding and other charges retain their own calculation. -/
def companyCharge (g : CanonGlobal) (c : Charge) : Option Charge :=
  if g.entity != .company || !g.company.flags.contains "listed" || !c.isId FjGlobal.ChargeIds.IncomeTaxOnCompanies then some c else
  if listingUnpriced g then none else
  let rate := if listingIndex g <= listedYears then listedRate else laterRate
  -- L057 (reviewer D13): the rebuilt CIT charge keeps its typed id (it is the same charge at the listed-company rate)
  some (charge c.oecd c.tax (chargeId := c.chargeId) c.base (fun _ => c.relieved)
    (fun x => divR .down (rate * x) BP) c.credit
    (event := c.event) (level := c.level) (bearer := c.bearer)
    (statute := "Income Tax (Rates of Tax and Levies) Regulations 2016 reg 10(2)-(3), LN 55/2023: SPSE listed-company tax years 1-7 at 15%, later years 25%; 2025 and 2026"))

def charges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || revenueAccount g || unpriced g then [] else
  (gains g).filterMap fun (event, amount) =>
    if amount <= 0 then none else some
      (charge .cit "Capital Gains Tax on company shares" amount
        (fun x => if spse g then 0 else x)
        (fun x => divR .down (cgtRate * x) BP)
        (event := event) (statute := statute))

/-- Capital gains and losses are separated from accounts profit; no capital loss
reduces the gain on another disposal (s 66(2)). Revenue income is already taxed. -/
def wrapCit (f : Family) : Family :=
  if f.covers.any (· == .cit) then
    { f with run := fun args g prior =>
        let result := if g.entity != .company || revenueAccount g then f.run args g prior else
          let capital := isum ((gains g).map (·.2))
          if capital == 0 then f.run args g prior else
          f.run args { g with company := { g.company with profit := g.company.profit - capital } } prior
        result.filterMap (companyCharge g) }
  else f

def unknown (g : CanonGlobal) : List String :=
  if g.entity != .company || revenueAccount g || (gains g).all (·.2 == 0) then [] else
  let j := companyJson g
  (if TaxKernel.K.«participationListed».bool j && exchange g == "" then
    ["1200 company share gains: listing exchange absent; SPSE exemption and CGT not computed"] else []) ++
  (if TaxKernel.K.«shareGainsMultipleDisposals».bool j then
    ["1200 company share gains: separate disposal gains required by s 66(2); CGT not computed"] else []) ++
  (if TaxKernel.K.«nonResident».bool j && !TaxKernel.K.«participationFijiAsset».bool j then
    ["1200 non-resident company share gains: Fiji-asset scope not established; CGT not computed"] else []) ++
  (if TaxKernel.K.«shareGainsConditionalExemption».bool j then
    ["1200 company share gains: conditional exemption under s 67 other than SPSE not computed"] else []) ++
  (if 0 < TaxKernel.K.«shareGainsForeignTaxPaid».int j then
    ["1200 company share gains: foreign tax credit eligibility under s 68 not computed"] else [])

def family : Family :=
  { name := "1200 company capital share gains", covers := [.cit],
    run := fun _ g _ => charges g }

def listingUnknown (g : CanonGlobal) : List String :=
  if g.entity == .company && g.company.flags.contains "listed" && listingUnpriced g then
    ["1200 listed company: SPSE listing tax-year index or class not established; company income tax not computed"] else []

def withCxe (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families.map wrapCit ++ [family],
    unsupported := fun args g => m.unsupported args g ++ unknown g ++ listingUnknown g }

def dated (d : DatedModel) : DatedModel :=
  { d with base := withCxe d.base, years := d.years.map withCxe }

end FjGlobal.CxeConcepts
