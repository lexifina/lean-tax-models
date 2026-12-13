import FjGlobal.MF
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Fiji: company-paid household interest, 2025 and 2026

Income Tax Act 2015 ss 8, 13, 18, 112, 124, 125(1)(c); Rates Schedule (5A)(a).
Original English: "The rates of resident withholding tax ... in respect of an
interest ... 10%"; s125(1)(c) restricts final withholding to the individual's
specified other income. Rental income is ordinary property income under s18.
The final branch below requires no other income; employment finality,
presumptive business, pension and other unhandled classes are not inferred.

LN54/2023 reg3(a): "in Part 4, deleting paragraph (10)"; reg1(2) makes that
deletion effective 1 January 2024. The former company-interest exemption is
therefore absent in BOTH 2025 and 2026. Original Gazette, 31 July 2023:
https://www.laws.gov.fj/api/show_pdf_lawsaspublished/1554
SHA256 7d0a7a228ca1747ce5e57fc8fbb68fde64b1e53b099ce27cdf3db70bc2908cca.
LN12/2025 and LN60/2026 do not restore Part4(10) or change this rate.

Official Act revised 1 August 2025:
https://frcs.org.fj/files/2026/06/INCOME-TAX-ACT-2015-Revised-to-1-August-2025.pdf
SHA256 87855fedb8d9b58c8b4a64a25d40ba48fc1f7f4fd6a2335fd2c1b7378d3bf4c4.
Fresh official s125 and rate copies, operative quotes, hashes and conditions:
owners/FJ/SOURCE_RECONCILIATION.md and FIXES.md. The held Act compilation's
former company-interest exemption is superseded by the primary Gazette.

Existing incomePayers metadata describes a homogeneous household aggregate.
A declared bank or absent payer retains the existing bank route. A resident
non-bank company pays ordinary loan interest; other stated payer/source or
instrument classes receive no charge from this reader and an unsupported line.
The aggregate retains the existing equal allocation between two adults.
Separate interest records and actual withholding credits are not computed here.
The routed PIT line excludes this interest; the family books the appropriate
final withholding or incremental ordinary income tax as a separate charge.
-/

namespace FjGlobal.InterestSource
open TaxKernel TaxKernel.Global Lean

def payer (g : CanonGlobal) : Json :=
  (g.raw.getObjValD TaxKernel.K.«incomePayers».name).getObjValD TaxKernel.K.«interest».name

def payerKind (g : CanonGlobal) : String := TaxKernel.K.«payer».str (payer g)

def active (g : CanonGlobal) : Bool :=
  g.entity != .company && payerKind g != "" && payerKind g != "bank"

def withoutInterest (c : HouseholdLine) : HouseholdLine :=
  if c.interest == 0 then c else
  { c with interest := 0, raw := c.raw.setObjVal! TaxKernel.K.«interest».name (toJson (0 : Int)) }

def amounts (c : HouseholdLine) : List (Nat × Int) :=
  if c.adults.length == 1 then [(0, c.interest)] else
  if c.adults.length == 2 then [(0, half1 c.interest), (1, half2 c.interest)] else []

def recordContextUnknown (g : CanonGlobal) : Bool :=
  g.incomes.any (fun i => i.amount != 0 &&
    (i.kind != .wages && i.kind != .rent || i.foreign || i.person >= g.household.adults.length)) ||
  g.disposals.any (fun d => d.gain != 0)

inductive Mode where
  | finalWithholding | ordinary | unpriced
  deriving BEq

def mode (g : CanonGlobal) (c : HouseholdLine) (i : Nat) : Mode :=
  let instrument := TaxKernel.K.«instrument».str (payer g)
  if payerKind g != "company" || !TaxKernel.K.«payerResident».bool (payer g) ||
      !((c.bool? "resident").getD true) || recordContextUnknown g ||
      (instrument != "" && instrument != "loan") ||
      TaxKernel.K.«withheld».int (payer g) != 0 then .unpriced else
  match c.adults[i]? with
  | none => .unpriced
  | some a =>
    if a.selfEmployment != 0 || a.pension != 0 || a.wages < 0 ||
        c.dividends != 0 || c.capitalGains != 0 || c.charitable != 0 || c.rentalIncome < 0 then .unpriced else
    if c.rentalIncome > 0 then .ordinary else
    if a.wages == 0 then .finalWithholding else .unpriced

/-- Income Tax (Rates of Tax and Levies) Regulations 2016 Schedule para (5A)(a), law/rates_schedule_20261126.txt
    (sha256 d36a011fa6b68928), 2026: "The rates of resident withholding tax are— (a) in respect of an interest 10%". -/
def rwtRate : Int := 1000
-- provenance: statute (Rates Regulations 2016 Schedule para (5A)(a), law/rates_schedule_20261126.txt, 2026)
theorem anchor_rwtRate : rwtRate = 10 * 100 := by decide

def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  let c := m.route g
  let c0 := withoutInterest c
  (amounts c).filterMap fun (i, x) =>
    if x <= 0 then none else
    match mode g c i with
    | .unpriced => none
    | .finalWithholding => some (charge .pit "Resident withholding tax on company-paid interest" x
        (fun z => z) (fun z => divR .down (rwtRate * z) BP)
        (event := s!"adult {i + 1} interest")
        (statute := "ITA 2015 ss112,125(1)(c); Rates Schedule(5A)(a): 10%; no other income; LN54/2023 reg3(a) removes former exemption from1January2024; 2025 and2026"))
    | .ordinary =>
      let d := jsonIncomeTax (m.pit args (FjGlobal.MF.addSE c0 i x)) - jsonIncomeTax (m.pit args c0)
      some (flatCharge .pit "Income tax on company-paid interest" d
        (event := s!"adult {i + 1} interest") (base := x)
        (statute := "ITA 2015 ss8,13,18,125(1)(c): interest included in ordinary income with rental income; individual Rates Schedule(1); 2025 and2026"))

def unknown (m : GlobalModel) (g : CanonGlobal) : List String :=
  if !active g then [] else
  let c := m.route g
  let out := (amounts c).filterMap fun (i, x) =>
    if x == 0 then none else
    if x < 0 then some s!"1100 adult {i + 1} company-interest adjustment: not computed" else
    if mode g c i == .unpriced then
      some s!"1100 adult {i + 1} non-bank interest: payer/source, other-income finality, instrument or credit class not established; interest not computed"
    else none
  if c.interest == 0 && g.incomes.any (fun i => i.kind == .interest && i.amount != 0) then
    out ++ ["1100 non-bank interest: separate income records not computed"] else out

def family (m : GlobalModel) : Family :=
  { name := "1100 company-paid household interest", covers := [],
    run := fun args g _ => if active g then charges m args g else [] }

def wrap (m : GlobalModel) : GlobalModel :=
  { m with
    route := (fun g => if active g then withoutInterest (m.route g) else m.route g),
    families := m.families ++ [family m],
    unsupported := fun args g => m.unsupported args g ++ unknown m g }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }

end FjGlobal.InterestSource
