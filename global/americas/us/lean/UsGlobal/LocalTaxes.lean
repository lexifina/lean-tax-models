import UsGlobal.NyPit
/-!
# US local income taxes: New York City resident personal income tax, Yonkers resident income tax surcharge
(usbaws1, 30 Nov 2026)

Official text read (tax.ny.gov, which publishes the rate schedules of N.Y. Tax Law § 1304 / NYC Admin. Code
§ 11-1701 and the credits of Tax Law §§ 1310, 1321):
- Instructions for Form IT-201, 2025 (tax.ny.gov/pdf/current_forms/it/it201i.pdf, read 2026-11-30): line 47 "New York
  City taxable income" = line 38 (New York taxable income). NYC tax rate schedule: married filing jointly "$0 $21,600
  3.078% of taxable income", "$21,600 $45,000 $665 plus 3.762% of the excess over $21,600", "$45,000 $90,000 $1,545
  plus 3.819% of the excess over $45,000", "$90,000 ... $3,264 plus 3.876%"; single / separate 12,000 / 25,000 / 50,000
  with $369 / $858 / $1,813; head of household 14,400 / 30,000 / 60,000 with $443 / $1,030 / $2,176.
  NYC household credit (line 48; not for a taxpayer who can be claimed as a dependent), by federal AGI: Table 4
  (single) $15 to $10,000, $10 to $12,500; Table 5 (joint, head of household) per exemption $30 to $15,000, $25 to
  $17,500, $15 to $20,000, $10 to $22,500; Table 6 (separate) $15 / $13 / $8 / $5 per exemption.
  NYC school tax credit (fixed amount, line 69; income $250,000 or less, not a dependent): $63 single, separate, head
  of household; $125 joint. NYC school tax credit (rate reduction amount, line 69a; income $500,000 or less): joint
  0.171 % of NYC taxable income to $21,600, then $37 plus 0.228 % of the excess; single / separate $21 over $12,000;
  head of household $25 over $14,400. Both are refundable.
  Yonkers resident income tax surcharge worksheet: New York State tax after the listed credits times 16.75 %.
- Instructions for Form IT-2105, 2026 estimated tax (read 2026-11-30): the 2026 NYC rate schedule is the same as above
  (3.078 / 3.762 / 3.819 / 3.876 % on the same brackets); line 22a "the current rate for Yonkers is 16.75%".
Not modelled: Yonkers nonresident earnings tax (Form Y-203 instructions not reachable, 404), NYC UBT, NYC credits
other than those listed, part-year residence, § 612 modifications (NY taxable income as in UsGlobal/NyPit.lean).

| Key (household) | Meaning |
|---|---|
| `usState` = "NY" and `city` ("New York", "New York City", "NYC", "Yonkers") or `county` (Bronx, Kings, New York, Queens, Richmond) | place of residence |
| `nycResident`, `yonkersResident` (default `nyResident`, default true) | resident of the city |
-/
namespace UsGlobal.LocalTaxes
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def hr (g : CanonGlobal) : Json := g.household.raw
def yearOk (g : CanonGlobal) : Bool := g.year == 2025 || g.year == 2026

/-- federal AGI proxy, the same sum as `UsGlobal.States.gross` (which imports this module). -/
def agiOf (g : CanonGlobal) : Int :=
  g.household.gross + pos (intField (hr g) "retirementIncome") + isum (g.incomes.map (·.amount))

/-- rows (over, tax at that point, rate in thousandths of a per cent, per 100,000) -/
def tblK (rows : List (Int × Int × Int)) (ti : Int) : Int :=
  let r := (rows.filter (fun (lo, _, _) => lo ≤ ti)).getLastD (0, 0, 0)
  r.2.1 + divR .down ((ti - r.1) * r.2.2) 100000

/-- NYC Admin. Code § 11-1701 (Tax Law § 1304) schedule as published for 2025 (IT-201-I) and 2026 (IT-2105-I). -/
def nycTax (status : String) (ti : Int) : Int :=
  if status == "MFJ" then tblK [(0, 0, 3078), (21600, 665, 3762), (45000, 1545, 3819), (90000, 3264, 3876)] ti
  else if status == "HOH" then tblK [(0, 0, 3078), (14400, 443, 3762), (30000, 1030, 3819), (60000, 2176, 3876)] ti
  else tblK [(0, 0, 3078), (12000, 369, 3762), (25000, 858, 3819), (50000, 1813, 3876)] ti

/-- NYC household credit, IT-201-I Tables 4-6 (by federal AGI; per exemption for joint / head of household / separate). -/
def nycHouseholdCredit (status : String) (nEx agi : Int) : Int :=
  if status == "S" then (if agi ≤ 10000 then 15 else if agi ≤ 12500 then 10 else 0)
  else if status == "MFS" then nEx * (if agi ≤ 15000 then 15 else if agi ≤ 17500 then 13 else if agi ≤ 20000 then 8 else if agi ≤ 22500 then 5 else 0)
  else nEx * (if agi ≤ 15000 then 30 else if agi ≤ 17500 then 25 else if agi ≤ 20000 then 15 else if agi ≤ 22500 then 10 else 0)

/-- NYC school tax credit, rate reduction amount (line 69a). -/
def nycRateReduction (status : String) (ti : Int) : Int :=
  let (lo, base) : Int × Int := if status == "MFJ" then (21600, 37) else if status == "HOH" then (14400, 25) else (12000, 21)
  if ti ≤ lo then divR .down (pos ti * 171) 100000 else base + divR .down ((ti - lo) * 228) 100000

def isNyc (h : Json) : Bool :=
  (["New York", "New York City", "NYC"] : List String).contains (strField h "city")
  || (strField h "city" == "" && (["Bronx", "Kings", "New York", "Queens", "Richmond"] : List String).contains (strField h "county"))

def nyStatus (g : CanonGlobal) : String :=
  let h := hr g
  let hh := g.household
  let mfs : Bool := strField h "filingStatus" == "MFS" || (hh.married && hh.adults.length < 2)
  if mfs then "MFS" else if hh.married then "MFJ" else if !hh.children.isEmpty then "HOH" else "S"

/-- NY taxable income as UsGlobal/NyPit.lean computes it (§ 614 standard deduction, § 616 dependent exemptions). -/
def nyTi (g : CanonGlobal) (status : String) (agi : Int) : Int :=
  let h := hr g
  let std : Int := if boolField h "claimedAsDependent" then 3100
    else if status == "MFJ" then 16050 else if status == "HOH" then 11200 else 8000
  pos (agi - std - 1000 * g.household.children.length)

def nycCharges (g : CanonGlobal) : List Charge :=
  let h := hr g
  if !yearOk g || strField h "usState" != "NY" || !isNyc h then [] else
  if !boolField h "nycResident" (boolField h "nyResident" (boolField h "resident" true)) then [] else
  let agi := agiOf g
  let status := nyStatus g
  let ti := nyTi g status agi
  let tax := nycTax status ti
  let dep := boolField h "claimedAsDependent"
  let nEx : Int := (if status == "MFJ" then 2 else 1) + g.household.children.length
  let hhc := if dep then 0 else min tax (nycHouseholdCredit status nEx agi)
  let fixed := if dep || agi > 250000 then 0 else (if status == "MFJ" then 125 else 63)
  let rr := if agi > 500000 then 0 else nycRateReduction status ti
  [charge .pit "New York City resident personal income tax" agi (fun _ => ti) (fun _ => tax)
    (credit := hhc + fixed + rr) (refundable := true) (level := .local)
    (statute := s!"NYC Admin. Code § 11-1701 / N.Y. Tax Law § 1304 (rates as published in IT-201-I 2025 and IT-2105-I 2026; {status}); NYC household credit (IT-201-I Tables 4-6); NYC school tax credit, fixed amount and rate reduction amount (Tax Law § 1310 (e), IT-201-I lines 69, 69a); {g.year}")]

def yonkersCharges (g : CanonGlobal) : List Charge :=
  let h := hr g
  if !yearOk g || strField h "usState" != "NY" || strField h "city" != "Yonkers" then [] else
  if !boolField h "yonkersResident" (boolField h "nyResident" (boolField h "resident" true)) then [] else
  let agi := agiOf g
  let nys : Int := isum ((NyPit.charges g agi).filter (fun c => c.tax == "New York State personal income tax") |>.map (fun c => pos c.due))
  [charge .pit "Yonkers resident income tax surcharge" nys id (fun x => divR .down (x * 1675) 10000) (level := .local)
    (statute := s!"N.Y. Tax Law § 1321 (Yonkers resident income tax surcharge, 16.75 % of the net state tax as in the IT-201-I 2025 worksheet and IT-2105-I 2026 line 22a); nonresident earnings tax not modelled; {g.year}")]

def family : Family :=
  { name := "1300 US local income taxes (New York City, Yonkers)",
    covers := [.pit],
    run := fun _ g _ => nycCharges g ++ yonkersCharges g }

def families : List Family := [family]

-- hand figures: single NYC TI 92,000 -> 1,813 + 3.876 % x 42,000 = 3,440
#guard nycTax "S" 92000 == 3440
#guard nycRateReduction "S" 92000 == 203
#guard nycTax "MFJ" 21600 == 665
end UsGlobal.LocalTaxes
