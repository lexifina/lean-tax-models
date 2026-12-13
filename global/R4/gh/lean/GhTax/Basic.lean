import TaxKernel.World
import TaxKernel.WellFormed

/-!
# Ghana: income tax of a resident individual, Income Tax Act 2015 (Act 896) as amended, year of assessment 2025

Sources (files in `gh/law/`):
* Income Tax Act 2015 (Act 896) as enacted (GRA "Acts" page, gra.gov.gh/wp-content/uploads/2020/09/INCOME-TAX-ACT-2015-
  ACT-896.pdf, a 182-page scan read by OCR, `act896_ocr.txt`). s. 51: "In arriving at the chargeable income of a
  resident individual for a year of assessment ... deduct the personal reliefs specified in the Fifth Schedule". Fifth
  Schedule para. 1: "(a) ... a dependant spouse or at least two dependant children ... two hundred currency points; ...
  (c) ... sixty years of age and above ... two hundred currency points; (d) ... sponsoring the education of the child
  or ward ... two hundred currency points per child or ward up to a maximum of three ..."; the interpretation section:
  "'currency point' means one Cedi". No amendment of the Fifth Schedule was found in the amending Acts read (1071, 1094,
  1111, 1134, the 2021 Act) nor in Global law's Ghana record (Acts 902, 907, 941, 956, 973).
* Income Tax (Amendment) (No. 2) Act 2023 (Act 1111), date of assent and gazette 29 December 2023 (Parliament of Ghana
  repository, handle 123456789/3974; scan, OCR checked against the page image of p. 3): First Schedule para. 1(1):
  "First GH¢5,880 Nil | Next GH¢1,320 5 per cent | Next GH¢1,560 10 per cent | Next GH¢38,000 17.5 per cent | Next
  GH¢192,000 25 per cent | Next GH¢366,240 30 per cent | Exceeding GH¢600,000 35 per cent". The "Next" amounts add up
  to 605,000, not 600,000 (FINDINGS F1). In force for 2024 and 2025: the next change is Act 1178 from 1 September 2026
  (GRA notice "Amendments - Income Tax Act, 2026 (Act 1178)"). The Income Tax (Amendment) Act 2025 (Act 1134, assent
  2 April 2025) only removes withholding on lottery winnings and unprocessed gold.
* National Pensions Act 2008 (Act 766) (Global law `ghana/national/acts/act/2008/766`, official text on
  repository.parliament.gh) s. 3(1): "a worker's contribution of an amount equal to five and half per centum of the
  worker's salary"; s. 89(1): "Tax is not payable by an employer or employee in respect of contribution towards
  retirement or pension schemes under this Act". s. 63(3): "Despite subsection (1) the maximum contribution shall not exceed thirteen and half per centum of a
  maximum amount that may be determined periodically by the Trust in consultation with the Board of the Authority"
  (official Parliament copy, 12 Dec 2008, SHA-256 b6d33af177a4b1b2f91a8346fc3bc88c6e990e22fcca93a94e745dcc85830e86).
  The official SSNIT Public Notice of 13 January 2026 ("Maximum and Minimum Insurable Earnings for 2026",
  gh_ssnit_minmax_2026_notice.pdf, SHA-256 71df42f118d1f7aefa135d3aa57c4ab6a846e0298cc1a8f3af506785bba756ba) states
  that SSNIT "has increased the maximum insurable earning for 2026 from GHS 61,000.00 to GHS 69,000.00", stating the
  2025 monthly maximum insurable earning of GHS 61,000 (annual 732,000, worker 5.5 % cap 40,260; corroborated by NPRA
  Annual Report 2025 p. 16, SHA-256 ab9599f487a8362cac7f80ac2b480540c1398338963b5b100df37df0ebf31381). Annual wages
  are treated as 12 equal monthly periods; basic-salary components and s. 59-60 age/membership history are not inputs.
-/

namespace GhTax
open TaxKernel

/-- Act 1111 First Schedule para. 1(1), read with the explicit threshold of row 7 (35 % above 600,000): band 6 then
    covers 238,760 - 600,000 (361,240 instead of the printed 366,240). -/
def schedExplicit : Schedule :=
  Schedule.ofList [(0, 0), (5880, 500), (7200, 1000), (8760, 1750), (46760, 2500), (238760, 3000), (600000, 3500)]

-- provenance: property (well-formedness of the parameter record)
theorem schedExplicit_valid : TaxKernel.Schedule.wf schedExplicit = true := by decide
/-- The same table read as a chain of "Next" amounts: 30 % up to 605,000, 35 % above. -/
def schedChain : Schedule :=
  Schedule.ofList [(0, 0), (5880, 500), (7200, 1000), (8760, 1750), (46760, 2500), (238760, 3000), (605000, 3500)]

-- provenance: property (well-formedness of the parameter record)
theorem schedChain_valid : TaxKernel.Schedule.wf schedChain = true := by decide
/-- Act 766 s. 3(1). -/
def ssnitRate : Int := 550
/-- Act 766 s. 63(3); SSNIT Public Notice of 13 Jan 2026 ("from GHS 61,000.00 to GHS 69,000.00"): 2025 monthly MIE. -/
def mie25 : Int := 61000
/-- Fifth Schedule (currency points = cedis). -/
def reliefFamily : Int := 200
def reliefAged : Int := 200
def reliefEducation : Int := 200
def reliefEducationMax : Nat := 3

/-- Act 896 s. 51 and Fifth Schedule para. 1(a): the claimant must have "a dependant spouse or at least two dependant children". -/
def familyReliefFor (c : HouseholdLine) : Int :=
  if (c.bool? "ghFamilyReliefEligible").getD false then reliefFamily else 0

def pct (bp x : Int) : Int := divR .down (bp * x) BP

structure Person where
  tax : Int
  chargeable : Int
  ssnit : Int
  relief : Int

def person (chain : Bool) (a : Adult) (relief : Int) : Person :=
  let w := pos a.wages
  let ssnit := pct ssnitRate (min w (12 * mie25))
  -- Income Tax Act 2015 (Act 896) s. 17: an unrelieved loss from a business is deducted in ascertaining income from
  -- a business (or, s. 17 (4), an investment), not from employment income (as the 2026 file already has it).
  let assessable := pos (w - ssnit) + pos a.selfEmployment
  let ci := pos (assessable - relief)
  let s := if chain then schedChain else schedExplicit
  { tax := s.tax Rule.unitDown ci, chargeable := ci, ssnit := ssnit, relief := min relief assessable }

/- Act 766 s. 3(1) (2025): “a worker's contribution of an amount equal to five and half per centum of the worker's salary for the period.” For the DEV input GHS5,166 (annual wages), summing the linear 5.5% across twelve assumed equal periods gives GHS284.13; the whole-GHS output is GHS284. These are test input/output values, not statutory figures. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (person false { age := 34, wages := 5166 } 0).ssnit = 284
#guard (person false { age := 40, wages := 12 * 61000 } 0).ssnit = 40260
#guard (person false { age := 40, wages := 12 * 70000 } 0).ssnit = 40260

def out (c : HouseholdLine) : Out :=
  let chain := (c.str? "gh1111Reading").getD "" == "next"
  let inSchool := Int.ofNat (min ((c.int? "childrenInSchool").getD 0).toNat reliefEducationMax)
  -- the family and education reliefs go to the first adult (one relief per child, Fifth Schedule para. 2)
  let r1 := familyReliefFor c + reliefEducation * inSchool +
            (if c.adult1.age ≥ 60 then reliefAged else 0)
  let p1 := person chain c.adult1 r1
  let ps := p1 :: (match c.adult2? with
    | some b => [person chain b (if b.age ≥ 60 then reliefAged else 0)]
    | none => [])
  let unsup :=
    (if c.interest ≠ 0 || c.dividends ≠ 0 || c.rentalIncome ≠ 0 then ["interest, dividends and rents: final withholding not modelled"] else []) ++
    (if c.capitalGains ≠ 0 then ["gains not modelled"] else []) ++
    (if (c.adults.map (·.pension)).any (· ≠ 0) then ["pensions not modelled (exempt from SSNIT, Act 766 s. 89(2))"] else [])
  Out.make c "GH" "GHS" (sumInts (ps.map (·.tax))) (employeeSocial := sumInts (ps.map (·.ssnit)))
    (detail := [Out.d "chargeableIncome" (sumInts (ps.map (·.chargeable))), Out.d "reliefs" (sumInts (ps.map (·.relief))),
      Out.dStr "reading" (if chain then "Act 1111 bands as a chain of Next amounts (35 % above 605,000)" else "Act 1111 row 7 threshold (35 % above 600,000)"),
      Out.dStr "note" "individual taxation; employee SSNIT 5.5 % exempt (Act 766 s. 89) and capped at 2025 MIE GHS61,000/month (Act 766 s. 63(3)); Fifth Schedule reliefs (spouse/children 200, aged 200, education 200 per child up to 3)"])
    (unsupported := unsup ++ ["family relief needs ghFamilyReliefEligible for the first adult's confirmed dependency and eligibility (default false)",
      "education relief needs input childrenInSchool (default 0)", "disability and dependant-relative reliefs need inputs not in the contract",
      "business income taxed on the same scale without business deductions"])

def country : Country := { code := "GH", name := "Ghana (Income Tax Act 2015, Act 896)", currency := "GHS", year := "2025", compute := out }

/-- The default schedule (the explicit-threshold reading). -/
def sched : Schedule := schedExplicit

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
theorem sched_progressive : sched.progressive = true := by decide
theorem chain_progressive : schedChain.progressive = true := by decide

/- The two readings differ on chargeable income between 600,000 and 605,000 only: at most 5 % of 5,000 = 250 cedis. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard schedChain.tax Rule.unitDown 605000 + 250 = schedExplicit.tax Rule.unitDown 605000
#guard schedChain.tax Rule.unitDown 600000 = schedExplicit.tax Rule.unitDown 600000
#guard schedChain.tax Rule.unitDown 700000 + 250 = schedExplicit.tax Rule.unitDown 700000
/- The "Next" amounts of Act 1111 sum to 605,000 while row 7 starts at 600,000; Act 1094 (2023) summed to 600,000. -/

/- readings.json GH-1 (open). The GRA's own table for 2024 (in force through August 2026; GRA PAYE page captured
2025-03-25, `gh/law/gh_gra_paye_page_wb20250325.html`, sha256 978311f1…) prints "Next 366,240 | 30 | 109,872 |
605,000 | 164,744" (rate, tax payable, cumulative income, cumulative tax) and then "Exceeding 600,000 | 35"; the
monthly table likewise "Next 30,520 | 30 | 9156.00 | 50,416.67 | 13,728.67" then "Exceeding 50,000.00 | 35". Its
cumulative columns follow the chain of Next amounts (checked below), its last row the explicit threshold, so the
administrator's table repeats the conflict rather than settling it; Acts 1094 and 1178 both make the Next amounts
add up to 600,000. The default stays the explicit threshold. -/
-- provenance: independent (GRA's printed cumulative-tax column, 2024 table, not the model's output)
#guard schedChain.tax Rule.unitDown 7200 = 66 ∧ schedChain.tax Rule.unitDown 8760 = 222 ∧
  schedChain.tax Rule.unitDown 46760 = 6872 ∧ schedChain.tax Rule.unitDown 238760 = 54872 ∧
  schedChain.tax Rule.unitDown 605000 = 164744
-- provenance: regression (the explicit reading at the GRA's cumulative point; 250 GHS above the GRA's column)
#guard schedExplicit.tax Rule.unitDown 605000 = 164994
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard 5880 + 1320 + 1560 + 38000 + 192000 + 366240 = 605000
#guard 4824 + 1320 + 1560 + 36000 + 196740 + 359556 = 600000

end GhTax
