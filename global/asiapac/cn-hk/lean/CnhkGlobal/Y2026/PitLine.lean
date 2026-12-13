import CnhkGlobal.Pit

/-!
# Hong Kong SAR: salaries tax for the year of assessment 2026/27 (key 2026)

IRO (Cap. 112), HKLII consolidation of 22.5.2026 (id 55836, the latest on 23.11.2026), as amended by the Inland
Revenue (Amendment) Ordinance 2026 (Ord. No. 2 of 2026, gazetted 22.5.2026; IRD "2026-27 Budget - Tax Measures"):
* **Sch. 4 "For the year of assessment 2026/27 and for each year after that year"**: basic 145,000 (was 132,000),
  married person's 290,000 (264,000), child 140,000 for each child (130,000) under s. 31 (1), (1A) and the new
  s. 31 (1B) (a further allowance in the year after the year of birth), single parent 145,000 (132,000).
* **Sch. 2, Sch. 1 (a)**: unchanged (2018/19 on; 2024/25 on). **Sch. 3B, 3F, s. 26C (2A)** and the MPF Schemes
  Ordinance (Cap. 485, consolidation of 5.10.2026) Sch. 2 and 3: unchanged.
* **Sch. 43** lists no year after 2025/26: no reduction for 2026/27.
Grade A. Builder W2.
-/

namespace CnhkGlobal.Y2026
open TaxKernel TaxKernel.Global Lean CnhkGlobal.Salaries

def p26 : Params :=
  { p25 with ya := "2026/27", basic := 145000, married := 290000, child := 140000, childBirth := 140000,
             childNext := 140000, singleParent := 145000,
             -- GovHK Sch. 4 2026/27: "who is 55 years old or above but below 60", $27,500.
             ascendant55To59 := 27500,
             -- GovHK Sch. 4 2026/27: "who is 60 years old or above" or under 60 Scheme-eligible, $55,000.
             ascendant60OrScheme := 55000,
             -- Sch. 3C (Ord. 2 of 2026 s. 4): "2026/27 onwards", $110,000.
             elderlyCareMax := 110000, cutBp := 0, cutMax := 0,
             statute := "IRO (Cap. 112) ss. 8, 10, 12B, 13, Sch. 2 (2018/19 on), Sch. 1 (a) (2024/25 on: 15 % to $5,000,000, 16 %); ss. 26C, 26G, 26S, Sch. 3B, 3F; ss. 28, 29, 31 (1), (1A), (1B), 32, Sch. 4 (2026/27 on; Ord. 2 of 2026 s. 5); no Sch. 43 reduction for 2026/27; MPF Schemes Ordinance (Cap. 485) s. 7A, Sch. 2, 3" }

def pitLine26 (args : List String) (c : HouseholdLine) : Json := Salaries.line p26 args c

def pitEvidence : String :=
  "IRO Cap. 112 Sch. 4 (2026/27 on), s. 31 (1B) (Ord. 2 of 2026, 22.5.2026; HKLII version 22.5.2026); Sch. 1, 2, 3B, 3F unchanged; Sch. 43 none for 2026/27 (grade A, builder W2)"

-- IRD Examples (example2627.pdf), 2026/27 columns
-- Example 1: 380,000 less basic 145,000: NCI 235,000, tax 21,950, no reduction
-- provenance: official-example (cited, unverified)
#guard (assess p26 "x" 380000 0 145000).nci == 235000
#guard (assess p26 "x" 380000 0 145000).due == 21950
-- Example 2: 500,000 less TVC 60,000; 145,000 + 145,000 + 140,000: NCI 10,000, tax 200
#guard (assess p26 "x" 500000 60000 430000).due == 200
-- Example 3 (joint): MPA 290,000 + child 140,000 + additional (s. 31 (1B)) 140,000 + 2 x 82,500 = 735,000: NCI 57,000, tax 1,420
-- provenance: official-example (cited, unverified)
#guard (assess p26 "x" 920000 128000 735000).nci == 57000
#guard (assess p26 "x" 920000 128000 735000).due == 1420
-- Example 4: 5,300,000 less 210,000; MPA 290,000: progressive 798,000, two-tiered standard 764,400 charged
#guard (assess p26 "x" 5300000 210000 290000).progressive == 798000
#guard (assess p26 "x" 5300000 210000 290000).standard == 764400
#guard (assess p26 "x" 5300000 210000 290000).due == 764400
-- GovHK standard rate zone 2026/27: single 2,132,500; married + 2 children 6,490,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (assess p26 "x" 2132500 0 145000).progressive == 319875
#guard (assess p26 "x" 2132500 0 145000).standard == 319875
#guard (assess p26 "x" 6490000 0 570000).progressive == 988400
#guard (assess p26 "x" 6490000 0 570000).standard == 988400

-- the year boundary (same household through both keys)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (compute p26 hEx1).total == 21950
#guard (compute p25 hEx1).total == 21160
-- MPF unchanged: 380,000 - 18,000 - 145,000 = 217,000: 18,890 (2025/26: 18,100 after the reduction)
#guard (compute p26 hEx1m).total == 18890
#guard (compute p26 hEx2).total == 200
-- married person's allowance 290,000: NCI 310,000: 34,700 (2025/26: 36,120)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (compute p26 hOne).total == 34700
-- joint: 850,000 - 290,000 = 560,000: 77,200 (2025/26: 78,620)
#guard (compute p26 hJoint).total == 77200
#guard (compute p26 hJoint).mode == .joint
-- year of birth: 290,000 + 2 x 140,000: NCI 430,000: 55,100
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (compute p26 hBirth).total == 55100
-- s. 31 (1B), new: the year after birth gets the further 140,000 too (2025/26: none, 82,020)
#guard (compute p26 hNext).total == 55100
#guard (compute p25 hNext).total == 82020
-- unchanged where no tax is due in either year
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (compute p26 hNone).total == (compute p25 hNone).total
#guard (charges (pitLine26 [] hEx1)).map (·.due) == [21950]
#guard (charges (pitLine26 [] hEx1)).map (·.credit) == [0]
-- a company line without a household: the line reads nothing it cannot (no panic), one zero charge
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (charges (pitLine26 [] { id := "co", raw := Json.null })).map (·.due) == [0]

-- O3C literal pins: begin
-- provenance: statute (IRO ss. 30/30A (1), (1A), Sch. 4 2026/27: parent aged 60+: 55,000; 55-59: 27,500; s. 26D, Sch. 3C 2026/27: elderly care up to 110,000 for a person aged 60+)
def o3cAsc (age mx paid : Nat) : Json := Json.mkObj [("personKey", Json.str "p1"), ("relationship", Json.str "naturalParent"), ("ageAtQualifyingTime", toJson age), ("maximumAgeDuringYear", toJson mx), ("governmentDisabilityAllowanceEligibleAtAnyTimeDuringYear", Json.bool false), ("governmentDisabilityAllowanceEligibleAtQualifyingTime", Json.bool false), ("elderlyResidentialCareDeductionAllowedCount", toJson (0 : Nat)), ("elderlyResidentialCare", Json.mkObj [("allocation", Json.mkObj [("eligibleResidentialCareExpenseClaimantCount", toJson (1 : Nat)), ("selectedDeduction", Json.str "elderlyResidentialCare"), ("selectedClaimant", Json.str "adult1")]), ("parentOrGrandparentAllowanceAllowedCount", toJson (0 : Nat)), ("payer", Json.str "adult1"), ("payee", Json.str "home"), ("careReceivedDuringAssessmentYear", Json.bool true), ("homeInHongKong", Json.bool true), ("licenceBasis", Json.str "cap459Licence"), ("licenceInForceForCare", Json.bool true), ("residentialCarePaymentsExcludingMedicalAndPrivateExpenses", toJson paid), ("reimbursementsOfThosePayments", toJson (0 : Nat))])]
def o3cCare (age mx paid : Nat) : Int :=
  elderlyCareDeductionFor p26 { id := "a", adults := [{ age := 40, wages := 400000 }], raw := Json.mkObj [("dependentAscendants", Json.arr #[o3cAsc age mx paid])] } (o3cAsc age mx paid)
-- paid 150,000 capped at 110,000; paid 100,003 below the cap; aged 59 all year: no deduction; 59 turning 60: 100,003
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard o3cCare 60 60 150000 == 110000
#guard o3cCare 60 60 100003 == 100003
#guard o3cCare 59 59 150000 == 0
#guard o3cCare 59 60 100003 == 100003
#guard ascendantBand p26 (o3cAsc 60 60 0) == 55000
#guard ascendantBand p26 (o3cAsc 59 59 0) == 27500
#guard ascendantBand p26 (o3cAsc 55 55 0) == 27500
#guard ascendantBand p26 (o3cAsc 54 54 0) == 0
-- under 60 at the qualifying time but 60 later in the year: neither band (s. 30 (1A) lower band needs no 60 in the year)
#guard ascendantBand p26 (o3cAsc 59 60 0) == 0
-- O3C literal pins: end

end CnhkGlobal.Y2026
