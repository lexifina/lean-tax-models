import TaxKernel.World
import TaxKernel.WellFormed

/-!
# Bhutan: personal income tax, income year 2025 (calendar year)

Access tier A. Income year 2025 is governed by the Income Tax Act of the Kingdom of Bhutan 2001: the Income Tax Act
of Bhutan 2025 (DRC, `bt/law/Income-Tax-Act-of-Bhutan-2025.pdf`, sha256 d264ef94...) s. 2 "comes into force ... 1st
January 2026" and s. 4 "all provisions of the Income Tax Act of the Kingdom of Bhutan 2001 ... shall continue to apply in
full force and effect until the date on which this Act comes into force". Text used: "Income Tax Act of the Kingdom of
Bhutan 2001_Fourth Edition" (Department of Revenue and Customs, drc.gov.bt/acts-policy, `bt/law/...Fourth-Edition.pdf`,
sha256 ef70913c...), which prints the amendments of the Income Tax (Amendment) Act of Bhutan 2020 with footnotes;
Rules on the Income Tax Act, Fifth Edition (DRC, sha256 05364a73...). Global law holds only the 2001 original
(basic exemption Nu 100,000): superseded for this year.
-/

namespace BtTax
open TaxKernel

def roundR : Rule := { mode := .halfUp }

/-- Part III s. 14 as amended by the Income Tax (Amendment) Act 2020 (footnote 16): nil to Nu 300,000; 10 % to 400,000;
"Nu.10,000.00 plus 15%" to 650,000; "Nu. 47,500.00 plus 20%" to 1,000,000; "Nu. 117,500.00 plus 25%" to 1,500,000;
"Nu. 242,499.00 plus 30% of the amount by which the total net taxable income exceeds Nu.1,500,000.00". -/
def sched : Schedule :=
  Schedule.ofList [(0, 0), (300000, 1000), (400000, 1500), (650000, 2000), (1000000, 2500), (1500000, 3000)]

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide

/-- The table as printed (rate column with its fixed amounts), the statute's literal tax. -/
def printed (x : Int) : Int :=
  if x ≤ 300000 then 0
  else if x ≤ 400000 then divR .halfUp (1000 * (x - 300000)) BP
  else if x ≤ 650000 then 10000 + divR .halfUp (1500 * (x - 400000)) BP
  else if x ≤ 1000000 then 47500 + divR .halfUp (2000 * (x - 650000)) BP
  else if x ≤ 1500000 then 117500 + divR .halfUp (2500 * (x - 1000000)) BP
  else 242499 + divR .halfUp (3000 * (x - 1500000)) BP

/- The printed fixed amounts against the band sums: 10,000 / 47,500 / 117,500 agree; the last row prints 242,499,
one ngultrum below the band sum 242,500 (English and Dzongkha texts alike), so the literal tax falls at 1,500,000. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sched.tax roundR 400000 = 10000 ∧ sched.tax roundR 650000 = 47500 ∧ sched.tax roundR 1000000 = 117500
#guard sched.tax roundR 1500000 = 242500
#guard printed 1500000 = 242500 ∧ printed 1500001 = 242499 ∧ printed 1500003 = 242500

/-- s. 14 A (inserted 2020): "Surcharge at the rate of 10 percent shall be applicable on Personal Income Tax amount if
the annual Personal Income Tax is equal to or more than Nu.1,000,000" (no marginal relief). -/
def surcharge (pit : Int) : Int := if pit ≥ 1000000 then divR .halfUp (1000 * pit) BP else 0

/-- s. 8.3: "Total dividend income from Bhutanese companies not exceeding Nu.30,000 per annum shall be exempt";
read as an exemption of the first Nu 30,000. s. 6.3 (b): "20 per cent of the rental income" for repairs.
s. 5.3: "pension income shall be exempt". s. 12.2-12.3 education Nu 350,000 per child (documents) or Nu 20,000
(without); Rules r. 36 (2)(iv): donations up to "5% of the Total Adjusted Gross Income". -/
def dividendExempt : Int := 30000

/-- The literal-table variant (`--printed`) uses the table as printed; default the band sums. -/
def person (literal : Bool) (wages se div rent pf donation education : Int) : Int × Int × Int :=
  let salary := pos (wages - pf)
  let adj := salary + pos se + pos (div - dividendExempt) + (rent - rent / 5)
  let don := min donation (divR .down (500 * pos adj) BP)
  let ti := pos (adj - don - education)
  let pit := if literal then printed ti else sched.tax roundR ti
  (ti, pit, surcharge pit)


/-! ## Income year 2026: Income Tax Act of Bhutan 2025 (round D4)

Income Tax Act of Bhutan 2025 (DRC, `bt/law/Income-Tax-Act-of-Bhutan-2025.pdf`, sha256 d264ef94...), in force 1 January
2026 (s. 2); Rules on the Income Tax Act of Bhutan 2025 (DRC, drc.gov.bt/wp-content/uploads/2026/01/, `bt/law/d4/
Rules-ITA-2025.pdf`, sha256 3798a629...; only Rules 47-50, 61-64, 148-150 and 153's first sentence read; its Annexure I
withholding tables were not opened: they are a referee dataset). Provisions used:
* Schedule 1 para 1 (individuals): nil to Nu 300,000; "5% of the amount by which the total taxable income exceeds Nu.
  300,000" to 500,000; "Nu. 10,000 plus 10%" to 750,000; "Nu. 35,000 plus 15%" to 1,200,000; "Nu. 102,500 plus 20%" to
  2,000,000; "Nu. 262,500 plus 25%" to 3,500,000; "Nu. 637,500 plus 30%" above (#guards: the printed fixed amounts equal
  the band sums). No surcharge: the 2001 Act's s. 14 A has no counterpart in the 2025 Act.
* s. 44: "deduct 15 per cent of the amount of total employment income of that individual or Nu. 150,000, whichever is
  lower". The employer's contributions to NPPF / approved funds are excluded from employment income (s. 24 (4), within
  the prescribed limits); no deduction of the employee's own provident-fund contribution was found in the Act or Rules:
  btPF1/btPF2 are reported as employeeSocial only.
* Schedule 6: para 1 education (actual, max Nu 350,000, or Nu 50,000 without documents; Rules 47-50: one parent per
  child): input btEducation (adult 1); para 7 donations up to "5 per cent of the person's adjusted income"; para 9
  "Health contribution paid to the recognized agency by an individual, shall be allowed as deduction": inputs
  btHealth1/btHealth2 (annual; the rate is not in the tax law).
* s. 160: parenthood child tax credit for a citizen's child below 18: Nu 1,000 / 1,250 / 5,000 / 10,000 for the first /
  second / third / fourth and later child; s. 162 not refundable; Rules 148-150: one parent per child, never split: the
  model gives each child's credit, largest first, to the parent with the most tax left (reading); s. 161: a child's
  education relief excludes the credit (when btEducation is given the credits are not claimed: reading).
* s. 10 (2), s. 280 (1), Schedule 1 para 7 (2)(b): interest and dividends of individuals are final withholding payments
  at 10 %; Schedule 3 para 8 (fixed-deposit interest to Nu 400,000) and para 9 (dividends to Nu 300,000) exempt.
* Schedule 3 para 13 exempts "Any sums standing to the account of an individual" in an NPPF or Ministry-designated
  approved pension/provident fund. Para 10 separately exempts "Income from deferred annuity scheme by an individual".
  Section 112 treats annuity payments as interest and repayment of capital. A generic adult.pension amount does not
  identify the arrangement or its treatment: the 2026 model leaves that component uncomputed and reports it explicitly.
  The 2025 exemption under the old Act s. 5.3 is unchanged. Official sources and conditions: owners/BT/PENSION_SCOPE.md.
-/

def sched2026 : Schedule :=
  Schedule.ofList [(0, 0), (300000, 500), (500000, 1000), (750000, 1500), (1200000, 2000), (2000000, 2500), (3500000, 3000)]

-- provenance: property (well-formedness of the parameter record)
theorem sched2026_valid : TaxKernel.Schedule.wf sched2026 = true := by decide

/-- Schedule 1 para 1 as printed (fixed amounts). -/
def printed2026 (x : Int) : Int :=
  if x ≤ 300000 then 0
  else if x ≤ 500000 then divR .halfUp (500 * (x - 300000)) BP
  else if x ≤ 750000 then 10000 + divR .halfUp (1000 * (x - 500000)) BP
  else if x ≤ 1200000 then 35000 + divR .halfUp (1500 * (x - 750000)) BP
  else if x ≤ 2000000 then 102500 + divR .halfUp (2000 * (x - 1200000)) BP
  else if x ≤ 3500000 then 262500 + divR .halfUp (2500 * (x - 2000000)) BP
  else 637500 + divR .halfUp (3000 * (x - 3500000)) BP
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched2026_progressive : sched2026.progressive = true := by decide

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sched2026.tax roundR 500000 = 10000 ∧ sched2026.tax roundR 750000 = 35000 ∧ sched2026.tax roundR 1200000 = 102500 ∧
  sched2026.tax roundR 2000000 = 262500 ∧ sched2026.tax roundR 3500000 = 637500
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [0, 299999, 300001, 456789, 500001, 999999, 1500000, 2500000, 3500001, 9000000].all
  fun x => sched2026.tax roundR x = printed2026 x

/-- s. 44 employment deduction. -/
def empDeduction (w : Int) : Int := min (divR .down (1500 * pos w) BP) 150000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard empDeduction 600000 = 90000 ∧ empDeduction 1000000 = 150000 ∧ empDeduction 2000000 = 150000

/-- s. 160 credit for the k-th child (0-based). -/
def childCredit (k : Nat) : Int := if k == 0 then 1000 else if k == 1 then 1250 else if k == 2 then 5000 else 10000

def finalWHRate : Int := 1000
-- Schedule 3 para8 (2026): "fixed deposit up to Nu. 400,000 ... by an individual not being a business".
def interestExempt : Int := 400000

/-- National Bhutan, official bilingual Income Tax Act 2025, in force 1 January 2026.
https://www.drc.gov.bt/wp-content/uploads/2025/09/Income-Tax-Act-of-Bhutan-2025.pdf
SHA256 d264ef946ff736fdacf46b9779851c9f1993a5f31237145b6bbbb29a5be4baa8.
Schedule3 para5: "interest earned from Government bond"; para7: deposits made
"incrementally according to a predetermined Schedule" or "withdrawal of principal at will".
Aggregate fields: btInterestKind1/2 and btInterestBusiness1/2 (boolean).
Record fields: btInterestKind and btInterestBusiness. Generic interest is ordinary;
fixedDeposit, scheduledDeposit, withdrawableDeposit and governmentBond are explicit facts. -/
def interestKind2026 (raw : Lean.Json) (suffix : String) : String :=
  (raw.getObjValAs? String ("btInterestKind" ++ suffix)).toOption.getD "ordinary"

def fixedInterest2026 (raw : Lean.Json) (suffix : String) : Bool :=
  interestKind2026 raw suffix == "fixedDeposit" &&
  !((raw.getObjValAs? Bool ("btInterestBusiness" ++ suffix)).toOption.getD false)

def interestTaxable2026 (raw : Lean.Json) (suffix : String) (amount : Int) : Int :=
  let kind := interestKind2026 raw suffix
  if kind == "governmentBond" || kind == "scheduledDeposit" || kind == "withdrawableDeposit" then 0
  else if fixedInterest2026 raw suffix then pos (amount - interestExempt)
  else pos amount
def dividendExempt2026 : Int := 300000

/-- ITA 2025 ss.74(2),76, national Bhutan, income year 2026:
"an amount equal to 20 per cent of gross rental income for repairs and maintenance".
The real property must not be self-occupied; s.76 caps subletting deductions at rent paid.
Default household rentalIncome means gross real-property investment rent of an owner.
btRentalSelfOccupied1/2 and btRentalSublet1/2 assert exceptions; btRentalRentPaid1/2
supplies annual rent paid for subletting. Other s.74 expenses are separate, uncomputed.
Official https://www.drc.gov.bt/wp-content/uploads/2025/09/Income-Tax-Act-of-Bhutan-2025.pdf
Held world/B11-south-asia/bt/law/Income-Tax-Act-of-Bhutan-2025.pdf,
SHA256 d264ef946ff736fdacf46b9779851c9f1993a5f31237145b6bbbb29a5be4baa8. -/
def rentalTaxable2026 (raw : Lean.Json) (suffix : String) (gross : Int) : Int :=
  let rent := pos gross
  let occupied := (raw.getObjValAs? Bool ("btRentalSelfOccupied" ++ suffix)).toOption.getD false
  let sublet := (raw.getObjValAs? Bool ("btRentalSublet" ++ suffix)).toOption.getD false
  let deduction := if occupied then 0 else divR .down (2000 * rent) BP -- s.74(2): 20 per cent.
  let cap := if sublet then min rent (pos ((raw.getObjValAs? Int ("btRentalRentPaid" ++ suffix)).toOption.getD 0)) else rent -- s.76.
  rent - min deduction cap

/-- One person in 2026: rent and interest are the already-classified taxable bases; s.280(1) finality retained. -/
def person2026 (wages se rent interest div health donation education : Int) : Int × Int × Int :=
  let emp := pos (pos wages - empDeduction wages)
  let adj := emp + pos se + pos rent
  let don := min (pos donation) (divR .down (500 * adj) BP)
  let edu := min (pos education) 350000
  let ti := pos (adj - pos health - don - edu)
  let fw := divR .halfUp (finalWHRate * (pos interest + pos (div - dividendExempt2026))) BP
  (ti, sched2026.tax roundR ti, fw)

/-- Child credits assigned child by child (largest first) to the parent with the most tax left (Rules 148-150). -/
def assignCredits (taxes : List Int) (credits : List Int) : List Int :=
  credits.foldl (fun (left : List Int) cr =>
    let best := (left.zipIdx).foldl (fun b (t, i) => if t > (left.getD b 0) then i else b) 0
    left.zipIdx.map fun (t, i) => if i == best then pos (t - cr) else t) taxes

/-- Working Conditions Regulation 2022, ss. 222-225 (national, Bhutan):
"The employer and employee shall each contribute a minimum of 5% of an employee’s
monthly basic wage" (s. 225). Section 223: mandatory after probation; earlier by agreement.
Definition, p. 83: basic wage excludes "overtime, allowances and other benefits".
Held official 2022 copy: owners/BT/law/working_conditions2022_archive.pdf.gz,
SHA256 59e3a1a9d4643b133011b01cb5f0fbce279be60b465ca1b5d49a3a5975588645,
https://www.moice.gov.bt/wp-content/uploads/2022/06/Regulation-on-Working-Conditions-2022.pdf
Applied to 2025 and 2026: minimum 5%, not an annually indexed amount.
Scenario defaults: covered employee participating after probation, wages are annual basic wage.
btPFApplicable1/2 = 0 disables the default for persons outside this rule or not participating;
btPFBasic1/2 supplies annual basic wage; btPF1/2 supplies the actual annual contribution.
EmployeeSocial uses this default in both years; 2025 PIT uses qualifying contributions under Rule 35; 2026 PIT retains its separate employment deduction. -/
def employeePf (c : HouseholdLine) (i : Nat) : Int :=
  let suffix := if i = 0 then "1" else "2"
  match c.int? ("btPF" ++ suffix) with
  | some actual => actual
  | none =>
    if (c.int? ("btPFApplicable" ++ suffix)).getD 1 == 0 then 0 else
      let a := (c.adults[i]?).getD {}
      let basic := pos ((c.int? ("btPFBasic" ++ suffix)).getD a.wages)
      divR .halfUp (500 * basic) BP -- s. 225: "minimum of 5%"; whole-BTN output.

def employeePfNote : String :=
  "employee provident contribution: Working Conditions Regulation 2022 ss. 222-225 minimum 5% of basic wage; default assumes covered, participating employment and wages equal basic wage. Use btPFApplicable1/2=0 outside this scope or before participation, btPFBasic1/2 for annual basic wage excluding overtime/allowances/benefits, or btPF1/2 for actual annual contributions. Default applies in both 2025 and 2026"

def compute2026 (c : HouseholdLine) : Out :=
  let n := c.adults.length
  let share (x : Int) (i : Nat) : Int := if n = 1 then x else if i = 0 then half1 x else half2 x
  let edu := (c.int? "btEducation").getD 0
  let rs := (c.adults.zip (List.range n)).map fun (a, i) =>
    person2026 a.wages a.selfEmployment
      (rentalTaxable2026 c.raw (toString (i + 1)) (share c.rentalIncome i)) -- ITA 2025 ss.74(2),76.
      (interestTaxable2026 c.raw (toString (i + 1)) (share c.interest i)) (share c.dividends i)
      ((c.int? (if i = 0 then "btHealth1" else "btHealth2")).getD 0)
      (if i = 0 then c.charitable else 0) (if i = 0 then edu else 0)
  let kids := (c.children.filter (·.age < 18)).length
  let credits := if edu > 0 then [] else ((List.range kids).map childCredit).reverse
  let before := rs.map (·.2.1)
  let after := assignCredits before credits
  let pf (i : Nat) := employeePf c i -- Working Conditions Regulation 2022 s. 225.
  Out.make c "BT" "BTN" (sumInts after)
    (surtaxes := [("finalWithholdingInterestDividends", sumInts (rs.map (·.2.2)))])
    (employeeSocial := pf 0 + (if n = 2 then pf 1 else 0))
    (detail := [Out.d "taxableIncome" (sumInts (rs.map (·.1))), Out.d "taxBeforeCredits" (sumInts before),
                Out.d "childCredits" (sumInts before - sumInts after),
                Out.dStr "law" "Income Tax Act of Bhutan 2025 (income year 2026)"])
    (unsupported := [employeePfNote, "employee NPPF/PF contributions: no deduction in the 2025 Act or Rules found; btPF1/btPF2 reported as employeeSocial only",
      "health contribution (Schedule 6 para 9) deducted only when btHealth1/btHealth2 are given (its rate is not in the tax law)",
      "child credit assumes citizen parents and children below 18; education relief (btEducation) replaces the credits (s. 161, reading)",
      "2026 rentalIncome assumes gross real-property investment rent of an owner: s.74(2) 20% repairs/maintenance deduction, capped by s.76. btRentalSelfOccupied1/2=true excludes that deduction; btRentalSublet1/2=true caps it at positive annual btRentalRentPaid1/2 (missing means zero). Recognized-lender interest, property tax and licensed-insurer premiums under s.74 are not computed; other rental classifications require separate facts",
      "2026 interest: generic amounts are ordinary final-payment income (s.280(1)). btInterestKind1/2=fixedDeposit selects Schedule3 para8 only for nonbusiness receipts; btInterestBusiness1/2=true removes that exclusion. scheduledDeposit/withdrawableDeposit (para7) and governmentBond (para5) select their statutory exemptions. These classification fields assert the statutory facts; withholding cash/prepayment mechanics under ss.281-282 are not calculated",
      "presumptive taxation of small businesses (Schedule 2) not modelled"] ++
      (if c.adults.any (fun a => a.pension > 0) then
        ["pension amounts supplied: tax not computed; Schedule 3 para 13 covers sums in NPPF or Ministry-designated approved pension/provident fund accounts; deferred annuities have a separate exemption (para 10); other annuities require the interest/capital split (s. 112). The omitted pension component is not a finding of tax exemption"]
       else []))

/- A married couple, wages 1,000,000 and 0, two children: taxable 850,000; tax 35,000 + 15,000 = 50,000; credits
1,250 + 1,000 to the earner: 47,750. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (let r := person2026 1000000 0 0 0 0 0 0 0; r.1 = 850000 ∧ r.2.1 = 50000)
#guard assignCredits [50000, 0] [1250, 1000] = [47750, 0]

/-- The household aggregate convention used for each 2025 taxpayer. -/
def share2025 (c : HouseholdLine) (x : Int) (i : Nat) : Int :=
  if c.adults.length = 1 then x else if i = 0 then half1 x else half2 x

/-- Income year 2025: Part III Rule 35(1)(a)(i), Rules on the Income Tax Act,
Fifth Edition 2020: "The following deductions shall be allowed as deductions from
gross salary income"; "General Provident Fund (GPF) contributions made to a pension
plans maintained with a financial institution". For non-NPPF or overseas deputation
plans the "maximum deductible rate ... shall be limited to the rate of the scheme
maintained by the National Pension & Provident Fund".
Held official copy: world/B11-south-asia/bt/law/Rules-on-the-Income-Tax-Act-Fifth-Edition.pdf
https://www.drc.gov.bt/wp-content/uploads/2024/11/Rules-on-the-Income-Tax-Act-Fifth-Edition.pdf
SHA256 05364a7375ee27c0f289fe66bc317a6b20839911b29ec00879f38b11fc1e2644.
Default assumes a qualifying plan and contributions within the applicable NPPF cap.
btPFDeductible1/2=0 excludes nonqualifying amounts; btPFDeductionCap1/2 supplies the
annual deductible ceiling for plans subject to that limit. No NPPF cap rate is inferred.
The 2026 branch retains ITA 2025 s. 44 employment-expense relief; this 2025 rule does not apply. -/
def deductiblePf2025 (c : HouseholdLine) (i : Nat) : Int :=
  let suffix := if i = 0 then "1" else "2"
  if (c.int? ("btPFDeductible" ++ suffix)).getD 1 == 0 then 0 else
    let contribution := pos (employeePf c i)
    match c.int? ("btPFDeductionCap" ++ suffix) with
    | some cap => min contribution (pos cap)
    | none => contribution

/-- The existing individual calculation with an explicitly supplied annual dividend
total. Used both by aggregate PIT and the global record adjustment. -/
def personAt2025 (literal : Bool) (c : HouseholdLine) (i : Nat) (dividends : Int) : Int × Int × Int :=
  let a := (c.adults[i]?).getD {}
  person literal a.wages a.selfEmployment dividends (share2025 c c.rentalIncome i)
    (deductiblePf2025 c i) -- Part III Rule 35(1)(a)(i): qualifying GPF contributions.
    (if i = 0 then c.charitable else 0) (if i = 0 then (c.int? "btEducation").getD 0 else 0)

def computeWith2025 (literal : Bool) (c : HouseholdLine) : Out :=
  let n := c.adults.length
  let pf (i : Nat) := employeePf c i -- Working Conditions Regulation 2022 s. 225.
  let rs := c.adults.zipIdx.map fun (_, i) =>
    personAt2025 literal c i (share2025 c c.dividends i)
  Out.make c "BT" "BTN" (sumInts (rs.map (·.2.1)))
    (surtaxes := [("surcharge14A", sumInts (rs.map (·.2.2)))])
    (employeeSocial := pf 0 + (if n = 2 then pf 1 else 0))
    (detail := [Out.d "taxableIncome" (sumInts (rs.map (·.1))),
                Out.dStr "table" (if literal then "as printed (242,499)" else "band sums")])
    (unsupported := [employeePfNote, "2025 GPF deduction under Part III Rule 35(1)(a)(i): default assumes qualifying pension-plan contributions within the applicable NPPF cap; btPFDeductible1/2=0 excludes nonqualifying amounts and btPFDeductionCap1/2 supplies annual ceilings. Actual contributions remain btPF1/btPF2; GIS deductions are not inferred",
      "interest is not a PIT source after the 2016 repeal of s. 4.2 (d); TDS on interest not modelled",
      "pension income exempt (s. 5.3); capital gains not taxed under the 2001 Act"])

/-- Income year 2025: ITA 2001 (Fourth Edition); income year 2026: ITA 2025. -/
def computeWith (literal : Bool) (c : HouseholdLine) : Out :=
  if c.year == 2026 then compute2026 c else computeWith2025 literal c

def country : Country :=
  { code := "BT", name := "Bhutan (income years 2025 and 2026)", currency := "BTN", year := "2025, 2026", compute := computeWith false,
    computeWith := fun args c => computeWith (args.contains "--printed") c }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide

/- Surcharge cliff: PIT reaches Nu 1,000,000 at a net taxable income of 4,024,999 (band sums, rounded to the ngultrum); one ngultrum of tax
more brings 100,000 of surcharge. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sched.tax roundR 4024998 < 1000000 ∧ sched.tax roundR 4024999 ≥ 1000000
#guard (let t := sched.tax roundR 4024999; t + surcharge t) - (let t := sched.tax roundR 4024998; t + surcharge t) = 100001

end BtTax
