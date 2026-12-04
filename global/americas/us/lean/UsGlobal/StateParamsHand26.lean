import UsGlobal.StateParams26

/-! # Hand-written 2026 state income tax rules that were lost from the generated StateParams26.lean

StateParams26.lean is written by stateparams/gen.py and must not be hand-edited; uso9 (MS, kept 15:50Z), uso18 (ME, kept
16:16Z) and uso20 (VI, kept 16:23Z) had put their rules there, and the next regeneration removed them. Their code is
restored here unchanged (ME reads `pMEh`, the generated `pME` with the four settings that bundle changed; VI keeps its
own `pVI`, used only while gen.py has no VI). `charges` dispatches to them, else to `StateParams26.charges26`. -/

namespace UsGlobal.StateParamsHand26
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean
open UsGlobal.StateEngine26 UsGlobal.StateParams26


/-- Mississippi 2026 individual income tax extensions (Miss. Code Ann. §§ 27-7-5, 27-7-15(4)(v), 27-7-17(3)(a)(i),
27-7-18(3)-(8), 27-7-31 et seq., 27-7-77, 27-7-901; MS DOR Form 80-100-25 & Form 80-205):
- National Guard/Reserve pay exclusion up to $15,000 per taxpayer (§ 27-7-15(4)(v))
- Adjustments: 50% federal SE tax (§ 27-7-18(6)(c), 2026 OASDI cap $184,500), HSA, SE health insurance, IRA,
  moving expenses (§ 27-7-18(3)-(7)), MS ABLE ($19,000/$38,000 per SB 2311 / IRC § 2503(b)), FTHB (Line 62;
  statutory annual/lifetime caps under § 89-33-5 not modelled)
- Itemized deductions mirroring Federal Schedule A excluding state income tax and MS gaming losses (§ 27-7-17(3)(a)(i))
- 3% non-refundable tax on MS casino gambling winnings, excluded from regular MS income (§ 27-7-901)
- Resident credit for income taxes paid to another state (§ 27-7-77; Form 80-100-25 Line 18)
- Nonresident/part-year resident proration of deductions and exemptions by MS-source / total income (§ 27-7-31; Form 80-205) -/
def msCharges26 (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let h := g.household.raw
  let res := strField h "residency"
  let isPyNr := res == "part_year" || res == "nonresident"
  let msWages := pos (intField h "msWages") + pos (intField h "msSourceWages") + pos (intField h "msSourceIncome")
  let totWagesIn := pos (intField h "totalWages") + pos (intField h "totalIncome")
  let ngPay := pos (intField h "nationalGuardPay") + pos (intField h "reservePay")
  let topWages := pos (intField h "wages")
  let topSe := pos (intField h "selfEmploymentIncome")
  let adults := g.household.adults
  let married := g.household.married
  let filers := if married then adults.take 2 else adults.take 1
  let adSe := isum (filers.map (fun a => pos a.selfEmployment))
  let hsa := pos (intField h "hsaContribution") + pos (intField h "hsaContributions")
  let seHealth := pos (intField h "selfEmployedHealthInsurance") + pos (intField h "seHealthInsurance")
  let ira := pos (intField h "iraContribution") + pos (intField h "iraContributions")
  let moving := pos (intField h "movingExpenses") + pos (intField h "movingExpense")
  let able := pos (intField h "ableContribution") + pos (intField h "ableContributions")
  let fthb := pos (intField h "firstTimeHomeBuyerContribution") + pos (intField h "fthbContribution")
  let schedA := pos (intField h "mortgageInterest") + pos (intField h "charity") + pos (intField h "charitable")
    + pos (intField h "charitableContributions") + pos (intField h "propertyTaxPaid") + pos (intField h "propertyTaxes")
    + pos (intField h "medicalExpenses")
  let stateTaxExcl := pos (intField h "stateIncomeTaxDeducted") + pos (intField h "stateIncomeTax")
  let gamingLossExcl := pos (intField h "msGamingLosses") + pos (intField h "gamblingLosses")
  let casinoWin := pos (intField h "msCasinoGamblingWinnings") + pos (intField h "msGamingWinnings")
  let otherStTax := pos (intField h "otherStateTaxPaid")
  let hasMsExt := isPyNr || msWages > 0 || ngPay > 0 || topWages > 0 || topSe > 0
    || hsa > 0 || seHealth > 0 || ira > 0 || moving > 0 || able > 0 || fthb > 0
    || schedA > 0 || stateTaxExcl > 0 || gamingLossExcl > 0 || casinoWin > 0 || otherStTax > 0
  if !hasMsExt then engineCharges pMS g else
  match engineCompute pMS g with
  | none => []
  | some base =>
    let fItem := match fed26? g g.raw with | some f => pos f.itemized | none => 0
    let kids := g.household.children
    let filing := base.filing
    let adWages := isum (filers.map (fun a => pos a.wages))
    let addWages := if adWages == 0 then topWages else 0
    let addSe := if adSe == 0 then topSe else 0
    -- National Guard/Reserve pay: $15,000 exclusion per taxpayer (Miss. Code Ann. § 27-7-15(4)(v))
    let ngTaxable := pos (ngPay - 15000)
    -- 50% federal SE tax deduction (Miss. Code Ann. § 27-7-18(6)(c); 2026 OASDI cap $184,500)
    let halfSeOf := fun (w se : Int) =>
      if se ≤ 0 then 0 else
      let netSe := divR .halfUp (se * 9235) 10000
      let oasdiBase := min netSe (pos (184500 - pos w))
      divR .halfUp (oasdiBase * 1240 + netSe * 290) 20000
    let halfSe :=
      if adSe > 0 then isum (filers.map (fun a => halfSeOf a.wages a.selfEmployment))
      else halfSeOf (adWages + addWages) addSe
    let ableCap := if married then 38000 else 19000
    let ableDed := min ableCap able
    let adjTot := halfSe + hsa + seHealth + ira + moving + ableDed + fthb
    let stAgi := pos (base.stAgi + addWages + addSe + ngTaxable - adjTot)
    -- Standard vs MS itemized deductions (Miss. Code Ann. § 27-7-17(3)(a)(i))
    let stdAmt := if filing == "mfj" then pMS.stdMfj else if filing == "hoh" then pMS.stdHoh else pMS.stdSingle
    let msItem :=
      if (h.getObjVal? "itemizedDeductions").toOption.isSome then
        pos (pos (intField h "itemizedDeductions") - stateTaxExcl - gamingLossExcl)
      else max (pos (fItem - stateTaxExcl - gamingLossExcl)) schedA
    let ded := max stdAmt msItem
    let exDed := base.exemptions
    -- Nonresident / part-year proration (Miss. Code Ann. § 27-7-31 et seq.; Form 80-205 Lines 13a-18)
    let (taxAgi, taxable, isProrated) :=
      if isPyNr || (msWages > 0 && totWagesIn > msWages) then
        let msInc := if msWages > 0 then msWages else stAgi
        let totInc := max msInc (max totWagesIn stAgi)
        if totInc ≤ 0 then (0, 0, true) else
        let pAdj := if msWages > 0 && totWagesIn > 0 then divR .halfUp (adjTot * msInc) totInc else 0
        let msAgi := pos (msInc - pAdj)
        let pDed := divR .halfUp (ded * msInc) totInc
        let pEx := divR .halfUp (exDed * msInc) totInc
        (msAgi, pos (msAgi - pDed - pEx), true)
      else (stAgi, pos (stAgi - ded - exDed), false)
    -- Regular tax: 0% on first $10,000, 4% on excess (Miss. Code Ann. § 27-7-5, 2026)
    let gross :=
      if married && !isProrated && addWages == 0 && addSe == 0 && ngTaxable == 0 && adjTot == 0 && msItem ≤ stdAmt then
        base.gross
      else divR .halfUp (taxBp pMS filing taxable) BP
    -- Resident credit for income tax paid to another state (Miss. Code Ann. § 27-7-77; Form 80-100-25 Line 18)
    let otherStInc := pos (intField h "otherStateIncome")
    let otherCap := if otherStInc > 0 then divR .halfUp (taxBp pMS filing otherStInc) BP else gross
    let credit := if isPyNr || isProrated then 0 else min gross (min otherCap otherStTax)
    let pitName := if isProrated then "Mississippi income tax (part-year/nonresident)" else "Mississippi income tax"
    let pitCharge := charge .pit pitName taxAgi (fun _ => taxable) (fun _ => gross)
      (credit := credit) (refundable := false) (level := .state)
      (statute := s!"Mississippi income tax, tax year 2026 (Miss. Code Ann. §§ 27-7-5, 27-7-15, 27-7-17, 27-7-18, 27-7-21, 27-7-31, 27-7-77); filing {filing}, MS AGI {taxAgi}, ded {ded}, ex {exDed}, taxable {taxable}, credit {credit}")
    -- 3% non-refundable tax on MS casino gambling winnings (Miss. Code Ann. § 27-7-901)
    let casinoCharges :=
      if casinoWin ≤ 0 then [] else
      let cTax := divR .halfUp (casinoWin * 300) BP
      [charge .pit "Mississippi casino gambling winnings tax" casinoWin (fun _ => casinoWin) (fun _ => cTax)
        (level := .state)
        (statute := "Miss. Code Ann. § 27-7-901 (2026): 3% non-refundable tax on Mississippi casino gambling winnings, excluded from regular Mississippi gross income")]
    pitCharge :: casinoCharges


/-- The generated `pME` with the settings uso18 (kept 16:16Z) gave it: 36 M.R.S. § 5125 itemized deductions (less
state income tax), nonresident ratio, part-year, credit for tax paid to other states. -/
def pMEh : StateParams :=
  { pME with
    itemizedAllowed := true
    itemizedLessStateTax := true
    nonres := "ratio_before_credits"
    partYear := true
    otherCredit := "ratio_tax_left"
    otherCreditInputs := true }

/-- Maine 2026 state charges (`meCharges26`): delegates resident individual income tax to `engineCharges pMEh g`
(36 M.R.S. §§ 5111, 5124-C, 5125, 5126-A, 5403) and adds optional 2026 Maine charges only when explicitly triggered:
- Nonresident ratio tax when `usState == "ME"` and `nonresident: true` with `meSourceIncome`/`meSourceWages`
  (36 M.R.S. § 5111(4); cross-state nonresidents are also handled by `engineNonresCharges` via `pMEh.nonres`)
- Fiduciary income tax on estates and trusts (36 M.R.S. §§ 5160-5162, 5111(1-F), (7); Form 1041ME)
- Real estate withholding on nonresident sellers of Maine real property (36 M.R.S. § 5250-A(2), (3)(C); Form REW-1)
- Employer wage withholding (36 M.R.S. § 5250; 2026 MRS Withholding Tables Rev. Aug. 2026) and 5% non-wage/backup
  withholding (36 M.R.S. § 5255-B; Form 941ME)
- Elective Pass-Through Entity Tax (36 M.R.S. ch. 815 subch. 3, P.L. 2025 c. 650 Pt. N; Form PTET-ME) and
  pass-through entity nonresident member withholding (36 M.R.S. § 5250-B(2)-(3); Form 941P-ME). -/
def meCharges26 (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let h := g.household.raw
  let married := g.household.married
  let filers := g.household.adults.take (if married then 2 else 1)
  -- 1. Individual income tax (resident, or § 5111(4) nonresident ratio when `usState == "ME"`, `nonresident: true`,
  --    and `meSourceIncome`/`meSourceWages` are provided)
  let isMeNr := boolField h "nonresident" false
  let hasMeSrc := (h.getObjVal? "meSourceIncome").toOption.isSome || (h.getObjVal? "meSourceWages").toOption.isSome
  let pitCharges :=
    if isMeNr && hasMeSrc then
      match engineCompute pMEh g with
      | none => []
      | some r =>
        if r.stAgi ≤ 0 then [] else
        let src := min (pos (intField h "meSourceIncome") + pos (intField h "meSourceWages")) r.stAgi
        let nrTax := divR .halfUp (pos r.gross * src) r.stAgi
        [charge .pit "Maine income tax (nonresident)" src (fun _ => r.taxable) (fun _ => nrTax) (level := .state)
          (statute := s!"36 M.R.S. § 5111(4) (2026): Maine nonresident individual income tax = resident-computed tax {r.gross} × (Maine AGI {src} / modified federal AGI {r.stAgi})")]
    else engineCharges pMEh g
  -- 2. Fiduciary income tax on estates and trusts (36 M.R.S. §§ 5160-5162, 5111(1-F), (7); Form 1041ME)
  --    Taxed at § 5111 single individual rates including the 2026 2% surcharge above $1,000,000.
  let fidObj := h.getObjValD "meFiduciary"
  let fidInc := max (pos (intField h "fiduciaryTaxableIncome")) (pos (intField fidObj "taxableIncome"))
  let fidCharges :=
    if fidInc ≤ 0 then [] else
    let fidTax := divR .halfUp (taxBp pMEh "single" fidInc) BP
    [charge .pit "Maine fiduciary income tax" fidInc (fun _ => fidInc) (fun _ => fidTax) (level := .state)
      (statute := s!"36 M.R.S. §§ 5160-5162, 5111(1-F), (7) (2026, Form 1041ME): estates and trusts taxed at single rates (5.8% <$27,400; 6.75% <$64,850; 7.15% <$1,000,000; 9.15% >=$1,000,000) on Maine taxable income {fidInc}")]
  -- 3. Real Estate Withholding on nonresident sellers (36 M.R.S. § 5250-A(2), (3)(C); Form REW-1)
  --    2.5% of total consideration; exempt when consideration is less than $100,000.
  let rewObj := h.getObjValD "meRew"
  let rewExplicit := pos (intField rewObj "salePrice")
  let rewPrice := if rewExplicit > 0 then rewExplicit
    else if isMeNr then pos (intField h "realEstateSalePrice") else 0
  let rewCharges :=
    if rewPrice ≤ 0 then [] else
    let rewDue := if rewPrice < 100000 then 0 else divR .halfUp (rewPrice * 250) BP
    [charge .pit "Maine real estate withholding" rewPrice (fun _ => rewPrice) (fun _ => rewDue) (level := .state)
      (statute := s!"36 M.R.S. § 5250-A(2), (3)(C) (2026, Form REW-1): 2.5% buyer withholding of total sale consideration on nonresident transfer of Maine real property; exempt if consideration < $100,000")]
  -- 4. Employer Wage Withholding (36 M.R.S. § 5250; 2026 MRS Withholding Tables Rev. Aug. 2026, Form 941ME)
  --    Personal exemption allowance $5,300; withholding std ded Single $12,850 (phases out $102,250-$177,250) /
  --    Married $28,550 (phases out $204,550-$354,550); brackets per § 5111(1-F),(3-F),(7).
  let empObj := h.getObjValD "meEmployerWithholding"
  let hasEmpWh := boolField h "employerWithholding" false || (h.getObjVal? "meEmployerWithholding").toOption.isSome
  let adWages := isum (filers.map (fun a => pos a.wages))
  let empWages := if pos (intField empObj "wages") > 0 then pos (intField empObj "wages")
    else if adWages > 0 then adWages else pos (intField h "wages")
  let empAllow := max (pos (intField h "withholdingAllowances")) (pos (intField empObj "allowances"))
  let empWhCharges :=
    if !hasEmpWh || empWages ≤ 0 then [] else
    let whStd :=
      if married then
        if empWages ≤ 204550 then 28550
        else if empWages ≥ 354550 then 0
        else divR .halfUp (28550 * (354550 - empWages)) 150000
      else
        if empWages ≤ 102250 then 12850
        else if empWages ≥ 177250 then 0
        else divR .halfUp (12850 * (177250 - empWages)) 75000
    let whBase := pos (empWages - whStd - empAllow * 5300)
    let whTax := divR .halfUp (taxBp pMEh (if married then "mfj" else "single") whBase) BP
    [charge .pit "Maine employer wage withholding" empWages (fun _ => whBase) (fun _ => whTax) (level := .state)
      (statute := s!"36 M.R.S. § 5250 & 2026 MRS Withholding Tables (Rev. Aug. 2026, Form 941ME): annualized wages {empWages}, std ded {whStd}, {empAllow} allowances × $5,300, taxable {whBase}")]
  -- 5. Non-wage & backup withholding at 5% flat rate (36 M.R.S. § 5255-B; Form 941ME)
  let nonWagePay := pos (intField h "nonWagePayment") + pos (intField h "backupWithholdingAmount")
  let nonWageCharges :=
    if nonWagePay ≤ 0 then [] else
    let nwTax := divR .halfUp (nonWagePay * 500) BP
    [charge .pit "Maine non-wage and backup withholding" nonWagePay (fun _ => nonWagePay) (fun _ => nwTax) (level := .state)
      (statute := s!"36 M.R.S. § 5255-B (2026, Form 941ME): 5% flat withholding on IRC-withheld non-wage payments ({nonWagePay})")]
  -- 6. Elective Pass-Through Entity Tax (PTET-ME: 36 M.R.S. ch. 815 subch. 3, P.L. 2025 c. 650 Pt. N, eff. 2026)
  --    Taxed at highest marginal § 5111 individual rate excluding the § 5111(7) 2% surcharge = 7.15%.
  let ptetObj := h.getObjValD "mePtet"
  let ptetInc := if pos (intField ptetObj "income") > 0 then pos (intField ptetObj "income")
    else if boolField h "ptetElection" false then pos (intField h "passThroughIncome") else 0
  let ptetCharges :=
    if ptetInc ≤ 0 then [] else
    let ptetTax := divR .halfUp (ptetInc * 715) BP
    [charge .pit "Maine elective pass-through entity tax" ptetInc (fun _ => ptetInc) (fun _ => ptetTax) (level := .state)
      (statute := s!"36 M.R.S. ch. 815 subch. 3 (P.L. 2025, c. 650, Pt. N; eff. 2026, Form PTET-ME): 7.15% (highest § 5111 rate excl. § 5111(7) surcharge) on qualified members' distributive share ({ptetInc})")]
  -- 7. Pass-Through Entity nonresident member withholding (36 M.R.S. § 5250-B(2)-(3); Form 941P-ME)
  --    7.15% on nonresident member's Maine-source income; exempt if annual share < $1,000.
  let pteWhObj := h.getObjValD "mePteWithholding"
  let pteNrShare := max (pos (intField h "nonresidentPteShare")) (pos (intField pteWhObj "nonresidentShare"))
  let pteWhCharges :=
    if pteNrShare ≤ 0 then [] else
    let pteWhTax := if pteNrShare < 1000 then 0 else divR .halfUp (pteNrShare * 715) BP
    [charge .pit "Maine pass-through entity nonresident withholding" pteNrShare (fun _ => pteNrShare) (fun _ => pteWhTax) (level := .state)
      (statute := s!"36 M.R.S. § 5250-B(2)-(3) (2026, Form 941P-ME): 7.15% withholding on nonresident member's Maine-source share ({pteNrShare}); exempt if annual share < $1,000")]
  pitCharges ++ fidCharges ++ rewCharges ++ empWhCharges ++ nonWageCharges ++ ptetCharges ++ pteWhCharges

-- Unit checks for Maine 2026 additions (36 M.R.S. §§ 5111, 5125, 5160, 5250, 5250-A, 5250-B, 5255-B, PTET-ME)
#guard divR .halfUp (taxBp pMEh "single" 50000) BP == 3115
#guard divR .halfUp (taxBp pMEh "single" 34700) BP == 2082
#guard divR .halfUp (taxBp pMEh "single" 57600) BP == 3628
#guard divR .halfUp (taxBp pMEh "single" 47150) BP == 2922
#guard divR .halfUp (taxBp pMEh "single" 28550) BP == 1667
#guard divR .halfUp (400000 * 250) BP == 10000
#guard divR .halfUp (200000 * 715) BP == 14300
#guard divR .halfUp (40000 * 715) BP == 2860
#guard divR .halfUp (10000 * 500) BP == 500


def pVI : StateParams :=
  { state := "VI",
    stateName := "U.S. Virgin Islands",
    start := "fed_agi",
    addMuni := false,
    brSingle := [(12400, 1000), (50400, 1200), (105700, 2200), (201775, 2400), (256225, 3200), (640600, 3500), (1000000000000, 3700)],
    brMfj := [(24800, 1000), (100800, 1200), (211400, 2200), (403550, 2400), (512450, 3200), (768700, 3500), (1000000000000, 3700)],
    brHoh := [(17700, 1000), (67450, 1200), (105700, 2200), (201750, 2400), (256200, 3200), (640600, 3500), (1000000000000, 3700)],
    brMfs := [(12400, 1000), (50400, 1200), (105700, 2200), (201775, 2400), (256225, 3200), (384350, 3500), (1000000000000, 3700)],
    stdRule := "amounts",
    stdSingle := 16100,
    stdMfj := 32200,
    stdHoh := 24150,
    stdMfs := 16100,
    itemizedAllowed := true,
    itemizedFederal := true,
    itemizedLessStateTax := false,
    exTaxpayer := 0,
    exSpouse := 0,
    exDependent := 0,
    exAge65 := 0,
    exBlind := 0,
    exTaxpayerHoh := 0,
    exCredit := false,
    ssRule := "fed",
    penHas := false,
    penCapped := false,
    penMax := 0,
    cgPct := 0,
    divPct := 0,
    usOblig := false,
    credits := [],
    addTables := [],
    pctTaxTable := [],
    marriage := "joint",
    cites := "48 U.S.C. § 1397; 26 U.S.C. §§ 1, 32, 63, 164(f), 901, 904, 932, 937; Rev. Proc. 2025-32 §§ 4.01, 4.06, 4.14; IRS Pub. 570",
    notModelled := ["Preferential capital gains/qualified dividends rates (IRC § 1(h)), AMT (IRC § 55), Child Tax Credit (IRC § 24), and local USVI economic development credits (29 V.I.C. § 713b)."] }


def viCharges26 (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let h := g.household.raw
  let adults := g.household.adults
  let married := g.household.married || boolField h "married"
  let filers := if married then adults.take 2 else adults.take 1
  let kids := g.household.children
  let fsRaw := strField h "filingStatus"
  let filing :=
    if fsRaw == "mfj" || fsRaw == "married_joint" || fsRaw == "married_filing_jointly" then "mfj"
    else if fsRaw == "mfs" || fsRaw == "married_separate" || fsRaw == "married_filing_separately" then "mfs"
    else if fsRaw == "hoh" || fsRaw == "head_of_household" then "hoh"
    else if fsRaw == "single" then "single"
    else if married then "mfj"
    else if adults.length == 1 && kids.any (fun c => c.age < 19) then "hoh"
    else "single"
  -- Bona fide residence & presence test (26 U.S.C. § 937(a); IRS Pub. 570)
  let resStr := strField h "residency"
  let hasBfr := (h.getObjVal? "bonaFideResident").toOption.isSome
  let bfrFlag := boolField h "bonaFideResident"
  let hasDays := (h.getObjVal? "daysInVI").toOption.isSome
  let daysInVI := intField h "daysInVI"
  let taxHomeOut := boolField h "taxHomeOutsideVI"
  let closerOut := boolField h "closerConnectionOutsideVI"
  let isBonaFide :=
    if resStr == "nonresident" then false
    else if hasBfr then bfrFlag && !taxHomeOut && !closerOut
    else if hasDays then daysInVI >= 183 && !taxHomeOut && !closerOut
    else !taxHomeOut && !closerOut
  -- Half-SE tax deduction (IRC § 164(f), §§ 1401-1402; 2026 OASDI cap $184,500)
  let halfSeOf := fun (w se : Int) =>
    if se ≤ 0 then 0 else
    let netSe := divR .halfUp (se * 9235) 10000
    let oasdiBase := min netSe (pos (184500 - pos w))
    divR .halfUp (oasdiBase * 1240 + netSe * 290) 20000
  let adWages := isum (filers.map (fun a => pos a.wages))
  let adSe := isum (filers.map (fun a => pos a.selfEmployment))
  let topWages := pos (intField h "wages")
  let topSe := pos (intField h "selfEmploymentIncome") + pos (intField h "selfEmployment")
  let addWages := if adWages == 0 then topWages else 0
  let addSe := if adSe == 0 then topSe else 0
  let halfSeAdd := halfSeOf (adWages + addWages) addSe
  let halfSeAd := isum (filers.map (fun a => halfSeOf a.wages a.selfEmployment))
  let fedOpt := fed26? g g.raw
  let fedAgi :=
    match fedOpt with
    | some f => f.agi
    | none =>
      adWages + adSe - halfSeAd
      + pos (intField h "interest") + pos (intField h "dividends")
      + pos (intField h "capitalGains") + pos (intField h "rentalIncome")
      + pos (intField h "pensions")
  let worldAgi := pos (fedAgi + addWages + addSe - halfSeAdd)
  -- Standard vs itemized deductions (IRC § 63(c)(2), § 63(f); Rev. Proc. 2025-32 § 4.14)
  let addPer := if filing == "mfj" || filing == "mfs" then 1650 else 2050
  let seniorCount :=
    (filers.filter (fun a => a.age >= 65)).length
    + (if filers.isEmpty && intField h "age" >= 65 then 1 else 0)
  let blindCount := if boolField h "blind" then 1 else 0
  let stdBase :=
    if filing == "mfj" then pVI.stdMfj
    else if filing == "hoh" then pVI.stdHoh
    else if filing == "mfs" then pVI.stdMfs
    else pVI.stdSingle
  let stdAmt := stdBase + Int.ofNat (seniorCount + blindCount) * addPer
  let fedItem := match fedOpt with | some f => pos f.itemized | none => 0
  let itemAmt :=
    if (h.getObjVal? "itemizedDeductions").toOption.isSome then pos (intField h "itemizedDeductions")
    else fedItem
  let hasStdFlag := (h.getObjVal? "standardDeduction").toOption.isSome
  let useStdFlag := boolField h "standardDeduction"
  let ded :=
    if hasStdFlag then (if useStdFlag then stdAmt else itemAmt)
    else max stdAmt itemAmt
  let worldTaxable := pos (worldAgi - ded)
  let worldGross := divR .halfUp (taxBp pVI filing worldTaxable) BP
  -- Territory source allocation for non-bona-fide residents (26 U.S.C. § 932(a)-(b); Form 8689)
  let usviExplicit := pos (intField h "usviAgi") + pos (intField h "usviWages") + pos (intField h "usviSourceIncome")
  let hasUsviSrcFlag := (h.getObjVal? "usviSource").toOption.isSome
  let usviSrcFlag := boolField h "usviSource"
  let usviAgi :=
    if isBonaFide then worldAgi
    else if usviExplicit > 0 then min usviExplicit worldAgi
    else if hasUsviSrcFlag then (if usviSrcFlag then worldAgi else 0)
    else 0
  let gross :=
    if isBonaFide then worldGross
    else if worldAgi ≤ 0 || usviAgi ≤ 0 then 0
    else divR .halfUp (worldGross * usviAgi) worldAgi
  let taxBase := if isBonaFide then worldAgi else usviAgi
  let taxTaxable :=
    if isBonaFide then worldTaxable
    else if worldAgi ≤ 0 || usviAgi ≤ 0 then 0
    else divR .halfUp (worldTaxable * usviAgi) worldAgi
  -- Earned Income Tax Credit (IRC § 32; Rev. Proc. 2025-32 § 4.06; refundable for bona fide residents)
  let kidsCount := max kids.length (pos (intField h "dependents")).toNat
  let earned := pos (adWages + addWages + adSe + addSe - halfSeAd - halfSeAdd)
  let ra := routedAdd g
  let invInc :=
    pos (intField h "interest") + pos (intField h "dividends")
    + pos (intField h "capitalGains") + pos (intField h "rentalIncome")
    + ra.interest + ra.dividends + ra.capitalGains + ra.rentalIncome
  let ageOk :=
    if filers.isEmpty then
      if (h.getObjVal? "age").toOption.isSome then
        let a := intField h "age"; a >= 25 && a <= 64
      else true
    else filers.any (fun a => a.age >= 25 && a.age <= 64)
  let eitc :=
    if !isBonaFide || filing == "mfs" || invInc > 12200 || earned ≤ 0 || (kidsCount == 0 && !ageOk) then 0
    else
      let (cp, pp, maxCred, thr) :=
        if kidsCount == 0 then (765, 765, 664, if filing == "mfj" then 18140 else 10860)
        else if kidsCount == 1 then (3400, 1598, 4427, if filing == "mfj" then 31160 else 23890)
        else if kidsCount == 2 then (4000, 2106, 7316, if filing == "mfj" then 31160 else 23890)
        else (4500, 2106, 8231, if filing == "mfj" then 31160 else 23890)
      let phaseIn := min maxCred (divR .halfUp (earned * cp) BP)
      let phaseOut := divR .halfUp (pos (max earned worldAgi - thr) * pp) BP
      pos (phaseIn - phaseOut)
  -- Foreign Tax Credit (IRC §§ 901, 904; nonrefundable, bona fide residents only)
  let foreignTaxPaid := pos (intField h "foreignTaxPaid")
  let foreignSrcInc := pos (intField h "foreignSourceIncome")
  let ftcCap :=
    if !isBonaFide || gross ≤ 0 || worldAgi ≤ 0 then 0
    else if foreignSrcInc > 0 then divR .halfUp (gross * min foreignSrcInc worldAgi) worldAgi
    else gross
  let ftc := min gross (min ftcCap foreignTaxPaid)
  let totalCredit := ftc + eitc
  let taxName :=
    if isBonaFide then "U.S. Virgin Islands mirror income tax"
    else "U.S. Virgin Islands mirror income tax (nonresident allocation, Form 8689)"
  [charge .pit taxName taxBase (fun _ => taxTaxable) (fun _ => gross)
    (credit := totalCredit) (refundable := (eitc > 0)) (level := .state)
    (statute := s!"U.S. Virgin Islands mirror income tax, tax year 2026 (48 U.S.C. § 1397; 26 U.S.C. §§ 1, 32, 63, 164(f), 901, 904, 932, 937; Rev. Proc. 2025-32); filing {filing}, bonaFide {isBonaFide}, AGI {taxBase}, ded {ded}, taxable {taxTaxable}, gross {gross}, FTC {ftc}, EITC {eitc}")]


/-- MS, ME and VI to the restored rules; every other state as generated. -/
def charges (st : String) (g : CanonGlobal) : List Charge :=
  if st == "MS" then msCharges26 g
  else if st == "ME" then meCharges26 g
  else if st == "VI" && (lookup26 "VI").isNone then viCharges26 g
  else charges26 st g

end UsGlobal.StateParamsHand26
