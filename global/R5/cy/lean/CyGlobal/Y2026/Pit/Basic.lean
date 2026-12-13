import TaxKernel
import CyGlobal.Y2026.Pit.Params
import TaxKernel.Keys

-- Copied from the vendored 1.x `CYTax/Basic.lean` by y2026/tools/pit_copy.py (namespace CYTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# Cyprus 2025: income tax (ITL 118(I)/2002), Special Contribution for Defence (SDC 117(I)/2002), GESY (89(I)/2001),
# social insurance (SIL 59(I)/2010), child benefit and single-parent benefit (CBL 167(I)/2002)

Money in euro cents throughout (the Tax Department computes to the cent); the exe writes euros with two decimals.
Individual taxation: each adult is a separate taxpayer (ITL art. 5: "φόρος … επί του φορολογητέου εισοδήματος
οποιουδήποτε προσώπου"; there is no joint return). Household investment income, donations and pension
contributions are split equally between two adults (contract; `half1`/`half2` on cents).

Order of computation for one person (ITL):
1. income = wages − art. 8(21Α)/(23Α) exemption + self-employment + pension + 80 % of gross rent (art. 9(2));
   interest (art. 8(19)), dividends (art. 8(20)) and gains on securities (art. 8(22)) are exempt from income tax;
2. − donations (art. 9(1)(στ)) = taxable income before art. 14;
3. − art. 14 deductions (social insurance, GESY, provident/pension fund), at most one fifth of step 2 (art. 14
   proviso (ii));
4. Second Schedule para 1(β) scale, rounded half up to the cent.
SDC and GESY on investment income are separate levies (reported under `surtaxes`).
-/

namespace CYTax26
open TaxKernel Lean

/-- `x × r / 10000` rounded half up to the cent (x in cents, r in basis points). -/
def mulBp (x r : Int) : Int := divR .halfUp (x * r) 10000

/-- A money field of a JSON object in cents (exact for amounts given to the cent; half up beyond). -/
def centsOf (j : Json) (k : String) : Int :=
  match j.getObjVal? k with
  | .ok (.num n) =>
    let d : Int := (10 : Int) ^ n.exponent
    (2 * n.mantissa * 100 + d) / (2 * d)
  | _ => 0

def strOf (j : Json) (k : String) : String :=
  match j.getObjVal? k with
  | .ok (.str s) => s
  | _ => ""

def boolOf (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok (.bool b) => b
  | _ => false

/-- One taxpayer's inputs (cents). `ex` = "21A" | "23A" | "" (ITL art. 8 first-employment exemptions; a status the
input states, not an election). -/
structure Person where
  age : Nat := 40
  w : Int := 0
  s : Int := 0
  p : Int := 0
  i : Int := 0
  d : Int := 0
  /-- 2026-12-03: SDC Law 117(I)/2002 art. 3(1)(α) proviso (ii) (Law 245(I)/2025): household dividends from
  profits of tax years up to and including 2025 paid by a Cyprus-resident company within 6 years of 2026-01-01 (cents). -/
  dPre26 : Int := 0
  r : Int := 0
  g : Int := 0
  c : Int := 0
  pc : Int := 0
  ex : String := ""
  /-- 2026-11-30: ITL art. 14Β(1)(α) child deduction for this person (cents), 2026. -/
  kd : Int := 0
  /-- 2026-11-30: ITL art. 14Β(1)(β) home-loan interest or rent and (γ) green capital spending (cents), 2026. -/
  hb : Int := 0
  deriving Repr, Inhabited

/-- Options: the printed statutory SI rates instead of the applied ones; non-domiciled (SDC Law art. 2: "κάτοικος της
Δημοκρατίας" for SDC means resident AND domiciled). -/
structure Opts where
  statuteSI : Bool := false
  nonDom : Bool := false
  year : Nat := 2025
  deriving Repr, Inhabited

/-- ITL art. 8(21Α) and 8(23Α). -/
def exemption (ex : String) (w : Int) : Int :=
  if ex == "21A" then min (mulBp w ex21ARate) ex21ACap
  else if ex == "23A" then (if w > ex23AThreshold then mulBp w ex23ARate else 0)
  else 0

/-- SIL art. 5(1): employee contribution on insurable earnings up to the ceiling. -/
def siEmployee (o : Opts) (w : Int) : Int :=
  mulBp (min (pos w) (siEmployeeCeilingFor o.year)) (siEmployeeRateFor o.year o.statuteSI)

/-- SIL art. 12 and K.D.P. 289/2010 regs. 16, 17(3), 24(2): annual proxy for assessed actual profit and
the net ceiling after insured wages. Occupational minimums, actual-earnings assessment and refund timing are not modelled. -/
def siSelf (o : Opts) (w s : Int) : Int :=
  mulBp (min (pos s) (pos (siSelfCeilingFor o.year - pos w))) (siSelfRateFor o.year o.statuteSI)

/-- GESY art. 19(4): the €180.000 cap, filled in the order emoluments (employment, self-employment), pensions,
income. Returns the four bases. -/
def gesyBases (w s p inc : Int) : Int × Int × Int × Int :=
  let bw := min (pos w) gesyCap
  let bs := min (pos s) (pos (gesyCap - bw))
  let bp := min (pos p) (pos (gesyCap - bw - bs))
  let bi := min (pos inc) (pos (gesyCap - bw - bs - bp))
  (bw, bs, bp, bi)

/-- GESY contributions of one person: (on earnings and pension, on income). Income = gross interest + dividends +
gross rent (EUROMOD CR §2.7.5.2 "Gross incomes"; gains on securities not counted). -/
def gesy (w s p i d r : Int) : Int × Int :=
  let (bw, bs, bp, bi) := gesyBases w s p (i + d + r)
  (mulBp bw gesyEmployee + mulBp bs gesySelf + mulBp bp gesyPension, mulBp bi gesyIncome)

/-- SDC Law 117(I)/2002 art. 3(1)(α) as replaced by Law 245(I)/2025 (from 2026-01-01), rate in bp:
"Κάθε άτομο που είναι κάτοικος στη Δημοκρατία, σε ποσοστό πέντε τοις εκατό (5%)". -/
def sdcDividend26 : Int := 500

/-- SDC on one person's investment income: (dividends, interest, rent). -/
def sdc (o : Opts) (x : Person) : Int × Int × Int :=
  if o.nonDom then (0, 0, 0) else
  let total := x.w + x.s + x.p + x.i + x.d + x.r
  let ir := if total ≤ sdcInterestLowLimit then sdcInterestLow else sdcInterest
  -- The current SDC Law charges dividends (art. 3) and interest (art. 3Β);
  -- the 2025 rent charge in art. 3(2)(δ) is absent in the 2026 consolidation.
  -- Y2026: SDC Law 117(I)/2002 art. 3(1)(α) as replaced by Law 245(I)/2025 (effective 2026-01-01):
  -- general rate 5 % ("σε ποσοστό πέντε τοις εκατό (5%)"); proviso (ii): dividends from a CY-resident
  -- company within 6 years of 2026-01-01 out of profits of tax years up to and including 2025 bear 17 %
  -- ("σε ποσοστό δεκαεπτά τοις εκατό (17%)").
  let sdcD :=
    if o.year == 2026 then
      let pre := min (pos x.d) (pos x.dPre26)
      mulBp (pos x.d - pre) sdcDividend26 + mulBp pre sdcDividend
    else
      mulBp (pos x.d) sdcDividend
  (sdcD, mulBp (pos x.i) ir,
    if o.year == 2026 then 0 else divR .halfUp (pos x.r * sdcRentBase * sdcRent) 100000000)

/-- Income tax on taxable income `ti` (cents), Second Schedule 1(β). -/
def scaleTax (ti : Int) : Int := divR .halfUp (scale2025.ticks ti) 10000

structure PersonOut where
  exempt : Int
  si : Int
  gesyEarn : Int
  gesyInc : Int
  ti0 : Int
  art14Claim : Int
  art14Cap : Int
  art14 : Int
  taxable : Int
  tax : Int
  sdcD : Int
  sdcI : Int
  sdcR : Int
  deriving Repr, Inhabited

def person (o : Opts) (x : Person) : PersonOut :=
  let ex := exemption x.ex x.w
  -- SIL 59(I)/2010 arts. 2 and 16: "καμιά εισφορά δεν καταβάλλεται ...
  -- μεταγενέστερη ... τη συντάξιμη ηλικία"; ordinarily "εξήντα πέντε (65) ετών".
  -- The extension for unmet pension conditions (up to age 68) cannot be decided
  -- from an annual age alone, and is reported in `unsupported` below.
  -- Applied to the 2025 source and its generated 2026 copy.
  let si := if x.age >= 65 then 0 else siEmployee o x.w + siSelf o x.w x.s
  let (ge, gi) := gesy x.w x.s x.p x.i x.d x.r
  let rentNet := x.r - mulBp x.r rentDeduction
  let inc := (x.w - ex) + x.s + x.p + rentNet
  let ti0 := pos (inc - pos x.c)
  let claim := si + ge + gi + pos x.pc
  let cap := ti0 * art14CapNum / art14CapDen
  let a14 := min claim cap
  let ti := pos (ti0 - a14 - (if o.year == 2026 then x.kd + x.hb else 0))
  let (sd, sint, sr) := sdc o x
  { exempt := ex, si, gesyEarn := ge, gesyInc := gi, ti0, art14Claim := claim, art14Cap := cap, art14 := a14,
    -- Y2026: Second Schedule para 1 (γ) (Law 244(I)/2025 art. 24) from tax year 2026
    taxable := ti, tax := (if o.year == 2026 then divR .halfUp (scale2026.ticks ti) 10000 else scaleTax ti), sdcD := sd, sdcI := sint, sdcR := sr }

/-- Child benefit per year (cents) for `n` dependent children and gross family income `fam` (CBL Schedule
para 2, 4; 2025 indexed amounts). -/
def childBenefit (n : Nat) (fam : Int) (year : Nat := 2025) : Int :=
  if n = 0 then 0 else
  let row := ((cbTableFor year).getD (min n 4 - 1) [])
  let col : Option Nat :=
    if fam ≤ cbCol1 then some 0 else if fam ≤ cbCol2 then some 1 else if fam ≤ cbCol3 then some 2
    else if fam ≤ cbLimitFor year n then some 3 else none
  match col with
  | none => 0
  | some k => (n : Int) * row.getD k 0

/-- Single-parent benefit per year (cents): CBL Schedule para 8, Table B, monthly per child × 12. -/
def singleParent (single : Bool) (n : Nat) (fam : Int) (year : Nat := 2025) : Int :=
  if !single || n = 0 then 0
  else if fam ≤ spLimitLow then 12 * (n : Int) * (spMonthlyFor year).1
  else if fam ≤ spLimitHigh then 12 * (n : Int) * (spMonthlyFor year).2
  else 0

/-- The household's taxpayers, in cents, from the raw input line. -/
def people (c : HouseholdLine) : List Person :=
  let adults : List Json := match c.raw.getObjVal? TaxKernel.K.«adults».name with
    | .ok (.arr a) => a.toList
    | _ => []
  let tot (k : String) := centsOf c.raw k
  let n := adults.length
  let share (k : String) (idx : Nat) : Int :=
    if n ≤ 1 then tot k else if idx = 0 then half1 (tot k) else half2 (tot k)
  (adults.zipIdx).map fun (a, idx) =>
    { age := (a.getObjValAs? Nat "age").toOption.getD 40, w := centsOf a "wages", s := centsOf a "selfEmployment", p := centsOf a "pension",
      i := share "interest" idx, d := share "dividends" idx, dPre26 := share "dividendsFromPre2026Profits" idx,
      r := share "rentalIncome" idx,
      g := share "capitalGains" idx, c := share "charitable" idx, pc := share "pensionContributions" idx,
      ex := strOf a "cyFirstEmployment" }

/-- Non-resident household (gfr1c, 2026-11-30). SDC Law 117(I)/2002 (cylaw consolidation as of 2025-11-07) art. 2:
«κάτοικος της Δημοκρατίας» for an individual "σημαίνει άτομο που είναι κάτοικος της Δημοκρατίας, όπως ορίζεται από τις
διατάξεις του περί Φορολογίας του Εισοδήματος Νόμου, το οποίο επιπλέον έχει κατοικία (domicile) στη Δημοκρατία";
art. 3(2)(α) charges "Κάθε πρόσωπο που είναι κάτοικος στη Δημοκρατία" on dividends and (β) "κάθε πρόσωπο που είναι
κάτοικος στη Δημοκρατία" on interest. A household whose every adult is declared non-resident (`resident` or
`taxResident` false) therefore pays no SDC, as with `cyNonDom`. Income tax is unchanged (wages and Cyprus rent are
taxed on the same scale; dividends and interest are exempt for everyone, ITL art. 8). GESY on a non-resident's rent,
interest and dividends (GHS Law 89(I)/2001 art. 19(1)(ζ)) is kept as for a resident: that law's text was not held. -/
def allNonResidentCy (raw : Json) : Bool :=
  match raw.getObjVal? TaxKernel.K.«adults».name with
  | .ok (.arr a) => a.size > 0 && a.all fun x =>
      (x.getObjValAs? Bool "resident").toOption == some false ||
        (x.getObjValAs? Bool "taxResident").toOption == some false
  | _ => false

def optsOf (args : List String) (c : HouseholdLine) : Opts :=
  { statuteSI := args.contains "--statute-si",
    nonDom := args.contains "--non-dom" || boolOf c.raw "cyNonDom" || allNonResidentCy c.raw,
    -- Y2026
    year := if (c.year ≥ 2022 && c.year ≤ 2024) || c.year == 2026 then c.year else 2025 }

/-- Gross family income for the child benefit (CBL Schedule para 2: "ετήσιο ακαθάριστο οικογενειακό εισόδημα";
EUROMOD CR §2.6.2.3: wages, pensions, capital income, rents). Same-year income stands in for the previous year's. -/
def familyIncome (ps : List Person) : Int :=
  ps.foldl (fun a x => a + x.w + x.s + x.p + x.i + x.d + x.r) 0

def sumBy (l : List PersonOut) (f : PersonOut → Int) : Int := l.foldl (fun a x => a + f x) 0

/-- ITL art. 14Β(1) (Law 244(I)/2025 art. 10, from tax year 2026), child deduction per parent (cents):
"(α) σε κάθε γονέα χίλια ευρώ (€1.000) για το πρώτο, χίλια διακόσια πενήντα ευρώ (€1.250) για το δεύτερο και
χίλια πεντακόσια ευρώ (€1.500) για το τρίτο και για κάθε επιπρόσθετο εξαρτώμενο τέκνο". -/
def kdFirst : Int := 100000
def kdSecond : Int := 125000
def kdThirdPlus : Int := 150000
/-- ITL art. 14Β(1)(β) family-income ceilings (cents): €100.000 (up to two children), €150.000 (three or four),
€200.000 (five or more). -/
def kdLimit0to2 : Int := 10000000
def kdLimit3to4 : Int := 15000000
def kdLimit5plus : Int := 20000000
/-- ITL art. 14Β(1)(γ) (Law 244(I)/2025 art. 10): "τις σαράντα χιλιάδες ευρώ (€40.000) στην περίπτωση μονήρους
προσώπου" (cents). -/
def hbLimitSingle : Int := 4000000
/-- ITL art. 14Β(1), deduction (β): "έως δύο χιλιάδες ευρώ (€ 2.000) σε κάθε σύζυγο ή σύμβιο ή μονήρες πρόσωπο"
(main-residence loan interest or rent; cents). -/
def hbHousingCap : Int := 200000
/-- ITL art. 14Β(1), deduction (γ): "έως χίλια ευρώ (€1.000) σε κάθε σύζυγο ή σύμβιο ή μονήρες πρόσωπο"
(energy-efficiency, renewable and electric-vehicle capital spending; cents). -/
def hbGreenCap : Int := 100000

def outWith (args : List String) (c : HouseholdLine) : Out :=
  let o := optsOf args c
  let ps := people c
  -- 2026-11-30: ITL 118(I)/2002 art. 14Β(1) (Law 244(I)/2025 art. 10, from tax year 2026; held `cy/law/2025_1_244.txt`):
  -- for a resident whose family income does not exceed €100,000 (up to two children), €150,000 (three or four) or €200,000
  -- (five or more), "(α) σε κάθε γονέα χίλια ευρώ (€1.000) για το πρώτο, χίλια διακόσια πενήντα ευρώ (€1.250) για το δεύτερο
  -- και χίλια πεντακόσια ευρώ (€1.500) για το τρίτο και για κάθε επιπρόσθετο εξαρτώμενο τέκνο"; doubled for a single-parent
  -- family. Dependent children taken as those under 18 (`childAgeLimit`); each adult of the household taken as a parent;
  -- family income = the gross family income used for the child benefit. Non-residents (allNonResidentCy) get none.
  let kdPer : Int :=
    let fam0 := familyIncome ps
    let nk : Int := (c.childrenUnder childAgeLimit : Int)
    -- art. 14Β(1)(β): the ceiling counts «τα τέκνα κατά την 31η Δεκεμβρίου του φορολογικού έτους», and the second
    -- proviso: «“τέκνα” σημαίνει τα νόμιμα τέκνα, προγονούς, εκτός γάμου τέκνα και νόμιμα υιοθετημένα τέκνα» (no age
    -- or dependency test); only the deduction of (α) is for an «εξαρτώμενο τέκνο».
    let na : Int := (c.childrenUnder 200 : Int)
    let limit : Int := if na ≤ 2 then kdLimit0to2 else if na ≤ 4 then kdLimit3to4 else kdLimit5plus
    if o.year != 2026 || nk == 0 || fam0 > limit || allNonResidentCy c.raw then 0 else
    let base : Int := (if nk ≥ 1 then kdFirst else 0) + (if nk ≥ 2 then kdSecond else 0) + kdThirdPlus * pos (nk - 2)
    if ps.length == 1 then 2 * base else base
  let ps := ps.map fun x => { x with kd := kdPer }
  -- 2026-11-30: ITL art. 14Β(1) (Law 244(I)/2025 art. 10, held exchange/law/CY/lw2_cy_law_244_I_2025.txt):
  -- family income not above €100,000 (no children or up to two), €150,000 (three or four), €200,000 (five or more) or
  -- "(γ) τις σαράντα χιλιάδες ευρώ (€40.000) στην περίπτωση μονήρους προσώπου"; "(β) έως δύο χιλιάδες ευρώ (€ 2.000) σε κάθε
  -- σύζυγο ή σύμβιο ή μονήρες πρόσωπο αναφορικά με (i) δαπάνη για τόκους ... σε σχέση με εξυπηρετούμενο δάνειο για αγορά ή
  -- ανέγερση κύριας κατοικίας ... ή (ii) δαπάνη για ενοίκιο ... κύριας κατοικίας"; "(γ) έως χίλια ευρώ (€1.000) ...
  -- (i)-(ii) energy efficiency and renewable systems of the main residence, (iii) ηλεκτρικά οχήματα που εγγράφονται στο Τμήμα
  -- Οδικών Μεταφορών". "εξυπηρετούμενο δάνειο" is not defined (art. 14Β(3)(ε) defines only the non-performing loan): plain
  -- meaning. Inputs per adult (€, net of public grants, provisos): cyHomeLoanInterest, cyMainResidenceRent, cyGreenCapex.
  -- The four-year carry-forward of (γ) is not modelled. A lone adult without children is taken as a μονήρες πρόσωπο.
  let hbLimit : Int :=
    -- the children of the ceiling are all children of the household, whatever their age (second proviso of (β))
    let nk : Int := (c.childrenUnder 200 : Int)
    if nk == 0 then (if ps.length == 1 then hbLimitSingle else kdLimit0to2)
    else if nk ≤ 2 then kdLimit0to2 else if nk ≤ 4 then kdLimit3to4 else kdLimit5plus
  let hbOk := o.year == 2026 && !allNonResidentCy c.raw && familyIncome ps ≤ hbLimit
  let adultsJ : List Json := match c.raw.getObjVal? TaxKernel.K.«adults».name with
    | .ok (.arr a) => a.toList
    | _ => []
  let ps := ps.zipIdx.map fun (x, idx) =>
    let a := adultsJ.getD idx Json.null
    let housing := min hbHousingCap (pos (centsOf a "cyHomeLoanInterest") + pos (centsOf a "cyMainResidenceRent"))
    let green := min hbGreenCap (pos (centsOf a "cyGreenCapex"))
    { x with hb := if hbOk then housing + green else 0 }
  let rs := ps.map (person o)
  let n := c.childrenUnder childAgeLimit
  let fam := familyIncome ps
  -- Child Benefit Law 167(I)/2002 s. 4 (3) as amended by 118(I)/2017 (wbas.dmsw.gov.cy): no benefit when the family's
  -- property, deposits, shares, securities and bonds exceed €1,200,000; s. 4 (4) proviso: assets alienated in the
  -- 24 months before the application count, unless their necessity is explained. Household keys cyFamilyAssets and
  -- cyAssetsAlienated24m (euros); 2026.
  let cbAssets := pos (centsOf c.raw "cyFamilyAssets") + pos (centsOf c.raw "cyAssetsAlienated24m")
  let cb := if o.year == 2026 && cbAssets > 120000000 then 0 else childBenefit n fam o.year
  let sp := singleParent (ps.length == 1) n fam o.year
  let it := sumBy rs (·.tax)
  let pd (k : String) (f : PersonOut → Int) : List (String × Json) :=
    (rs.zipIdx).map fun (r, idx) => Out.d s!"p{idx + 1}_{k}_cents" (f r)
  Out.make c "CY" "EUR" it
    (surtaxes := [("SDC_dividends", sumBy rs (·.sdcD)), ("SDC_interest", sumBy rs (·.sdcI)),
                  ("SDC_rent", sumBy rs (·.sdcR)), ("GESY_income", sumBy rs (·.gesyInc))])
    (employeeSocial := sumBy rs (·.si) + sumBy rs (·.gesyEarn))
    (benefits := cb + sp)
    (detail := [Out.d "taxableIncome_cents" (sumBy rs (·.taxable)), Out.d "SI_cents" (sumBy rs (·.si)),
                Out.d "GESY_earnings_cents" (sumBy rs (·.gesyEarn)), Out.d "childBenefit_cents" cb,
                Out.d "singleParent_cents" sp, Out.d "familyIncome_cents" fam]
      ++ pd "taxable" (·.taxable) ++ pd "tax" (·.tax) ++ pd "art14" (·.art14) ++ pd "art14Cap" (·.art14Cap)
      ++ pd "art14Claim" (·.art14Claim) ++ pd "exempt" (·.exempt) ++ pd "ti0" (·.ti0))
    (unsupported := ["life-insurance premiums (art. 14(1))", "art. 20 foreign-pension option, art. 20A widow's pension",
      "self-employed SI notional minimum incomes", "child benefit: asset test, residence test, previous-year income",
      "children 18-20 in education / National Guard", "SDC deemed dividend distribution (company side)",
      "monthly SI ceiling with a 13th salary (annual cap used)"] ++
      (if ps.any (fun x => x.age >= 65 && (x.w > 0 || x.s > 0)) then
        ["SIL art. 16: SI after ordinary pensionable age not computed; pension-qualification extension to at most 68 and exact birthday are not inputs"] else []) ++
      (if o.year == 2026 && ps.any (fun x => x.s > 0) then
        ["HRDA fee for self-employed from 6 April 2026: insurable-earnings ceiling and earning period not computed (Κ.Δ.Π. 128/2026 regs. 5(3), 11)"] else []) ++
      (if o.year < 2025 then ["tax year " ++ toString o.year ++ ": SI rates and ceiling, child and single-parent benefit amounts and limits are year-specific; SDC rates and the art. 8(21Α)/(23Α) statuses use the 2025 text (the 23Α threshold changed in 2022)"] else []))

def out (c : HouseholdLine) : Out := outWith [] c

def country : Country :=
  { code := "CY", name := "Cyprus", currency := "EUR", year := "2025", compute := out, computeWith := outWith }

end CYTax26
