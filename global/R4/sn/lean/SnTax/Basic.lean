import SnTax.Params
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Senegal 2025: impôt sur le revenu (IR), TRIMF, final withholdings on investment income

Unit: the individual. Art. 59 1.: "Chaque contribuable est soumis à l'impôt sur le revenu en raison de ses revenus
personnels"; spouses are taxed separately. The family enters only through the number of parts of art. 174 2., which
sets a *reduction of the tax* (art. 174 1.), not an income quotient: the registry's "family-quotient" description is
corrected here (the parts choose a row of a rate/minimum/maximum table).

Parts (art. 174 2.-4.): single, divorced or widowed without child 1; married without child 1,5; each dependent child
gives "de façon égale, une demi-part au profit de chacun des parents disposants de revenus"; "Dans la mesure où un seul
conjoint dispose de revenus imposables, il lui est attribué une demi-part supplémentaire"; at most 5 parts. Reading:
the table's "Marié" row applies to each married spouse who files, and the extra half-part of 3. is added to it (a
married sole earner without children has 2 parts). For two separate unmarried returns the listed children default to
the first taxpayer; for spouses they default to both. These are input conventions, not conditions of parenthood.
Each child's optional `snDependentAdult1` and `snDependentAdult2` booleans state dependency for the respective taxpayer.

Investment income: dividends 10 % and bank interest 8 % are final withholdings (arts. 203 2. a), 209); rents are
net revenus fonciers (gross less 30 %, art. 68 c)) added to the global income (art. 54 II), or, as an election, the CGF
of arts. 74-78. Employee social contributions (IPRES, IPM) are not included in take-home pay (`unsupported`).
-/

namespace SnTax
open TaxKernel

/-- Art. 168 b): net taxable wage after the 30 % flat deduction capped at 900 000 F. -/
def wageNet (w : Int) : Int :=
  if w ≤ 0 then 0 else w - min (w * wageAbatRate / BP) wageAbatCap

/-- Art. 164 1.: pensions after the 40 % deduction, at least 1 800 000 F (never more than the pension). -/
def pensionNet (p : Int) : Int :=
  if p ≤ 0 then 0 else pos (p - max (p * pensionAbatRate / BP) pensionAbatMin)

/-- Art. 66-68: net rental income = gross less the 30 % flat deduction (other charges of art. 68 a), b), d) are not in
the contract). A deficit is carried forward (art. 69), not set against other income: floored at 0 here. -/
def rentalNet (r : Int) : Int :=
  if r ≤ 0 then 0 else r - r * rentalAbatRate / BP

/-- Art. 78: the contribution globale foncière on the gross annual rent (elected under art. 75, at most 30 M). -/
def cgf (r : Int) : Int :=
  if r ≤ 0 then 0 else
  let t := if r ≤ 12000000 then r / 12 else if r ≤ 18000000 then r * 15 / 120 else r * 2 / 12
  max t cgfMin

/-- Art. 173 1.: income rounded down to the thousand. -/
def roundIncome (x : Int) : Int := toMultiple .down incomeRounding (pos x)

/-- Art. 173 1.: the tax of the barème on the rounded income (exact in francs: thousands × whole percent). -/
def grossTax (taxable : Int) : Int := divR .down (sched.ticks (roundIncome taxable)) BP

/-- Art. 174 1.: the family reduction for `n2` half-parts (rate × tax, between the row's minimum and maximum, never
more than the tax). Reading: the rate × tax product is rounded down to the franc. -/
def reduction (n2 tax : Int) : Int :=
  match redTable.find? (fun r => r.1 == min n2 maxHalfParts) with
  | some (_, r, mn, mx) => min tax (clamp mn mx (tax * r / BP))
  | none => 0

/-- Art. 173-174: the IR of one taxpayer with `n2` half-parts; art. 174 1. caps it at 43 % of the taxable income. -/
def irTax (n2 taxable : Int) : Int :=
  let ti := roundIncome taxable
  let t := grossTax ti
  min (t - reduction n2 t) (ti * taxCapRate / BP)

/-- Art. 282: the TRIMF of one beneficiary of wages or pensions, by gross income band. -/
def trimf (gross : Int) : Int :=
  match trimfTable.find? (fun r => gross ≥ r.1) with
  | some (_, a) => a
  | none => 900

/-- Number of half-parts of one taxpayer (art. 174 2.-4.; reading in the module docstring). -/
def halfParts (married soleEarner : Bool) (kids : Int) : Int :=
  let base : Int := if married then 3 else 2
  let extra : Int := if married && soleEarner then 1 else 0
  min maxHalfParts (base + extra + kids)

/-- One adult's income items (whole francs). -/
structure Person where
  wages : Int
  pension : Int
  se : Int
  rentNet : Int
  hasIncome : Bool

/-- CGI arts. 157(3), 122 and 16: ordinary deficits are « reporté[s] sur les bénéfices des années
suivantes jusqu'à la 3ème inclusivement ». Carry-ins are unused losses of this taxpayer's same activity. -/
def professionalProfit (net : Int) (year : Nat) (losses : Array Lean.Json) : Int :=
  let carried := losses.foldl (fun balance entry =>
    let age := (year : Int) - TaxKernel.K.«year».int entry
    if 0 < age && age ≤ 3 then balance + pos (TaxKernel.K.«amount».int entry) else balance) (0 : Int)
  pos (net - carried)

/-- CGI art. 259(2): a resident's net gain on a personal sale of shares to a third party during the
life of the company is taxed « au taux de 25% pour le tiers de son montant » under the family test,
or « au même taux pour la moitié de leur montant » otherwise. The family must have held management
office and its joint profit rights must have « dépassé ensemble 25% » within the last five years.
The condition does not apply to annually taxed partners of a société de personnes. The household
default is an ordinary personal domestic share; the amount is the statutory net gain, not proceeds.
Unlisted property-rich company shares (art. 259(3)) and other gain kinds are not assessed here. -/
def personalShareGainTax (c : HouseholdLine) : Option Int :=
  let kind := (c.str? "snCapitalGainKind").getD "personalShares"
  let shareBp := TaxKernel.K.«snFamilyPeakProfitShareBp5y».int c.raw
  if (kind != "personalShares" && kind != "annuallyTaxedPartnershipShares") || shareBp < 0 || shareBp > BP then none
  else
    let familyTest := TaxKernel.K.«snFamilyManagement5y».bool c.raw false && shareBp > 2500
    let divisor : Int := if familyTest || kind == "annuallyTaxedPartnershipShares" then 3 else 2
    some (divR .down (pos c.capitalGains * 2500) (BP * divisor))

def out (c : HouseholdLine) : Out :=
  let kids : Int := c.childrenUnder childAgeLimit
  let rentalElect := (c.str? "snRental").getD "ir"
  let useCgf := rentalElect == "cgf" && c.rentalIncome > 0 && c.rentalIncome ≤ cgfLimit
  let rentForIr := if useCgf then 0 else c.rentalIncome
  let n := c.adults.length
  -- rents of a couple split equally between the spouses (reading: joint ownership)
  let rentShare : List Int := if n == 2 then [half1 rentForIr, half2 rentForIr] else [rentForIr]
  let adultInputs := TaxKernel.K.«adults».arr c.raw
  let people : List Person := (c.adults.zip rentShare).zipIdx.map fun ((a, r), adultIndex) =>
    let losses := TaxKernel.K.«snOrdinaryProfessionalLosses».arr (adultInputs[adultIndex]?.getD .null)
    { wages := a.wages, pension := a.pension, se := professionalProfit a.selfEmployment c.year losses, rentNet := rentalNet r,
      hasIncome := a.wages > 0 || a.pension > 0 || a.selfEmployment > 0 || r > 0 }
  let earners := people.filter (·.hasIncome)
  let married := c.married && n == 2
  let childrenInput := TaxKernel.K.«children».arr c.raw
  let dependentMinors (adultIndex : Nat) : Int :=
    let key := if adultIndex == 0 then "snDependentAdult1" else "snDependentAdult2"
    let defaultLink := adultIndex == 0 || married
    ((c.children.zipIdx.filter fun (child, childIndex) =>
      child.age < childAgeLimit && boolField (childrenInput[childIndex]?.getD .null) key defaultLink).length : Nat)
  let sole := married && earners.length == 1
  -- art. 55 3. and 5.: household-level deductions claimed by the first adult (reading)
  let p1wages := (c.adults.headD {}).wages
  let volPen := min (pos c.pensionContributions) (p1wages * volPensionCapRate / BP)
  let netIncome (p : Person) : Int := wageNet p.wages + pensionNet p.pension + p.se + p.rentNet
  let taxes := (people.zipIdx).map fun (p, i) =>
    if !p.hasIncome then (0, 0) else
    let ni := netIncome p
    let gift := if i == 0 then min (pos c.charitable) (ni * giftCapRate / BP) else 0
    let ded := if i == 0 then volPen + gift else 0
    let ti := pos (ni - ded)
    -- CGI art. 174 2.: « une demi-part au profit de chacun des parents disposants de revenus ».
    (irTax (halfParts married sole (dependentMinors i)) ti, roundIncome ti)
  let ir := sumInts (taxes.map (·.1))
  let taxable := sumInts (taxes.map (·.2))
  let divT := divR .down (pos c.dividends * dividendRate) BP
  let intT := divR .down (pos c.interest * bankInterestRate) BP
  let shareTax := personalShareGainTax c
  let cgfT := if useCgf then cgf c.rentalIncome else 0
  -- TRIMF: each beneficiary of wages or pensions; a married earner also pays it for a spouse without income (art. 276)
  let trimfs := people.map fun p =>
    if p.wages > 0 || p.pension > 0 then trimf (p.wages + p.pension) * (if sole then 2 else 1) else 0
  let trimfT := sumInts trimfs
  let newLosses := c.adults.zipIdx.filterMap fun (adult, adultIndex) =>
    if adult.selfEmployment < 0 then some (Out.d s!"snNewProfessionalLossAdult{adultIndex + 1}" (-adult.selfEmployment)) else none
  let unsup :=
    [if c.adults.any (·.wages > 0) then
       "employeeSocial: employee IPRES and IPM contributions are not computed; amounts due are not deducted from net pay"
     else "employeeSocial: employee IPRES and IPM contributions are not computed"] ++
    (if c.capitalGains != 0 && shareTax.isNone then ["capitalGains: gain kind or family profit share outside the modelled personal-share scope; business assets, unlisted property-rich company shares (CGI art. 259(3)) and other disposals need their own treatment"] else []) ++
    (if c.adults.any (·.selfEmployment != 0) then ["selfEmployment: net BNC/BIC result before prior losses. snOrdinaryProfessionalLosses on each adult records remaining ordinary same-activity losses by year and amount. No automatic prior-year ledger or deferred depreciation; CGU, réel simplifié (art. 172) and patente not modelled"] else []) ++
    (if kids > 0 then ["children: counted minors are assumed to have no distinct income (CGI art. 177)"] else []) ++
    (if kids > 0 && n == 2 then ["children: where snDependentAdult1 or snDependentAdult2 is unspecified, dependency defaults to both spouses or to the first unmarried taxpayer (CGI arts. 174 and 177)"] else []) ++
    (if c.children.any (fun child => child.age ≥ childAgeLimit && child.age < 25) then
       ["children aged 18-24: not counted; eligibility through studies or infirmity is not recorded (CGI art. 177)"] else []) ++
    (if c.children.any (fun child => child.age ≥ 25) then
       ["children aged 25 or over: not counted; eligibility through infirmity is not recorded (CGI art. 177)"] else [])
  Out.make c "SN" "XOF" (ir + divT + intT + shareTax.getD 0 + cgfT) (localIncomeTax := trimfT)
    (detail := newLosses ++ [Out.d "irBareme" ir, Out.d "taxableIncome" taxable, Out.d "dividendTax" divT,
                Out.d "interestTax" intT, Out.d "capitalGainTax" (shareTax.getD 0), Out.d "cgf" cgfT, Out.d "trimf" trimfT,
                Out.dStr "note" "CGI 2012-31 (DGID edition Jan. 2025): wages less 30 % (cap 900 000), barème art. 173 on income rounded to 1 000, family reduction art. 174 by parts; TRIMF art. 282 as local tax; dividends 10 % and bank interest 8 % final. Household capitalGains defaults to the net gain on ordinary personally held domestic shares (art. 259(2))."])
    (unsupported := unsup)

def country : Country :=
  { code := "SN", name := "Senegal (impôt sur le revenu, TRIMF)", currency := "XOF", year := "2025", compute := out }

end SnTax
