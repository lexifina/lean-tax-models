import UsGlobal.Pit
import UsGlobal.StateParams26
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Connecticut: property tax credit, elective pass-through entity tax and its member credit, household sales tax
exemptions, tax year 2026 

Official text read (Connecticut General Assembly, General Statutes revised to January 1, 2025, and the 2026 Supplement
revised to January 1, 2026, which holds the sections amended in the 2025 sessions):
- Chapter 229 (https://www.cga.ct.gov/current/pub/chap_229.htm, sha256 9bda4ecdbbe39374...), § 12-704c; the 2026
  Supplement (https://www.cga.ct.gov/2026/sup/chap_229.htm, sha256 2faa8eebcad4e951...) does not amend it.
  (a) a resident "shall be entitled to a credit ... of the amount of property tax ... first becoming due and actually
  paid during such taxable year by such person on such person's primary residence or motor vehicle";
  (b)(1)(C) the credit "shall not exceed ... for taxable years commencing on or after January 1, 2022, three hundred
  dollars" (joint filers: in the aggregate); (b)(2) the age-65-or-dependent condition applied to 2017-2021 only;
  (c)(1)(D) unmarried: Connecticut AGI over "forty-nine thousand five hundred dollars, the amount of the credit shall
  be reduced by fifteen per cent for each ten thousand dollars, or fraction thereof"; (c)(2) married filing
  separately: over $35,250, 15 % for each $5,000 or fraction; (c)(3) head of household: over $54,500; (c)(4) joint:
  over $70,500; (f) the credit "shall not be used to reduce such tax liability to less than zero".
  Form CT-1040 Schedule 3 order: the lesser of the property tax paid and $300, less that amount times the decimal.
- Chapter 228z (https://www.cga.ct.gov/current/pub/chap_228z.htm, sha256 ee56d9f6664be454...; not in the 2026
  Supplement), § 12-699: (b) "For taxable years commencing on or after January 1, 2024, an affected business entity
  ... may elect to pay ... a tax as determined under this section"; (c) "The tax due ... shall be equal to six and
  ninety-nine-hundredths per cent multiplied by the tax base. The tax base shall be equal to the resident portion of
  unsourced income plus modified Connecticut source income"; (a)(9) modified Connecticut source income = Connecticut
  source income times the ownership share of members subject to chapter 229; (f)(1) each member subject to chapter 229
  gets a credit equal to its "direct and indirect share of the tax due and paid ... multiplied by eighty-seven and
  one-half per cent"; an excess over the member's tax is refunded.
- Chapter 219 (https://www.cga.ct.gov/current/pub/chap_219.htm; 2026 Supplement
  https://www.cga.ct.gov/2026/sup/chap_219.htm, sha256 of the held copies in the bundle note): § 12-412 exempts
  (3)(A) gas and electricity "for use (i) in any residential dwelling", (4) "medicine only by prescription", (13)
  "Sales of food products for human consumption" (meals excluded), (120) nonprescription drugs or medicines; (47)
  and (119) (clothing) are repealed, so clothing is taxable; § 12-407e (a)(2): "On and after July 1, 2015, from the
  third Sunday in August until the Saturday next succeeding", no tax on an article of clothing or footwear "the cost
  of which article to the purchaser is less than one hundred dollars"; rate 6.35 % (§§ 12-408(1)(A), 12-411(1)(A)).

Optional inputs; a line without them is unchanged.

| Key | Provision |
|---|---|
| household `propertyTaxPaid` (property tax on the primary residence or motor vehicle, first due and paid in the year), usState "CT", resident | § 12-704c |
| company `usState` "CT" with `ptetElection` (or `ptetElective`, `ctPtetElected`) true: `ctSourceIncome`, `residentUnsourcedIncome` (the resident portion), `ctSubjectOwnershipBp` (share owned by members subject to chapter 229, default 10000) | § 12-699(b), (c), (a)(9) |
| household `ctPteTaxShare` (or `pteTaxPaid`), usState "CT": the member's share of the entity tax due and paid | § 12-699(f)(1) |
| household or company `ctPurchases` {`general`, `clothing`, `groceries`, `prescriptionMedicine`, `nonprescriptionDrugs`, `residentialUtilities`, `clothingArticles` [{`price`}], `salesTaxFreeWeek`} | §§ 12-407e, 12-408(1)(A), 12-411(1)(A), 12-412(3)(A), (4), (13), (120) |
-/
namespace UsGlobal.ConnecticutTaxes
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

def arr (j : Json) : List Json := match j with | .arr a => a.toList | _ => []

/-- The object under `k`: household first, then the line's top level, then the company record. -/
def inputByName (g : CanonGlobal) (k : String) : Option Json :=
  if has g.household.raw k then some (g.household.raw.getObjValD k)
  else if has g.raw k then some (g.raw.getObjValD k)
  else
    let c := g.raw.getObjValD TaxKernel.K.«company».name
    if has c k then some (c.getObjValD k) else none

/-- `inputByName` on a declared key of kind `object` (kind-checked; `inputByName` is for keys computed at run time). -/
def input (g : CanonGlobal) (key : TaxKernel.InputKey) (_h : key.kind ∈ TaxKernel.objKinds := by decide) :
    Option Json :=
  inputByName g key.name

/-- § 12-704c (b)(1)(C), (c): the lesser of the property tax paid and $300, reduced by 15 % for each $10,000 ($5,000
married filing separately), or fraction, of Connecticut AGI above the filing status threshold. -/
def credit704c (filing : StateEngine26.StFiling) (agi paid : Int) : Int :=
  let base := min (pos paid) 300
  let (start, step) : Int × Int :=
    if filing == UsGlobal.StateEngine26.StFiling.mfj then (70500, 10000)
    else if filing == UsGlobal.StateEngine26.StFiling.hoh then (54500, 10000)
    else if filing == UsGlobal.StateEngine26.StFiling.mfs then (35250, 5000)
    else (49500, 10000)
  let steps := StateEngine26.ceilDiv (agi - start) step
  let pct := pos (100 - 15 * steps)
  divR .halfUp (base * pct) 100

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard credit704c UsGlobal.StateEngine26.StFiling.single 80000 4000 == 120
#guard credit704c UsGlobal.StateEngine26.StFiling.mfj 80000 5000 == 255
#guard credit704c UsGlobal.StateEngine26.StFiling.hoh 60000 200 == 170
#guard credit704c UsGlobal.StateEngine26.StFiling.single 45000 4000 == 300
#guard credit704c UsGlobal.StateEngine26.StFiling.single 120000 4000 == 0

def propertyCreditCharges (g : CanonGlobal) : List Charge :=
  let h := g.household.raw
  if g.entity == .company || g.year != 2026 || TaxKernel.K.«usState».str h != "CT" || !TaxKernel.K.«propertyTaxPaid».has h then [] else
  if !TaxKernel.K.«resident».bool h true || TaxKernel.K.«nonresident».bool h false then [] else
  let paid := pos (TaxKernel.K.«propertyTaxPaid».int h)
  if paid == 0 then [] else
  match StateEngine26.engineCompute StateParams26.pCT g with
  | none => []
  | some r =>
    let full := credit704c r.filing r.stAgi paid
    let cr := min full (pos r.taxLeft)
    if cr == 0 then [] else
    [flatCharge .pit "Connecticut income tax credit for property tax paid" (0 - cr) (level := .state) (base := paid)
      (statute := s!"Conn. Gen. Stat. § 12-704c (b)(1)(C), (c), (f) (tax year 2026): lesser of property tax paid {paid} and $300, less 15 % per $10,000 (or fraction) of Connecticut AGI {r.stAgi} over the {r.filing} threshold = {full}; at most the tax {r.taxLeft}")]

def ptetCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.year != 2026 then [] else
  let c := g.raw.getObjValD TaxKernel.K.«company».name
  if TaxKernel.K.«usState».str c != "CT" then [] else
  if !(TaxKernel.K.«ptetElection».bool c false || TaxKernel.K.«ptetElective».bool c false || TaxKernel.K.«ctPtetElected».bool c false) then [] else
  let src := pos (TaxKernel.K.«ctSourceIncome».int c)
  let subjBp := if TaxKernel.K.«ctSubjectOwnershipBp».has c then max 0 (min 10000 (TaxKernel.K.«ctSubjectOwnershipBp».int c)) else 10000
  let modSrc := divR .halfUp (src * subjBp) 10000
  let unsourced := pos (TaxKernel.K.«residentUnsourcedIncome».int c)
  let base := unsourced + modSrc
  if base == 0 then [] else
  [charge .cit "Connecticut pass-through entity tax (elective)" base id (fun x => divR .halfUp (x * 699) 10000)
    (level := .state)
    (statute := s!"Conn. Gen. Stat. § 12-699(b), (c), (a)(9) (taxable years from 2024; tax year 2026): 6.99 % of the resident portion of unsourced income {unsourced} plus modified Connecticut source income {modSrc} (Connecticut source income {src} x {subjBp} bp owned by members subject to chapter 229)")]

def memberCreditCharges (g : CanonGlobal) : List Charge :=
  let h := g.household.raw
  if g.entity == .company || g.year != 2026 || TaxKernel.K.«usState».str h != "CT" then [] else
  let share := if TaxKernel.K.«ctPteTaxShare».has h then pos (TaxKernel.K.«ctPteTaxShare».int h) else pos (TaxKernel.K.«pteTaxPaid».int h)
  if share == 0 then [] else
  let cr := divR .halfUp (share * 875) 1000
  [flatCharge .pit "Connecticut income tax credit for pass-through entity tax paid" (0 - cr) (level := .state) (base := share)
    (statute := s!"Conn. Gen. Stat. § 12-699(f)(1) (tax year 2026): 87.5 % of the member's share {share} of the pass-through entity tax due and paid; an excess over the income tax is refunded")]

def salesCharges (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ctPurchases» with
  | none => []
  | some o =>
    if g.year != 2026 then [] else
    let week := TaxKernel.K.«salesTaxFreeWeek».bool o false
    let arts := arr (o.getObjValD TaxKernel.K.«clothingArticles».name)
    let artTaxable := arts.foldl (fun s a => let p := pos (TaxKernel.K.«price».int a); if week && p < 100 then s else s + p) 0
    let artExempt := arts.foldl (fun s a => let p := pos (TaxKernel.K.«price».int a); if week && p < 100 then s + p else s) 0
    let taxable := pos (TaxKernel.K.«general».int o) + pos (TaxKernel.K.«clothing».int o) + artTaxable
    let exempt := pos (TaxKernel.K.«groceries».int o) + pos (TaxKernel.K.«prescriptionMedicine».int o)
      + pos (TaxKernel.K.«nonprescriptionDrugs».int o) + pos (TaxKernel.K.«residentialUtilities».int o) + artExempt
    [charge .salesTax "Connecticut sales and use tax on household purchases" (taxable + exempt) (fun _ => taxable)
      (fun x => divR .halfUp (x * 635) 10000) (level := .state)
      (statute := s!"Conn. Gen. Stat. §§ 12-408(1)(A), 12-411(1)(A) 6.35 % on taxable purchases {taxable}; exempt {exempt}: § 12-412(3)(A) residential gas and electricity, (4) prescription medicine, (13) food products, (120) nonprescription drugs; clothing taxable ((47), (119) repealed) except articles under $100 in the August week of § 12-407e(a)(2)")]

def family : Family :=
  { name := "1320 Connecticut property tax credit, elective pass-through entity tax and member credit, household purchases",
    covers := [],
    run := fun _ g _ => propertyCreditCharges g ++ ptetCharges g ++ memberCreditCharges g ++ salesCharges g }

def families : List Family := [family]

end UsGlobal.ConnecticutTaxes
