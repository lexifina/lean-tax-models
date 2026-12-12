import MvGlobal.Pit
import TaxKernel.Global2.Sector
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Maldives 2025: income tax on companies and withholding on non-residents (1200)

Income Tax Act (Law 25/2019): the the build server copy is the consolidated text of 2026-08-31 (not the 2025 version) (B).
* Companies: first MVR 500,000 of taxable income 0 %, 15 % above. Banks licensed under Law 24/2010 use s. 8.
* Withholding on non-residents' royalties, interest and fees: 10 %.
-/

namespace MvGlobal.Corporate
open TaxKernel TaxKernel.Global

def cit : CorpRegime :=
  { name := "Income tax on companies",
    sched := Schedule.ofList [(0, 0), (500000, 1500)] }

-- provenance: property (well-formedness of the parameter record)
theorem cit_valid : TaxKernel.Global.CorpRegime.wf cit = true := by decide

def citStatute : String := "Income Tax Act (Law 25/2019) (company rates)"

private def bankCit : CorpRegime :=
  { cit with sched := Schedule.flat 2500 }

-- provenance: property (well-formedness of the parameter record)
private theorem bankCit_valid : TaxKernel.Global.CorpRegime.wf bankCit = true := by decide

private def licensedBank (sectors : Option (List String)) : Bool :=
  (sectors.getD []).contains "maldivesLicensedBank"

private def unclassifiedBank (sectors : Option (List String)) : Bool :=
  (sectors.getD []).contains "bank" && !licensedBank sectors

def bankScopeNotes (facts : CanonGlobal) : List String :=
  if facts.entity == .company && unclassifiedBank (companySectors facts) then
    ["Company income tax not computed: 'bank' does not establish Law 24/2010 licence status; specify maldivesLicensedBank for a licensed bank"]
  else []

/-- Income Tax Act s. 71(b), (f)(2), national rule in 2025 and 2026.
Held official Dhivehi consolidations 1313 (2021-07-20) and 1326 (2026-08-31),
https://mvlaw.gov.mv/en/legislations/294/consolidations/1313 (also /1326).
Section 71 is identical in both; source hashes are in ownmv/FIXES.md.
Interest expense is the financing cost already deducted in profit and admissible
under s. 22; ebitda is tax-EBITDA before s. 33 losses, as defined in s. 71(f)(5).
The s. 71(a) exclusions are statutory classifications, not turnover proxies. -/
private def interestAdjustment (facts : CanonGlobal) : Int :=
  let company := (facts.raw.getObjVal? TaxKernel.K.«company».name).toOption.getD Lean.Json.null
  let exempt := licensedBank (companySectors facts) ||
    TaxKernel.K.«maldivesLicensedFinancialInstitution».bool company ||
    TaxKernel.K.«maldivesSmeClassified».bool company ||
    TaxKernel.K.«maldivesGovernmentMajorityOwned».bool company
  if exempt || (facts.year != 2025 && facts.year != 2026) then 0 else
  let expense := pos (TaxKernel.K.«interestExpense».int company)
  -- s. 71(b): interest to a Law 24/2010 bank or a Law 6/81 licensed
  -- insurance, finance-leasing or housing-finance institution is excluded.
  let excluded := min expense (pos (TaxKernel.K.«interestToLicensedBankOrEligibleNBFI».int company))
  let subject := expense - excluded
  -- s. 71(f)(2): «ޓެކްސް-އެބިޓްޑާ ގެ %30 (ތިރީސް އިންސައްތަ)».
  let earnings := TaxKernel.K.«ebitda».int company (facts.company.profit + expense)
  let capacity := pos earnings * 30 / 100
  pos (subject - capacity)

private def incomeTaxCharges (facts : CanonGlobal) : List Charge :=
  let sectors := companySectors facts
  let adjustment := interestAdjustment facts
  let company := { facts.company with profit := facts.company.profit + adjustment }
  if licensedBank sectors then
    [bankCit.citCharge facts.company "Income Tax Act (Law 25/2019) s. 8 (a)–(b): %25 (ފަންސަވީސް އިންސައްތަ) on taxable income (Law 24/2010 licence)"]
  else if unclassifiedBank sectors then []
  else [cit.citCharge company (citStatute ++
    (if adjustment == 0 then "" else "; Income Tax Act s. 71(b), (f)(2): interest above 30% of tax-EBITDA added back"))]

def wht : Wht :=
  { name := "Withholding tax on payments to non-residents", rules := [
      { kind := .dividend, rateBp := 1000, statute := "ITA (Law 25/2019) consolidation 1 (mvlaw.gov.mv 1313, in force 2021-07-20 to 2026-08-30) s. 55 (a) (4): 10 %; s. 12 (a) exempts only dividends to residents" },
      { kind := .interest, rateBp := 1000, statute := "ITA (Law 25/2019) consolidation 1 (mvlaw.gov.mv 1313, in force 2021-07-20 to 2026-08-30) s. 55 (a) (3): 10 % (not on interest to a bank or NBFI accepted by MIRA)" },
      { kind := .royalty, rateBp := 1000, statute := "ITA (Law 25/2019) consolidation 1 (mvlaw.gov.mv 1313, in force 2021-07-20 to 2026-08-30) s. 55 (a) (2): 10 %" },
      { kind := .rent, rateBp := 1000, statute := "ITA (Law 25/2019) consolidation 1 (mvlaw.gov.mv 1313, in force 2021-07-20 to 2026-08-30) s. 55 (a) (1): 10 % on rent of immovable property in the Maldives" },
      { kind := .services, rateBp := 1000, statute := "ITA (Law 25/2019) consolidation 1 (mvlaw.gov.mv 1313, in force 2021-07-20 to 2026-08-30) s. 55 (a) (5): 10 % on technical service fees" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

private def rentOutsideScope : Wht :=
  { name := wht.name, rules := [WhtRule.zero .rent
    "ITA (Law 25/2019) s. 55(ހ)(1), mvlaw.gov.mv 1313 and 1326: rent of immovable property situated in the Maldives paid to a non-resident"] }

-- provenance: property (well-formedness of the parameter record)
private theorem rentOutsideScope_valid : TaxKernel.Global.Wht.wf rentOutsideScope = true := by decide

private def foreignRentSource (source : String) : Bool :=
  source.length == 2 && source != "MV" && source != "XX" && source != "ZZ" && source != "EU" &&
    source.toList.all (fun letter => decide ('A' ≤ letter ∧ letter ≤ 'Z'))

private def withholdingCharges (facts : CanonGlobal) : List Charge :=
  let company := (facts.raw.getObjVal? TaxKernel.K.«company».name).toOption.getD Lean.Json.null
  let records := TaxKernel.K.«paymentsAbroad».arr company
  facts.company.paymentsAbroad.zipIdx.map fun (payment, index) =>
    let record := records[index]?.getD Lean.Json.null
    let outsideRent := payment.kind == .rent &&
      (TaxKernel.K.«recipientState».str record == "MV" || foreignRentSource (TaxKernel.K.«sourceCountry».str record))
    (if outsideRent then rentOutsideScope else wht).chargeOf payment index

def families : List Family :=
  [{ name := "1200 corporate income tax and withholding", covers := [.cit],
     run := fun _ g _ => if g.entity != .company then [] else
       incomeTaxCharges g
       ++ withholdingCharges g }]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  if (companySectors g).isNone then
    ["Section 8 bank rate not used unless company.sector specifies maldivesLicensedBank (Law 24/2010 licence)"]
  else bankScopeNotes g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cit.citTax { profit := 1000000 } == 75000
#guard wht.amount { kind := .interest, amount := 1000 } == 100
#guard wht.amount { kind := .royalty, amount := 1000 } == 100
#guard wht.amount { kind := .services, amount := 1000 } == 100
#guard wht.amount { kind := .dividend, amount := 1000 } == 100
#guard wht.amount { kind := .rent, amount := 1000 } == 100

end MvGlobal.Corporate
