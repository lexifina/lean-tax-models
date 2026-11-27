import MvGlobal.Pit
import TaxKernel.Global2.Sector

/-!
# Maldives 2025: income tax on companies and withholding on non-residents (1200)

Income Tax Act (Law 25/2019): the copy is the consolidated text of 2026-08-31 (not the 2025 version) (B).
* Companies: first MVR 500,000 of taxable income 0 %, 15 % above. Banks licensed under Law 24/2010 use s. 8.
* Withholding on non-residents' royalties, interest and fees: 10 %.
-/

namespace MvGlobal.Corporate
open TaxKernel TaxKernel.Global

def cit : CorpRegime :=
  { name := "Income tax on companies",
    sched := Schedule.ofList [(0, 0), (500000, 1500)] }

def citStatute : String := "Income Tax Act (Law 25/2019) (company rates)"

private def bankCit : CorpRegime :=
  { cit with sched := Schedule.flat 2500 }

private def licensedBank (sectors : Option (List String)) : Bool :=
  (sectors.getD []).contains "maldivesLicensedBank"

private def unclassifiedBank (sectors : Option (List String)) : Bool :=
  (sectors.getD []).contains "bank" && !licensedBank sectors

def bankScopeNotes (facts : CanonGlobal) : List String :=
  if facts.entity == .company && unclassifiedBank (companySectors facts) then
    ["Company income tax not computed: 'bank' does not establish Law 24/2010 licence status; specify maldivesLicensedBank for a licensed bank"]
  else []

private def incomeTaxCharges (facts : CanonGlobal) : List Charge :=
  let sectors := companySectors facts
  if licensedBank sectors then
    [bankCit.citCharge facts.company "Income Tax Act (Law 25/2019) s. 8 (a)–(b): %25 (ފަންސަވީސް އިންސައްތަ) on taxable income (Law 24/2010 licence)"]
  else if unclassifiedBank sectors then []
  else [cit.citCharge facts.company citStatute]

def wht : Wht :=
  { name := "Withholding tax on payments to non-residents", rules := [
      { kind := .dividend, rateBp := 1000, statute := "ITA (Law 25/2019) consolidation 1 (mvlaw.gov.mv 1313, in force 2021-07-20 to 2026-08-30) s. 55 (a) (4): 10 %; s. 12 (a) exempts only dividends to residents" },
      { kind := .interest, rateBp := 1000, statute := "ITA (Law 25/2019) consolidation 1 (mvlaw.gov.mv 1313, in force 2021-07-20 to 2026-08-30) s. 55 (a) (3): 10 % (not on interest to a bank or NBFI accepted by MIRA)" },
      { kind := .royalty, rateBp := 1000, statute := "ITA (Law 25/2019) consolidation 1 (mvlaw.gov.mv 1313, in force 2021-07-20 to 2026-08-30) s. 55 (a) (2): 10 %" },
      { kind := .rent, rateBp := 1000, statute := "ITA (Law 25/2019) consolidation 1 (mvlaw.gov.mv 1313, in force 2021-07-20 to 2026-08-30) s. 55 (a) (1): 10 % on rent of immovable property in the Maldives" },
      { kind := .services, rateBp := 1000, statute := "ITA (Law 25/2019) consolidation 1 (mvlaw.gov.mv 1313, in force 2021-07-20 to 2026-08-30) s. 55 (a) (5): 10 % on technical service fees" }] }

private def rentOutsideScope : Wht :=
  { name := wht.name, rules := [WhtRule.zero .rent
    "ITA (Law 25/2019) s. 55(ހ)(1), mvlaw.gov.mv 1313 and 1326: rent of immovable property situated in the Maldives paid to a non-resident"] }

private def foreignRentSource (source : String) : Bool :=
  source.length == 2 && source != "MV" && source != "XX" && source != "ZZ" && source != "EU" &&
    source.toList.all (fun letter => decide ('A' ≤ letter ∧ letter ≤ 'Z'))

private def withholdingCharges (facts : CanonGlobal) : List Charge :=
  let company := (facts.raw.getObjVal? "company").toOption.getD Lean.Json.null
  let records := arrField company "paymentsAbroad"
  facts.company.paymentsAbroad.zipIdx.map fun (payment, index) =>
    let record := records[index]?.getD Lean.Json.null
    let outsideRent := payment.kind == .rent &&
      (strField record "recipientState" == "MV" || foreignRentSource (strField record "sourceCountry"))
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

#guard cit.citTax { profit := 1000000 } == 75000
#guard wht.amount { kind := .interest, amount := 1000 } == 100
#guard wht.amount { kind := .royalty, amount := 1000 } == 100
#guard wht.amount { kind := .services, amount := 1000 } == 100
#guard wht.amount { kind := .dividend, amount := 1000 } == 100
#guard wht.amount { kind := .rent, amount := 1000 } == 100

end MvGlobal.Corporate
